// One paired decode keeps both marks and the recorded sample on the same clock.
const mediaURL = file => new URL(file+'?v=1228d', import.meta.url).href;
const FPS = 24, LAST = 143, POSTER = 72;
const indexAt = seconds => Math.max(0, Math.min(LAST, Math.floor(seconds * FPS + 0.0001)));
const at = frame => frame === 0 ? 0 : (frame + 0.01) / FPS;
const readout = value => value.toFixed(3);
const layout = {pair: [2560, 800], ball: [1600, 1000], pencil: [1600, 1000]};
const force = {light: 0.2, medium: 0.5, firm: 0.8};
const descriptions = {
  pair: 'A rolling ballpoint and sliding pencil leave marks on textured paper.',
  ball: 'A steel ball rolls over paper, leaving a line of liquid ink.',
  pencil: 'A sharpened pencil slides over paper, leaving flecks of graphite.'
};

async function readSamples() {
  const response = await fetch(mediaURL('loads.json'), {credentials: 'same-origin'});
  if (!response.ok) throw Error('Data unavailable');
  const data = await response.json();
  const series = a => Array.isArray(a) && a.length === LAST + 1 &&
    a.every(n => Number.isFinite(n) && n >= 0);
  if (data.fps !== FPS || data.frames !== LAST + 1 || data.duration_s !== 6 ||
      data.poster_frame !== POSTER || !series(data.t_s) || !series(data.x_mm) ||
      data.t_s.some((t, i) => Math.abs(t - i / FPS) > 1e-9 || Math.abs(data.x_mm[i] - 6 * i / LAST) > 1e-9)) {
    throw Error('Inconsistent clock');
  }
  for (const [key, n] of Object.entries(force)) {
    const row = data.loads[key];
    if (row.force_N !== n || !['ink', 'graphite', 'surface', 'absorbed'].every(k => series(row[k + '_nL'])) ||
        row.ink_nL.some((v, i) => Math.abs(v - row.surface_nL[i] - row.absorbed_nL[i]) > 1e-8)) {
      throw Error('Incomplete measurement');
    }
  }
  return data;
}

function setup(root) {
  const el = name => root.querySelector('.iw-' + name);
  const button = el('play'), stage = el('stage'), canvas = el('frame');
  const ctx = canvas.getContext('2d', {alpha: false});
  const seek = el('seek').querySelector('input');
  const notice = el('notice'), message = notice.querySelector('span'), retry = notice.querySelector('button');
  const time = el('time').querySelector('b'), travel = el('travel').querySelector('b');
  const ink = el('ink').querySelector('strong'), graphite = el('graphite').querySelector('strong');
  const details = Array.from(root.querySelectorAll('[data-read]'));
  let view = 'pair', load = 'medium', rate = 1, frame = POSTER;
  let data, pendingData, source, video, loadingTimer, delayTimer;
  let cover = true, wantPlay = false, queued = null, ticket = 0, raf = 0;

  function state(name) {
    root.dataset.state = name;
    root.dataset.intent = wantPlay ? 'play' : 'pause';
    const text = wantPlay ? 'Pause' : name === 'ended' ? 'Replay from start' :
      cover ? 'Play from start' : 'Play';
    button.setAttribute('aria-label', text);
    button.title = text + ' (K)';
  }

  function tell(text = '', canRetry = false) {
    notice.hidden = !text;
    message.textContent = text;
    retry.hidden = !canRetry;
  }

  function stopTimer() {
    clearTimeout(loadingTimer);
    clearTimeout(delayTimer);
  }

  function loading(text, hide = false) {
    stopTimer();
    if (hide) stage.setAttribute('aria-busy', 'true');
    state('loading');
    tell();
    delayTimer = setTimeout(() => tell(text), 450);
    loadingTimer = setTimeout(() => fail('This took too long to load.'), 30000);
  }

  function release() {
    if (raf) cancelAnimationFrame(raf);
    raf = 0;
    const old = video;
    source = video = null;
    if (old) {
      old.pause();
      old.removeAttribute('src');
      old.load();
      old.remove();
    }
  }

  function fail(text) {
    ++ticket;
    stopTimer();
    release();
    wantPlay = false;
    stage.setAttribute('aria-busy', 'true');
    state('error');
    tell(text, true);
  }

  function renderFrame(image) {
    const [w, h] = layout[view];
    const stacked = view === 'pair' && stage.clientHeight > stage.clientWidth;
    const width = stacked ? w / 2 : w, height = stacked ? h * 2 : h;
    if (canvas.width !== width || canvas.height !== height) {
      canvas.width = width;
      canvas.height = height;
    }
    // The only transformation on phones is relocating the right plate below the left.
    if (stacked) {
      ctx.drawImage(image, 0, 0, width, h, 0, 0, width, h);
      ctx.drawImage(image, width, 0, width, h, 0, h, width, h);
    } else {
      ctx.drawImage(image, 0, 0);
    }
  }

  function position(i) {
    seek.value = i;
    seek.style.setProperty('--pos', (100 * i / LAST) + '%');
  }

  function show(image, i) {
    renderFrame(image);
    source = image;
    frame = i;
    stage.setAttribute('aria-busy', 'false');
    const row = data.loads[load];
    const seconds = readout(data.t_s[i]), mm = data.x_mm[i].toFixed(2);
    ink.textContent = readout(row.ink_nL[i]);
    graphite.textContent = readout(row.graphite_nL[i]);
    time.textContent = seconds;
    travel.textContent = mm;
    el('index').textContent = (cover ? 'Preview · ' : '') + i + ' / ' + LAST;
    for (const item of details) item.textContent = row[item.dataset.read + '_nL'][i].toFixed(5) + ' nL';
    position(i);
    seek.setAttribute('aria-valuetext', 'Frame ' + i + ', ' + seconds + ' seconds, ' + mm + ' millimetres');
  }

  function finish() {
    stopTimer();
    tell();
    wantPlay = false;
    state('ended');
  }

  function play(v) {
    if (!wantPlay || v !== video || queued !== null) return;
    v.playbackRate = rate;
    state('playing');
    v.play().catch(error => {
      if (v !== video || !wantPlay || error.name === 'AbortError') return;
      if (error.name === 'NotAllowedError') {
        wantPlay = false;
        state('paused');
        button.focus({preventScroll: true});
        return;
      }
      fail('Playback could not start.');
    });
  }

  function pause() {
    wantPlay = false;
    if (video) video.pause();
    if (queued !== null) {
      state('loading');
      return;
    }
    stopTimer();
    tell();
    // The compositor may still be holding the previous frame during a network stall.
    if (video && indexAt(video.currentTime) !== frame) jump(frame, false);
    else state(frame === LAST ? 'ended' : 'paused');
  }

  function seekReady(v) {
    if (v !== video || v.seeking || v.readyState < 2 || queued === null ||
        indexAt(v.currentTime) !== queued) return;
    stopTimer();
    tell();
    show(v, queued);
    queued = null;
    if (frame === LAST && !wantPlay) finish();
    else if (wantPlay) play(v);
    else state('paused');
  }

  function move(v) {
    if (v !== video || v.readyState < 1 || queued === null) return;
    if (indexAt(v.currentTime) !== queued || v.ended) v.currentTime = at(queued);
    seekReady(v);
  }

  function openFilm(url) {
    const v = document.createElement('video');
    video = v;
    v.muted = true;
    v.playsInline = true;
    v.preload = 'auto';
    v.setAttribute('aria-hidden', 'true');
    v.disablePictureInPicture = true;
    v.tabIndex = -1;
    stage.append(v);
    v.addEventListener('error', () => {
      if (v === video) fail('The film could not load. This player uses H.264 video.');
    });
    v.addEventListener('loadedmetadata', () => {
      if (v !== video) return;
      const [w, h] = layout[view];
      const duration = v.duration;
      if (!Number.isFinite(duration) || Math.abs(duration - data.duration_s) > 0.002 ||
          v.videoWidth !== w || v.videoHeight !== h) {
        fail('The film does not match the recorded samples.');
        return;
      }
      move(v);
    });
    for (const event of ['seeked', 'loadeddata', 'canplay']) {
      v.addEventListener(event, () => seekReady(v));
    }
    v.addEventListener('waiting', () => {
      if (v === video && wantPlay && queued === null && !v.ended) loading('Buffering film…');
    });
    v.addEventListener('playing', () => {
      if (v === video && wantPlay && queued === null) {
        stopTimer();
        tell();
        state('playing');
      }
    });
    v.addEventListener('ended', () => {
      if (v !== video || queued !== null || !v.ended) return;
      show(v, LAST);
      finish();
    });
    function decoded(t) {
      if (v !== video || queued !== null || v.seeking || v.readyState < 2 || !wantPlay) return;
      const i = indexAt(t);
      if (i >= frame && (i !== frame || source !== v)) show(v, i);
    }
    if (v.requestVideoFrameCallback) {
      const tick = (_, meta) => {
        if (v !== video) return;
        decoded(meta.mediaTime);
        v.requestVideoFrameCallback(tick);
      };
      v.requestVideoFrameCallback(tick);
    } else {
      const tick = () => {
        if (v !== video || v.paused) return;
        decoded(v.currentTime);
        raf = requestAnimationFrame(tick);
      };
      v.addEventListener('play', () => {
        cancelAnimationFrame(raf);
        tick();
      });
    }
    v.src = url;
  }

  async function replace() {
    const token = ++ticket;
    release();
    loading(cover ? 'Loading preview…' : 'Loading film…', true);
    canvas.setAttribute('aria-label', descriptions[view]);
    if (!data) {
      try {
        pendingData ||= readSamples();
        data = await pendingData;
      } catch {
        if (token === ticket) {
          pendingData = null;
          fail('The recorded samples could not load.');
        }
        return;
      }
    }
    if (token !== ticket) return;
    const stem = view + '-' + load;
    if (!cover) {
      if (queued === null) queued = frame;
      openFilm(mediaURL(stem + '.mp4'));
      return;
    }
    const img = new Image();
    img.onload = () => {
      if (token !== ticket) return;
      const [w, h] = layout[view];
      if (img.naturalWidth !== w || img.naturalHeight !== h) {
        fail('The preview has an unexpected size.');
        return;
      }
      stopTimer();
      tell();
      show(img, POSTER);
      state('preview');
    };
    img.onerror = () => {
      if (token === ticket) fail('The preview could not load. Press Play to start the film.');
    };
    img.src = mediaURL(stem + '.jpg');
  }

  function jump(i, run) {
    queued = i;
    cover = false;
    wantPlay = run;
    position(i);
    if (!video) {
      replace();
      return;
    }
    video.pause();
    loading('Seeking…');
    move(video);
  }

  function toggle() {
    if (wantPlay) pause();
    else if (cover || root.dataset.state === 'ended') jump(0, true);
    else if (!video || queued !== null) jump(queued ?? frame, true);
    else {
      wantPlay = true;
      play(video);
    }
  }

  for (const choice of root.querySelectorAll('.iw-choice button')) {
    choice.addEventListener('click', () => {
      if (choice.getAttribute('aria-pressed') === 'true') return;
      for (const other of choice.parentElement.querySelectorAll('button')) {
        other.setAttribute('aria-pressed', String(other === choice));
      }
      if (choice.dataset.rate) {
        rate = Number(choice.dataset.rate);
        if (video) video.playbackRate = rate;
        return;
      }
      if (choice.dataset.view) root.dataset.view = view = choice.dataset.view;
      if (choice.dataset.load) load = choice.dataset.load;
      replace();
    });
  }
  button.addEventListener('click', toggle);
  canvas.addEventListener('click', toggle);
  retry.addEventListener('click', () => {
    button.focus({preventScroll: true});
    replace();
  });
  seek.addEventListener('input', () => jump(Number(seek.value), false));
  root.addEventListener('keydown', e => {
    if (e.key.toLowerCase() === 'k' && !e.altKey && !e.metaKey && !e.ctrlKey && !e.repeat) {
      e.preventDefault();
      toggle();
    }
  });
  document.addEventListener('visibilitychange', () => {
    if (document.hidden && wantPlay) pause();
  });
  new ResizeObserver(() => {
    if (source && stage.clientWidth && (!video || (!video.seeking && video.readyState >= 2))) renderFrame(source);
  }).observe(stage);
  const near = new IntersectionObserver(entries => {
    for (const entry of entries) {
      if (entry.isIntersecting && root.dataset.state === 'idle') replace();
      if (!entry.isIntersecting && wantPlay) pause();
    }
  }, {rootMargin: '180px 0px'});
  near.observe(root);
}

document.querySelectorAll('[data-writing-player]').forEach(setup);
