(() => {
  const video = document.getElementById('lab-loop');
  const still = document.getElementById('lab-cover');
  const toggle = document.getElementById('transport');
  const expand = document.getElementById('expand');
  const reel = document.querySelector('.chapters');
  const chapters = [...reel.querySelectorAll('button')];
  const reduced = matchMedia('(prefers-reduced-motion: reduce)');
  const phone = matchMedia('(max-width: 700px)');
  const dataSaver = !!navigator.connection?.saveData;
  let automatic = !reduced.matches && !dataSaver;
  let intent = null;
  let inView = false;
  let current = 0;
  let nextTime;
  let streaming = false;
  let failed = false;
  let waitingForPlay = false;
  video.muted = true;
  video.autoplay = false;
  const fullscreen = () => document.fullscreenElement === video || video.webkitDisplayingFullscreen;
  const wantPlay = () => (intent ?? automatic) && (fullscreen() || inView) && !document.hidden;
  const title = (el, value) => {
    el.title = value;
    el.setAttribute('aria-label', value);
  };
  function draw() {
    const time = video.currentTime || 0;
    let i = 0;
    while (i + 1 < chapters.length && time >= Number(chapters[i + 1].dataset.at)) i++;
    if (i !== current) {
      chapters[current].removeAttribute('aria-current');
      chapters[current].style.removeProperty('--progress');
      current = i;
      chapters[i].setAttribute('aria-current', 'true');
    }
    const start = Number(chapters[i].dataset.at);
    const end = i + 1 === chapters.length ? 24 : Number(chapters[i + 1].dataset.at);
    chapters[i].style.setProperty('--progress', Math.max(0, Math.min(1, (time-start)/(end-start))).toFixed(3));
  }
  function status() {
    const playing = !video.paused && !video.ended;
    toggle.classList.toggle('playing', playing);
    title(toggle, playing ? 'Pause film' : 'Play film');
    draw();
  }
  function prepare() {
    if (streaming || failed) return;
    streaming = true;
    video.src = phone.matches ? 'static/lab/loop-mobile.mp4' : 'static/lab/loop.mp4';
    video.load();
  }
  function update() {
    if (failed) return;
    if (!wantPlay()) {
      video.pause();
      status();
      return;
    }
    prepare();
    if (!video.paused || waitingForPlay) return;
    waitingForPlay = true;
    video.play().catch(error => {
      if (error.name !== 'AbortError') intent = false;
    }).finally(() => {
      waitingForPlay = false;
      status();
    });
  }
  function reveal() {
    if (video.readyState >= 2) still.hidden = true;
  }
  function seek() {
    if (nextTime === undefined || video.readyState < 1) return;
    video.currentTime = nextTime;
    nextTime = undefined;
    draw();
  }
  video.addEventListener('timeupdate', draw);
  video.addEventListener('loadedmetadata', seek);
  video.addEventListener('loadeddata', reveal);
  video.addEventListener('playing', reveal);
  video.addEventListener('seeked', reveal);
  video.addEventListener('play', status);
  video.addEventListener('pause', () => {
    if (fullscreen() && !document.hidden) intent = false;
    status();
  });
  video.addEventListener('error', () => {
    failed = true;
    still.hidden = false;
    toggle.hidden = reel.hidden = true;
    title(expand, 'Open the full film');
  });
  toggle.addEventListener('click', () => {
    intent = video.paused;
    inView = true;
    update();
  });
  for (const button of chapters) {
    button.setAttribute('aria-controls', video.id);
    button.addEventListener('click', () => {
      prepare();
      nextTime = Number(button.dataset.at);
      seek();
      if (!reduced.matches) intent = true;
      inView = video.getBoundingClientRect().bottom > 0;
      if (!inView) video.closest('.panorama').scrollIntoView({block:'center'});
      update();
    });
  }
  expand.addEventListener('click', async event => {
    if (failed || event.ctrlKey || event.altKey || event.shiftKey || event.metaKey) return;
    if (!video.requestFullscreen && !video.webkitEnterFullscreen) return;
    event.preventDefault();
    prepare();
    video.controls = true;
    intent = true;
    inView = true;
    update();
    try {
      if (video.requestFullscreen) await video.requestFullscreen();
      else video.webkitEnterFullscreen();
    } catch {
      video.controls = false;
      location.assign(expand.href);
    }
  });
  function exitScreen() {
    if (fullscreen()) return;
    video.controls = false;
    intent = !video.paused;
    update();
  }
  document.addEventListener('fullscreenchange', exitScreen);
  video.addEventListener('webkitendfullscreen', exitScreen);
  const changeMotion = () => {
    automatic = !reduced.matches && !dataSaver;
    if (!automatic) intent = null;
    update();
  };
  if (reduced.addEventListener) reduced.addEventListener('change', changeMotion);
  else reduced.addListener(changeMotion);
  document.addEventListener('visibilitychange', update);
  window.addEventListener('pageshow', update);
  window.addEventListener('pagehide', () => video.pause());
  if ('IntersectionObserver' in window) {
    new IntersectionObserver(([entry]) => {
      inView = entry.isIntersecting && entry.intersectionRatio >= .08;
      update();
    }, {threshold: [0,.08]}).observe(video.closest('.panorama'));
  } else {
    inView = true;
    update();
  }
  toggle.hidden = reel.hidden = false;
  status();
})();
