(() => {
  const video = document.getElementById('lab-loop');
  const poster = document.getElementById('lab-cover');
  const toggle = document.getElementById('transport');
  const header = document.getElementById('top');
  const hero = video.closest('.panorama');
  const mobile = matchMedia(poster.querySelector('source').media);
  const motion = matchMedia('(prefers-reduced-motion: reduce)');
  const data = matchMedia('(prefers-reduced-data: reduce)');
  const network = navigator.connection;
  const limited = () => motion.matches || data.matches || network?.saveData === true;

  // Reserve the actual banner height, including translated or zoomed labels.
  function measure() {
    hero.style.setProperty('--film-head',header.offsetHeight + 'px');
  }
  measure();
  if ('ResizeObserver' in window) new ResizeObserver(measure).observe(header);
  else window.addEventListener('resize',measure);

  let restricted = limited();
  let choice = null; // Explicit pause survives scroll, tab changes and navigation history.
  let pending = false, suspended = false, generation = 0;
  let visible = false;
  const desired = () => visible && !suspended && !document.hidden && (choice ?? !restricted);

  function paint() {
    const playing = pending || (!video.paused && !video.ended);
    const label = playing ? 'Pause background film' : 'Play background film';
    toggle.classList.toggle('playing',playing);
    toggle.title = label;
    toggle.setAttribute('aria-label',label);
  }
  function pause() {
    ++generation;
    pending = false;
    video.pause();
    paint();
  }
  function reset() {
    poster.classList.remove('revealed');
    pause();
    if (video.hasAttribute('src')) {
      video.removeAttribute('src');
      video.load();
    }
  }
  function sync() {
    if (!desired()) {
      pause();
      return;
    }
    if (pending || !video.paused) return;
    const ticket = ++generation;
    video.muted = true;
    if (!video.hasAttribute('src')) {
      video.src = mobile.matches ? 'static/lab/flight-mobile.mp4?v=tower55a' : 'static/lab/flight.mp4?v=tower55a';
    }
    pending = true;
    paint();
    video.play().then(() => {
      if (ticket !== generation) return;
      pending = false;
      paint();
    }).catch(() => {
      if (ticket !== generation) return;
      choice = false;
      reset();
    });
  }

  // No MP4 URL is attached until a visible, permitted play request.
  video.autoplay = false;
  video.defaultMuted = video.muted = true;
  video.playsInline = true;
  video.addEventListener('playing',() => {
    if (!desired()) { pause(); return; }
    poster.classList.add('revealed');
    paint();
  });
  video.addEventListener('pause',paint);
  video.addEventListener('error',() => {
    if (!video.error || !video.hasAttribute('src')) return;
    choice = false;
    reset();
  });
  toggle.addEventListener('click',() => {
    choice = video.paused && !pending;
    visible = true;
    sync();
  });
  toggle.hidden = false;
  paint();

  const watch = (query,fn) => {
    if (query.addEventListener) query.addEventListener('change',fn);
    else query.addListener(fn);
  };
  function preferences() {
    if (restricted === limited()) return;
    restricted = limited();
    if (restricted) {
      if (choice === true) choice = null;
      reset();
    }
    sync();
  }
  watch(motion,preferences);
  watch(data,preferences);
  network?.addEventListener?.('change',preferences);
  watch(mobile,() => { reset(); sync(); });
  document.addEventListener('visibilitychange',sync);
  window.addEventListener('pagehide',() => { suspended = true; pause(); });
  window.addEventListener('pageshow',() => { suspended = false; inspect(); });

  function inspect() {
    const box = hero.getBoundingClientRect();
    visible = box.bottom > 0 && box.top < window.innerHeight;
    sync();
  }
  if ('IntersectionObserver' in window) {
    new IntersectionObserver(([entry]) => {
      visible = entry.isIntersecting;
      sync();
    }).observe(hero);
  } else {
    window.addEventListener('scroll',inspect,{passive:true});
    window.addEventListener('resize',inspect);
  }
  // Start ordinary landings immediately. Let fragment navigation settle first.
  if (!location.hash || ['#top','#overview','#main','#name'].includes(location.hash)) inspect();
})();
