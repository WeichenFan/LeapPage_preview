(() => {
  const key = 'leansim.theme', legacy = 'leapsim.theme';
  const root = document.documentElement;
  const system = matchMedia('(prefers-color-scheme: dark)');
  let saved;
  function readTheme() {
    try {
      const value = localStorage.getItem(key);
      saved = ['dark','light'].includes(value) ? value : localStorage.getItem(legacy);
    } catch {}
  }
  readTheme();
  function paint() {
    const mode = ['dark', 'light'].includes(saved) ? saved : system.matches ? 'dark' : 'light';
    root.dataset.theme = mode;
    const label = 'Switch to ' + (mode === 'dark' ? 'light' : 'dark') + ' mode';
    for (const button of document.querySelectorAll('.ls-theme')) {
      button.title = label;
      button.setAttribute('aria-label', label);
      button.hidden = false;
    }
    const tint = document.querySelector('meta[name="theme-color"]');
    if (tint) tint.content = mode === 'dark' ? '#111416' : '#faf9f6';
  }
  paint();
  document.addEventListener('DOMContentLoaded', () => {
    paint();
    for (const button of document.querySelectorAll('.ls-theme')) {
      button.addEventListener('click', () => {
        saved = root.dataset.theme === 'dark' ? 'light' : 'dark';
        try { localStorage.setItem(key, saved); localStorage.setItem(legacy, saved); } catch {}
        paint();
      });
    }
  });
  window.addEventListener('pageshow', () => {
    readTheme();
    paint();
  });
  window.addEventListener('storage', event => {
    if (event.key === legacy && ['dark','light'].includes(event.newValue)) {
      // An older tab may still write only the original key.
      try {
        if (localStorage.getItem(legacy) === event.newValue && localStorage.getItem(key) !== event.newValue)
          localStorage.setItem(key, event.newValue);
      } catch {}
    }
    if (event.key === key || event.key === legacy || event.key === null) { readTheme(); paint(); }
  });
  if (system.addEventListener) system.addEventListener('change', paint);
  else system.addListener(paint);
})();
