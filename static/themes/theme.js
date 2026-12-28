(() => {
  const key = 'leapsim.theme';
  const root = document.documentElement;
  const system = matchMedia('(prefers-color-scheme: dark)');
  let saved;
  try { saved = localStorage.getItem(key); } catch {}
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
        try { localStorage.setItem(key, saved); } catch {}
        paint();
      });
    }
  });
  window.addEventListener('pageshow', () => {
    try { saved = localStorage.getItem(key); } catch {}
    paint();
  });
  window.addEventListener('storage', event => {
    if (event.key === key || event.key === null) { saved = event.newValue; paint(); }
  });
  if (system.addEventListener) system.addEventListener('change', paint);
  else system.addListener(paint);
})();
