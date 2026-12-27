(() => {
  const host = document.querySelector('#measurements');
  const filters = host.querySelector('.measure-filter');
  const list = [...host.querySelectorAll('.measure-card')];
  const buttons = [...filters.querySelectorAll('button')];
  filters.addEventListener('click', (event) => {
    const choice = event.target.closest('button');
    if (!choice) return;
    const key = choice.dataset.scope;
    for (const el of list) el.hidden = key !== 'All' && el.dataset.scope !== key;
    for (const button of buttons) button.setAttribute('aria-pressed', String(button === choice));
  });
  filters.hidden = false;
})();
