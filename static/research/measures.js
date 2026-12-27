(() => {
  const host = document.getElementById('measurements');
  const filters = host.querySelector('.measure-filter');
  const list = [...host.querySelectorAll('.measure-card')];
  const buttons = [...filters.querySelectorAll('button')];
  const input = document.getElementById('find-experiment');
  const more = document.getElementById('catalog-more');
  const status = document.getElementById('catalog-count');
  const records = list.map(a => [...a.children].map(c=>c.textContent).concat(a.dataset.scope, a.dataset.keywords || '', a.getAttribute('href')).join(' ').toLowerCase());
  let key = 'All', expanded = false;
  const limit = 8;
  function render() {
    const words = input.value.toLowerCase().trim().split(/\s+/).filter(Boolean);
    let count = 0;
    const compact = key === 'All' && !words.length;
    const show = compact && !expanded ? limit : list.length;
    for(const [i,a] of list.entries()) {
      const match = (key === 'All' || key === a.dataset.scope) && words.every(word => records[i].includes(word));
      if (match) ++count;
      a.hidden = !match || count > show;
    }
    for (const button of buttons) button.setAttribute('aria-pressed', String(button.dataset.scope === key));
    status.textContent = count ? ((count > show ? show+' of ' : '')+count+' experiment'+(count===1?'':'s')) : 'No matches. Try a shorter term or another subject.';
    more.hidden = !compact || count <= limit;
    more.setAttribute('aria-expanded', String(expanded));
    more.textContent = expanded ? 'Show fewer ↑' : 'Show all '+count+' experiments ↓';
  }
  more.addEventListener('click', () => {
    expanded = !expanded;
    render();
    const anchor = expanded ? list[limit] : list[0];
    anchor.focus({preventScroll:true});
    anchor.scrollIntoView({block:'center',behavior:'instant'});
  });
  filters.addEventListener('click', (event) => {
    const choice = event.target.closest('button');
    if (choice) {key=choice.dataset.scope;expanded=false;render()}
  });
  input.addEventListener('input',()=>{expanded=false;render()});
  window.addEventListener('pageshow',render);
  filters.hidden=false;
  more.parentElement.hidden=false;
  input.parentElement.hidden=false;
  render();
})();
