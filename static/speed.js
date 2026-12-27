(() => {
  'use strict';
  const root = document.getElementById('policy-speed');
  if (!root) return;
  const data = JSON.parse(root.querySelector('#ps-data').textContent);
  if (!Array.isArray(data) || data.length !== 120) return;
  const slider = root.querySelector('#ps-clock');
  const buttons = root.querySelectorAll('.ps-tabs button');
  const surface = root.querySelector('.ps-lines');
  const list = ['a','b'].map(key => ({
    label:root.querySelector('#ps-'+key),
    dot:root.querySelector('.ps-dot.ps-'+key),
    curve:root.querySelector('.ps-curve.ps-'+key), times:[]
  }));
  function inspect() {
    const t = Number(slider.value);
    root.querySelector('#ps-time').textContent = t+' ms';
    root.querySelector('.ps-marker').setAttribute('d','M'+(t*5)+' 0V240');
    for (const series of list) {
      const n = series.times.filter(v => v <= t).length;
      series.label.textContent = n;
      series.dot.style.top = ((120-n)*100/120)+'%';
      series.dot.style.left = (t/2)+'%';
    }
    slider.setAttribute('aria-valuetext',t+' milliseconds. '+list[0].label.textContent+' policies with action targets, '+list[1].label.textContent+' with PPO.');
  }
  function show(pass) {
    for (const el of buttons) el.setAttribute('aria-pressed', String(el.dataset.pass===pass));
    root.querySelector('#ps-chart-title').textContent='Policies with at least '+pass+'% success on two consecutive tests, by elapsed training time';
    list.forEach((series,i) => {
      const col=(pass==='80'?0:2)+i;
      series.times=data.map(row=>row[col]).filter(v=>v!==null && v<=200).sort((a,b)=>a-b);
      let d='M0 240';
      series.times.forEach((v,j)=>{ d+='H'+(v*5).toFixed(3)+'V'+(238-2*j); });
      series.curve.setAttribute('d',d+'H1000');
    });
    inspect();
  }
  buttons.forEach(el => el.addEventListener('click',()=>show(el.dataset.pass)));
  slider.addEventListener('input',inspect);
  function pick(event) {
    const box=surface.getBoundingClientRect();
    slider.value = Math.round((event.clientX-box.left)*200/box.width);
    inspect();
  }
  surface.addEventListener('pointerdown',e=>{ if(e.button===0){surface.setPointerCapture(e.pointerId);pick(e);} });
  surface.addEventListener('pointermove',e=>{ if(surface.hasPointerCapture(e.pointerId))pick(e); });
  show('80');
  slider.hidden=false;
  root.querySelector('.ps-tabs').hidden=false;
})();
