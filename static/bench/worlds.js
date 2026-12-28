import {mountFilm} from './projection.js?v=9';
import {mountExperiment} from './experiment.js?v=9';

const panel=document.querySelector('.pw');
const viewer=document.querySelector('.pv');
const $=s=>panel.querySelector(s);
const shows=(n,u='')=>(Number(n)===0?'0':Number(n).toLocaleString('en-US',{maximumSignificantDigits:6}).replace(/^-/, '−'))+(u?(/^[°%]/.test(u)?'':' ')+u:'');
const s=document.querySelector('[data-states]');
const data=JSON.parse(s.textContent);
const player=mountFilm(viewer);
const choices=Array.from(viewer.querySelectorAll('.pv-select button'));
const chart=document.querySelector('#experiment');
const input=$('.pw-limit');
const scrub=$('.pw-edge');
const first=$('.pw-from'),last=$('.pw-to');
const status=$('.pw-state');
function fill(s,label) {
  const n=document.createElementNS('http://www.w3.org/2000/svg','title');
  n.textContent=label;s.replaceChildren(n);
}
function plot(rows,lo,hi,cut,unit,low,high){
  const svg=$('.pw-chart');
  const fmt=v=>shows(v,unit);
  fill(svg,'All outcomes from '+fmt(low)+' to '+fmt(high)+'. The line marks '+fmt(cut)+'.');
  $('.pw-scale span:first-child').textContent=fmt(low);
  $('.pw-scale span:last-child').textContent=fmt(high);
  const bins=Array(33).fill(0), hit=bins.slice();
  const slot=y=>low===high?16:Math.max(0,Math.min(32,Math.round(32*(y-low)/(high-low))));
  for(let i=lo;i<=hi;i++){
    const y=rows[i].y,j=slot(y);
    bins[j]++;if(y>=cut)hit[j]++;
  }
  const max=Math.max(1,...bins);
  function line(x,y,h,w,c){
    if(h<=0)return;
    const rect=document.createElementNS(svg.namespaceURI,'rect');
    for(const [k,v] of Object.entries({x,y,width:w,height:h,fill:c}))rect.setAttribute(k,v);
    svg.append(rect);
  }
  line(0,84,1,330,'var(--rule)');
  for(let j=0;j<bins.length;j++){
    if(bins[j]===0)continue;
    const h=70*bins[j]/max,above=70*hit[j]/max;
    line(1+j*10,84-h,h,8,'var(--text)');
    line(1+j*10,84-above,above,8,'var(--ink-red)');
  }
  const x=low===high?(cut<=low?0:328):Math.max(0,Math.min(328,4+320*(cut-low)/(high-low)));
  line(x,1,86,1.25,'var(--ink-red)');
}
function wire(rows,source){
  const u=data.input.unit,r=data.output.unit;
  if(!rows?.length||rows.some((p,i)=>!Number.isFinite(p.x)||!Number.isFinite(p.y)||(i&&p.x<=rows[i-1].x)))throw Error('Invalid input grid');
  const at=x=>rows.findIndex(row=>Math.abs(row.x-x)<1e-9*Math.max(1,Math.abs(x)));
  const index=data.clips.map(at);
  if(index.some(i=>i<0))throw Error('Filmed condition missing from grid');
  for(const [j,b]of choices.entries())b.dataset.reading=data.output.labels?.[String(rows[index[j]].y)]??shows(rows[index[j]].y,r);
  viewer.querySelector('.pv-reading').textContent=choices[player.active()].dataset.reading;
  const jump=j=>{if(source)source.select(index[j])};
  viewer.addEventListener('condition',e=>jump(e.detail));
  jump(player.active());
  rows.forEach(({x},i)=>{
    for(const field of [first,last])field.add(new Option(shows(x,u),String(i)));
  });
  const ys=rows.map(q=>q.y).sort((a,b)=>a-b);
  const sorted=[...new Set(ys)],n=sorted.length;
  scrub.min=0;scrub.max=String(Math.max(1,n-1));scrub.step='1';scrub.disabled=n<2;
  function setCut(v){
    input.value=String(+v.toPrecision(12));
    scrub.value=String(Math.max(0,sorted.findIndex(q=>q===v)));
    scrub.setAttribute('aria-valuetext',shows(v,r));
  }
  let threshold;
  function exact(v){threshold=v;setCut(v)}
  function draw(event) {
    if(+first.value>+last.value) {
      if(event?.target===last)first.value=last.value;
      else last.value=first.value;
    }
    if(!Number.isFinite(threshold)){status.textContent='Enter a finite threshold.';return}
    const lo=+first.value,hi=+last.value,N=hi-lo+1;
    let yes=0,low=Infinity,high=-Infinity;
    for(let i=lo;i<=hi;i++){
      const v=rows[i].y;
      if(v>=threshold)yes++;
      low=Math.min(low,v);high=Math.max(high,v);
    }
    $('.pw-support').textContent=low===high?shows(low,r):shows(low)+' – '+shows(high,r);
    $('.pw-chance').textContent=shows(100*yes/N,'%');
    status.textContent=yes+' of '+N+' equally weighted settings reach '+shows(threshold,r)+' or higher.';
    plot(rows,lo,hi,threshold,r,low,high);
    panel.dataset.total=String(N);panel.dataset.above=String(yes);panel.dataset.limit=String(threshold);
  }
  function reset(){
    first.value='0';last.value=String(rows.length-1);
    exact(Number.isFinite(data.output.threshold)?data.output.threshold:sorted[Math.floor(n/2)]);
    draw();
  }
  for(const field of [first,last])field.addEventListener('change',draw);
  input.addEventListener('input',()=>{
    if(!Number.isFinite(input.valueAsNumber)){
      input.setAttribute('aria-invalid','true');
      status.textContent='Enter a number for the threshold.';
      $('.pw-chance').textContent='—';
      return;
    }
    input.removeAttribute('aria-invalid');
    threshold=input.valueAsNumber;
    const p=sorted.findIndex(q=>q>=threshold);
    scrub.value=String(p<0?n-1:p);scrub.setAttribute('aria-valuetext',shows(threshold,r));draw();
  });
  input.addEventListener('blur',()=>{if(!Number.isFinite(input.valueAsNumber)){input.removeAttribute('aria-invalid');exact(threshold);draw()}});
  scrub.addEventListener('input',()=>{input.removeAttribute('aria-invalid');exact(sorted[+scrub.value]);draw()});
  $('.pw-reset').addEventListener('click',reset);
  reset();panel.hidden=false;panel.dataset.ready='true';
}
async function connect(){
  if(data.rows)wire(data.rows,null);
  else{
    const graph=await mountExperiment(chart);
    wire(graph.pairs,graph);
  }
}
connect().catch(e=>{
  panel.hidden=false;
  panel.dataset.ready='false';panel.textContent='The calculations could not load. Reload the page to try again.';
  console.error(e);
});
