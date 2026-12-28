/* Scalar experiments use the same controls and model as the illustrated catalogue. */
import {drawLab} from '../research/labs-paper.js?v=lean1';

const discrete = new Set(['waves','acoustics','molecular','computation','verification','quantum']);
const num = new Intl.NumberFormat('en-US', {maximumSignificantDigits:6});
const tick = new Intl.NumberFormat('en-US', {maximumSignificantDigits:4});
const show = (n, format=num) => format.format(Math.abs(n)<1e-13 ? 0 : n).replace(/^-/, '−');
const unit = s => s ? (s==='%' || s==='°' ? '' : '\u2009')+s : '';
const clamp = (i,n) => Math.max(0,Math.min(n,i));
const NS = 'http://www.w3.org/2000/svg';

function element(parent,tag,cls,text) {
  const node=document.createElement(tag);
  if (cls) node.className=cls;
  if (text!=null) node.textContent=text;
  parent.append(node);
  return node;
}
function svg(parent,tag,attrs,label) {
  const node=document.createElementNS(NS,tag);
  for (const [k,v] of Object.entries(attrs)) node.setAttribute(k,String(v));
  if (label!=null) node.textContent=label;
  parent.append(node);
  return node;
}
async function catalog(name) {
  const response=await fetch(new URL('../research/'+name+'.json',import.meta.url));
  if (!response.ok) throw new Error('Missing experiment catalogue');
  return response.json();
}
let files;
const live = new WeakMap();

function series(id,topic,reference) {
  const p=topic.parameter;
  const count=Math.round((p.max-p.min)/p.step);
  if (![p.min,p.max,p.step,p.value].every(Number.isFinite) || p.step<=0 || count<1 || count>5000)
    throw new RangeError('Invalid slider domain');
  const precision=String(p.step).split('.')[1]?.length || 0;
  const evaluate=x=>drawLab(null,id,x,0,0,0); // Zero dimensions select the unrounded scalar path.
  const pairs=Array.from({length:count+1},(_,i)=>{
    const x=Number((p.min+i*p.step).toFixed(precision));
    return {x,y:evaluate(x)};
  });
  const start=pairs.findIndex(row=>row.x===p.value);
  if (pairs[0].x!==p.min || pairs[count].x!==p.max || start<0 ||
      pairs.some(({y})=>!Number.isFinite(y))) throw new Error('Invalid model output');
  // Off-grid checks remain offline comparisons. They do not add slider positions.
  const saved=reference.cases.find(([x])=>x===p.value);
  if (!saved || !Number.isFinite(saved[1]) || reference.cases.length!==5 ||
      reference.cases.some(([x,model,other,error,tolerance])=>
        ![x,model,other,error,tolerance].every(Number.isFinite) ||
        !(error>=0 && error<=tolerance) ||
        !(Math.abs(evaluate(x)-model)<=1e-9*Math.max(1,Math.abs(model)))))
    throw new Error('Reference controls and live model disagree');
  return {pairs,start,count};
}

function scale(pairs,stems) {
  const values=pairs.map(p=>p.y);
  let low=Math.min(...values),high=Math.max(...values);
  if (stems) low=Math.min(0,low);
  if (!(high>low)) throw new Error('Empty response range');
  const interval=(high-low)/3;
  const decade=10**Math.floor(Math.log10(interval));
  const step=decade*[1,1.5,2,2.5,3,4,5,6,8,10].find(x=>x>=interval/decade);
  const ticks=[];
  for (let i=Math.ceil(low/step-1e-9); i<=Math.floor(high/step+1e-9); i++) ticks.push(i*step);
  return {low,high,ticks};
}

function figure(host, topic, values, stems, onInput) {
  const {pairs,count}=values, axis=scale(pairs,stems);
  const chart=svg(host,'svg',{class:'bench-graph',role:'img'});
  const desc=svg(chart,'title',{});
  const field=svg(chart,'g',{'aria-hidden':'true'});
  const ruler=element(host,'div','bench-ruler');
  const input=element(ruler,'input','bench-dial');
  const {min,max,step,value}=topic.parameter;
  Object.assign(input,{type:'range',min,max,step,value,autocomplete:'off'});
  const graduations=element(ruler,'div','bench-ticks');
  graduations.setAttribute('aria-hidden','true');
  let left,span,x,y,marker,stem,active=values.start;

  function mark(i) {
    active=i;
    if (!marker) return;
    marker.setAttribute('transform','translate('+x(i)+' '+y(pairs[i].y)+')');
    if (stem) {
      stem.setAttribute('x1',x(i)); stem.setAttribute('x2',x(i));
      stem.setAttribute('y1',y(pairs[i].y));
    }
  }
  function layout(){
    const {width,height}=chart.getBoundingClientRect();
    if (width<90 || height<20) return;
    const pad=10;
    left=10+Math.max(...axis.ticks.map(t=>show(t,tick).length))*7.6;
    span=width-left-10;
    const bottom=height-pad;
    x=i=>left+span*i/count;
    y=n=>pad+(axis.high-n)/(axis.high-axis.low)*(bottom-pad);
    chart.setAttribute('viewBox',[0,0,width,height].join(' '));
    ruler.style.marginLeft=(left-9)+'px';
    ruler.style.marginRight='1px';
    field.replaceChildren();
    for (const value of axis.ticks) {
      const row=y(value);
      svg(field,'line',{class:value===0?'bench-zero':'bench-grid',x1:left,x2:x(count),y1:row,y2:row});
      svg(field,'text',{x:left-8,y:row,'text-anchor':'end',dy:'.34em'},show(value,tick));
    }
    graduations.replaceChildren();
    const n=span>485 ? 4 : span>300 ? 3 : 2;
    for(let j=0;j<=n;j++) {
      const i=Math.round(j*count/n);
      const label=element(graduations,'span','',show(pairs[i].x));
      label.style.left=(100*i/count)+'%';
      if (j && j<n) svg(field,'line',{class:'bench-hair',x1:x(i),x2:x(i),y1:pad,y2:bottom});
    }
    if (stems) {
      for (const [i,pair] of pairs.entries()) {
        if (span/count>6)
          svg(field,'line',{class:'bench-stem',x1:x(i),x2:x(i),y1:bottom,y2:y(pair.y)});
        svg(field,'circle',{class:'bench-sample',cx:x(i),cy:y(pair.y),r:Math.min(3,span/count*.29)});
      }
    } else {
      const d=pairs.map((row,i)=>(i?'L':'M')+x(i).toFixed(2)+' '+y(row.y).toFixed(2)).join('');
      svg(field,'path',{d,class:'bench-line'});
    }
    stem=svg(field,'line',{class:'bench-guide',y2:height});
    marker=svg(field,'g',{class:'bench-point'});
    svg(marker,'circle',{r:8,class:'bench-halo'});
    svg(marker,'circle',{r:5,class:'bench-dot'});
    mark(active);
  }
  function select(i) {
    i=clamp(i,count);
    input.value=String(pairs[i].x);
    onInput(i);
  }
  function scrub(event) {
    if (!span) return;
    const px=event.clientX-chart.getBoundingClientRect().left-left;
    select(Math.round(count*px/span));
  }
  chart.addEventListener('pointerdown',event=>{
    if (!event.isPrimary || event.button!==0) return;
    input.focus({preventScroll:true});
    chart.setPointerCapture(event.pointerId);
    scrub(event);
  });
  chart.addEventListener('pointermove',event=>{
    if (event.isPrimary && chart.hasPointerCapture(event.pointerId)) scrub(event);
  });
  input.addEventListener('input',()=>select(Math.round((input.valueAsNumber-min)/step)));
  input.addEventListener('change',()=>select(Math.round((input.valueAsNumber-min)/step)));
  const resize=new ResizeObserver(layout);
  resize.observe(chart);
  return {pairs,input,select,mark,layout,desc,stop:()=>resize.disconnect()};
}

function valueLine(parent,tag,unitText){
  const line=element(parent,tag,'bench-number');
  const text=element(line,'span');
  if(unitText) element(line,'small','',unit(unitText));
  return {line,text};
}

function render(host,id,topic,reference) {
  const data=series(id,topic,reference);
  const {parameter:p,result:r}=topic;
  const stems=discrete.has(id);
  const panel=document.createDocumentFragment();
  const head=element(panel,'div','bench-head');
  const out=element(head,'div','bench-measure');
  const label=element(out,'span','bench-label',r.label);
  const reading=valueLine(out,'output',r.unit);
  const control=element(head,'div','bench-control');
  const inputLabel=element(control,'label','bench-label',p.label);
  const setting=valueLine(control,'span',p.unit);
  const reset=element(head,'button','bench-reset');
  reset.type='button';
  reset.title='Reset '+p.label.toLowerCase()+' to '+show(p.value)+unit(p.unit);
  reset.setAttribute('aria-label',reset.title);
  const icon=svg(reset,'svg',{viewBox:'0 0 24 24',width:18,height:18,'aria-hidden':'true'});
  svg(icon,'path',{d:'M4.5 10a8 8 0 1 1 1.4 7 M4.5 4.8V10h5.2',fill:'none',
    stroke:'currentColor','stroke-width':'1.7','stroke-linecap':'round','stroke-linejoin':'round'});
  const hint=element(panel,'span','bench-hidden',
    (stems?'Points show separate settings. ':'The line joins available settings. ')+
    'Use the arrow keys to adjust the input.');
  const graph=figure(panel,topic,data,stems,update);
  host.id ||= 'experiment-'+id;
  graph.input.id=host.id+'-dial';
  inputLabel.htmlFor=graph.input.id;
  hint.id=host.id+'-help';
  graph.input.setAttribute('aria-describedby',hint.id);
  label.id=host.id+'-label';
  reading.line.setAttribute('for',graph.input.id);
  reading.line.setAttribute('aria-labelledby',label.id);
  reading.line.setAttribute('aria-live','off');
  const chartText=r.label+' against '+p.label.toLowerCase()+'. ';
  function update(i){
    const {x,y}=data.pairs[i];
    setting.text.textContent=show(x);
    reading.text.textContent=show(y);
    reading.line.title=String(y).replace(/^-/,'−')+unit(r.unit);
    const read=show(x)+unit(p.unit)+', '+r.label.toLowerCase()+' '+show(y)+unit(r.unit);
    graph.desc.textContent=chartText+read;
    graph.input.setAttribute('aria-valuetext',read);
    host.dataset.input=String(x);
    host.dataset.reading=String(y);
    graph.mark(i);
  }
  reset.addEventListener('click',()=>{
    graph.select(data.start);
    graph.input.focus({preventScroll:true});
  });
  host.replaceChildren(panel);
  host.classList.add('ls-bench');
  host.setAttribute('role','group');
  host.setAttribute('aria-label',topic.name+' model');
  graph.layout();
  graph.select(data.start);
  host.dataset.bench='ready';
  return graph;
}

/** One static subject per page. Repeated calls on the same node share the load. */
export function mountExperiment(host){
  if(live.has(host)) return live.get(host);
  const id=host.dataset.subject;
  files ||= Promise.all([catalog('subjects'),catalog('numerical')]);
  const init=files.then(([subjects,checks])=>{
    if (!Object.hasOwn(subjects,id) || !Object.hasOwn(checks,id)) throw new Error('Unknown subject');
    return render(host,id,subjects[id],checks[id]);
  });
  live.set(host,init);
  return init;
}

const host=document.querySelector('#experiment[data-subject]');
if(host) mountExperiment(host).catch(error=>{
  host.dataset.bench='unavailable';
  const note=element(host,'p','bench-error','Interactive plot unavailable.');
  note.setAttribute('role','status');
  console.error(error);
});
