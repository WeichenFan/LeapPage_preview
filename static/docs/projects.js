import {$,esc,sample,linkButton,details} from './shared.js';

function chart(id,data) {
  if(id!=="rl")return '';
  const line=values=>values.map(([w,n],i)=>[(i*454/99+40).toFixed(2),(120-98*w/n).toFixed(2)].join(',')).join(' ');
  return `<svg role="img" aria-label="Share of completed training episodes ending in a win, at each update. The dense learner rises late in training. The sparse learner stays at zero." viewBox="0 0 516 148">
    <g stroke="#b7b8b4" stroke-width=".65"><path d="M40 22H494M40 71H494M40 120H494"/></g>
    <g font-family="inherit" font-size="11" fill="#343737"><text x="34" y="26" text-anchor="end">100%</text><text x="34" y="75" text-anchor="end">50</text><text x="34" y="124" text-anchor="end">0</text>
    <text x="40" y="138">1</text><text x="268" y="138" text-anchor="middle">50</text><text x="494" y="138" text-anchor="end">100</text></g>
    <polyline points="${line(data.dense.training)}" fill="none" stroke="#a03839" stroke-linejoin="round" stroke-width="2.5"/>
    <polyline points="${line(data.sparse.training)}" fill="none" stroke="#313334" stroke-dasharray="4 3" stroke-width="1.6"/>
    <path id="read-rule" stroke="#666969" stroke-dasharray="2 3" d="M0 18V124"/>
    <circle id="read-dot" cx="0" cy="0" r="3.8" fill="#a03839" stroke="#fafafa"/>
  </svg>`;
}
const captions={
 gpu:['World assignment','Worlds',2,37,37,1,'Fixed total · 2 devices','Changing the world count recalculates the split. It does not run a simulation.'],
 cloning:['Closed-loop test','Starting position',0,2,0,1,'Controls until termination','A stationary command times out after 24 steps. Each reset tests one start in the same scene.'],
 rl:['Training episodes won','Update',1,100,75,1,'Fraction of ended episodes','Solid red shows dense PPO. The dashed line shows sparse PPO. This training trace is separate from the 256 evaluation starts.'],
 materials:['Error over a 300 mm rod','Tolerance',0,40,20,1,'Held temperatures','Move the illustrative tolerance to count misses in the quadratic fit. The original study set no acceptance limit.'],
 extend:['Signed heat flow','Second face',290,330,300,1,'First face at 310 K','Zero at equal temperatures. A negative sign indicates flow back toward face 1. Conductivity and geometry stay fixed.']
};
function plate(p) {
  const [title,label,min,max,value,step,meta,note]=captions[p.id];
  return `<figure class="project-figure"><div class="project-sheet">
    <div class="project-line"><b>${title}</b><span>${meta}</span></div>
    ${p.id==='rl'?chart(p.id,p.data):'<div class="project-marks" id="project-marks" aria-hidden="true"></div>'}
    <div id="project-readout" aria-live="polite"></div></div>
    <label class="project-control"><span>${label}</span><input id="project-slider" type="range" min="${min}" max="${max}" value="${value}" step="${step}"><output id="project-unit" for="project-slider"></output></label>
    <figcaption>${note}</figcaption></figure>`;
}
export function wireProject(p){
  const slider=$('project-slider'),out=$('project-readout'),marks=$('project-marks'),u=$('project-unit');
  const stat=(name,value)=>`<div><span>${esc(name)}</span><b>${esc(value)}</b></div>`;
  function change(){
    const v=+slider.value, d=p.data;
    if(p.id==='gpu'){
      const h=Math.ceil(v/2);
      marks.innerHTML=Array.from({length:v},(_,i)=>`<i class="${i<h?'red':''}"></i>`).join('');
      u.textContent=String(v);
      out.innerHTML=stat('Device 0 · first '+h,'0 – '+(h-1))+stat('Device 1 · last '+(v-h),h+' – '+(v-1))+stat('Input bytes',(v*24*8).toLocaleString('en-US'));
    }else if(p.id==='cloning'){
      u.textContent=[5,20,25][v]+' mm';
      const arm=['clone','teacher','hold'];
      marks.innerHTML=arm.map((k,i)=>`<div class="run-bar"><span>${['Clone','Teacher','Hold'][i]}</span><div><i class="${i===0?'red':''}" style="width:${100*d[k].steps[v]/24}%"></i></div><b>${d[k].steps[v]}</b></div>`).join('');
      out.innerHTML=stat('Clone',d.clone.steps[v]+' steps')+stat('Teacher',d.teacher.steps[v]+' steps')+stat('Hold','Timeout');
    }else if(p.id==='rl'){
      u.textContent=String(v);
      const [w,n]=d.dense.training[v-1], [s,m]=d.sparse.training[v-1],x=40+454*(v-1)/99;
      $('read-rule').setAttribute('d','M'+x+' 18V124');$('read-dot').setAttribute('cx',x);$('read-dot').setAttribute('cy',120-98*w/n);
      out.innerHTML=stat('Dense',w+' / '+n)+stat('Sparse',s+' / '+m)+stat('Dense rate',(100*w/n).toFixed(1)+'%');
    }else if(p.id==='materials'){
      u.textContent=v+' µm';
      const dif=d.map(row=>row[1]*0.3),n=dif.filter(x=>Math.abs(x)>v).length;
      const limit=Math.max(...dif.map(Math.abs)), j=dif.findIndex(x=>Math.abs(x)===limit);
      marks.innerHTML=d.map(([t],i)=>`<div class="residue"><span>${t} °C</span><i class="${Math.abs(dif[i])>v?'red':''}" style="height:${Math.abs(dif[i])*1.9+1}px"></i><b>${Math.abs(dif[i]).toFixed(2)}</b></div>`).join('');
      out.innerHTML=stat('Over limit',n+' / '+dif.length)+stat('Largest miss',limit.toFixed(2)+' µm')+stat('At',d[j][0]+' °C');
    }else{
      const power=4*(310-v);
      u.textContent=v+' K';
      marks.innerHTML=`<div class="slab"><span>310 K</span><div><i class="red" style="width:${100*Math.abs(power)/160}%;left:${50+Math.min(0,power)*100/160}%"></i></div><span>${v} K</span></div>`;
      out.innerHTML=stat('Conductance','4 W/K')+stat('Difference',(310-v)+' K')+stat('Power',power+' W');
    }
    slider.setAttribute('aria-valuetext',u.textContent);
  }
  slider.oninput=change;change();if(p.id==='rl')wirePairs(p.data);
}
export function projectPage(p,header){
  const source=p.id==='extend'?'Download slab.py ↓':'Project files ↗';
  const inside=h=>h.replace(/@@CODE(\d+)@@/g,(_,i)=>{
    const c=p.codes[i], py=c.lang==='python', term=['sh','bash'].includes(c.lang);
    return sample(py?'Python':term?'Terminal':'Reference',c.text,py?'py':term?'':'out');
  });
  const parts=p.sections.slice(1);
  const jumps=parts.map((s,i)=>`<option value="${i}">${esc(s.title)}</option>`).join('');
  return header('Project',p.label,p.title,p.intro)+
    `<p class="small">${esc(p.hardware)} &nbsp; · &nbsp; <a href="#setup">Install LeanSim</a> &nbsp; · &nbsp; <a href="${esc(p.src)}" ${p.id==='extend'?'download':''}>${source}</a></p>`+
    plate(p)+
    `<div class="project-jump"><label for="jump-project">In this project</label><select id="jump-project"><option value="">Go to a step</option>${jumps}<option value="agent">Instructions for an agent</option></select></div>
    <div class="project-body">${p.id==='extend'?'':'<p class="small">Commands use a <a href="#setup">source checkout</a> with repository access.</p>'}
    ${inside(p.sections[0].html)}
    ${parts.map((s,i)=>`<section><h3 tabindex="-1" id="part-${i}">${esc(s.title)}</h3>${inside(s.html)}</section>`).join('')}
    <section><h3 tabindex="-1" id="part-agent">Instructions for an agent</h3>
    ${sample('Task',p.prompt)}
    <ol>${p.checks.map(s=>`<li>${esc(s)}</li>`).join('')}</ol>
    <p class="small"><a href="static/docs/projects.json">Project instructions and figure data ↗</a></p></section></div>
    <div class="action-links">${p.links.map(([url,label])=>`<a href="${esc(url)}">${esc(label)} ↗</a>`).join('')}</div>`;
}
export function projectJump(p){
  const jump=$('jump-project');
  jump.onchange=()=>{
    if(!jump.value)return;
    const slug=jump.value==='agent'?'agent':p.sections[Number(jump.value)+1].slug;
    history.replaceState(null,'','#'+p.id+'/'+slug);
    const node=$('part-'+jump.value);
    node.focus({preventScroll:true});node.scrollIntoView({block:'start'});
    jump.value='';
  }
}

function wirePairs(data){
  const ix=$('pair-index'),text=$('pair-result'),chart=$('pair-chart');
  const pairs=data.pairs;
  chart.innerHTML=pairs.map(r=>`<span><i style="height:${r.difference_pp}%"></i></span>`).join('');
  function select(){
    const j=+ix.value-1,r=pairs[j];
    [...chart.children].forEach((el,i)=>el.classList.toggle('focus',i===j));
    $('pair-label').textContent=ix.value+' / '+pairs.length;
    text.textContent=`Seed ${r.seed}  ·  Dense ${r.dense_wins}/256  ·  Sparse ${r.sparse_wins}/256`;
    ix.setAttribute('aria-valuetext',text.textContent);
  }
  ix.oninput=select;
  select();
}
