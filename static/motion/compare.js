// Each control selects saved model output. Lines join display points.
const el = k => document.getElementById(k);
const fmt = (x,n=2) => (Math.abs(x)<.5/10**n?0:x).toLocaleString('en-GB',
  {minimumFractionDigits:n,maximumFractionDigits:n}).replace('-', '−');
function show(id,x,u,n=2) {
  const node=el(id), unit=document.createElement('small');
  unit.textContent=u;
  node.replaceChildren(document.createTextNode(fmt(x,n)+' '),unit);
}
function slider(id,fn) {
  const input=el(id);
  input.addEventListener('input',fn);
  return () => Number(input.value);
}
function label(id,value) {
  el(id+'-value').textContent=value;
  el(id).setAttribute('aria-valuetext',value);
}
const nearest=(series,x)=>series.reduce((a,t,i)=>Math.abs(t-x)<Math.abs(series[a]-x)?i:a,0);
function graph(id,X,Y,ref,limits,xt,yt,focus,desc,span=false) {
  const width=el(id).getBoundingClientRect().width;
  if(width<1) return;
  const W=Math.max(230,Math.round(width)), H=W<350?194:231;
  const left=35, right=W-18, bottom=H-29, top=14;
  const x=t=>left+(right-left)*(t-X[0])/(X.at(-1)-X[0]);
  const y=t=>bottom-(bottom-top)*(t-limits[0])/(limits[1]-limits[0]);
  const path=(series)=>series.map((z,i)=>(i?'L':'M')+x(X[i]).toFixed(2)+' '+y(z).toFixed(2)).join(' ');
  const line=(x1,y1,x2,y2,cls='guide')=>'<path class="'+cls+'" d="M'+x1+' '+y1+' L'+x2+' '+y2+'"/>';
  const text=(px,py,s,align='middle')=>'<text text-anchor="'+align+'" x="'+px+'" y="'+py+'">'+s+'</text>';
  const rows=yt.map(t=>line(left,y(t),right,y(t),t===0?'axis':'guide')+text(left-6,y(t)+4,(''+t).replace('-','−')+(t===0?(span?' m':' s'):''),'end')).join('');
  const cols=xt.map(t=>text(x(t),bottom+19,(''+t).replace('-','−'))).join('');
  const cursor=span?[focus,X.length-focus-1]:[focus];
  const marks=[...new Set(cursor)].map(i=>{
    const xx=x(X[i]), yy=y(Y[i]);
    return line(xx,top,xx,bottom,'cursor')+'<circle r="4.7" cx="'+xx+'" cy="'+yy+'"/>';
  }).join('');
  const svg=el(id);
  svg.setAttribute('aria-label',desc);
  svg.setAttribute('viewBox',[0,0,W,H].join(' '));
  svg.innerHTML=rows+cols+'<path class="fill" d="'+path(Y)+' L'+right+' '+y(0)+' H'+left+' Z"/>'+
   '<path class="baseline" d="'+path(ref)+'"/><path class="value" d="'+path(Y)+'"/>'+marks;
}
function wing(data) {
  const {rows,outboard_m:x}=data;
  const mirrored=arr=>arr.slice(1).reverse().concat(arr);
  const span=x.slice(1).reverse().map(v=>-v).concat(x);
  const baseline=rows.find(e=>e.planform==='ellipse'&&e.twist_scale===0);
  const twist=slider('twist',paint), index=slider('station',paint);
  let plan='projection';
  function paint() {
    const factor=twist()/4, i=index();
    const row=rows.find(r=>r.planform===plan&&r.twist_scale===factor);
    label('twist',fmt(row.root_deg-row.tip_deg,3).replace(/0+$/,'').replace(/\.$/,'')+'° down');
    label('station',fmt(x[i],3)+' m');
    show('chord',row.chord_m[i],'m',3);
    show('lift-metre',row.lift_N_m[i],'N/m',1);
    if(row.downwash_m_s[i]===null)el('downwash').textContent='Tip omitted';
    else show('downwash',row.downwash_m_s[i],'m/s',3);
    show('root-inc',row.root_deg,'°');
    show('total-power',row.power_W,'W',1);
    show('excess-power',row.excess_W,'W',1);
    show('bend-moment',row.root_moment_Nm/1e3,'kN·m',2);
    graph('span-load',span,mirrored(row.lift_N_m),mirrored(baseline.lift_N_m),
      [-15,450],[-10,-5,0,5,10],[0,100,200,300,400],x.length-1+i,
      'Lift over the span in metres. Selected station '+fmt(x[i])+' metres, '+fmt(row.lift_N_m[i])+' newtons per metre.',true);
    el('modes-info').textContent='Induced power with 32, 64 and 128 modes is '+
      row.convergence.map(r=>fmt(r.power_W,2)+' W').join(' · ')+'.';
    el('wing-original').setAttribute('aria-pressed',String(plan==='projection'));
    el('wing-ellipse').setAttribute('aria-pressed',String(plan==='ellipse'));
  }
  el('wing-original').onclick=()=>{plan='projection';paint()};
  el('wing-ellipse').onclick=()=>{plan='ellipse';paint()};
  return paint;
}
function drive(data) {
  const {coupled:rows,fixed,t_s:times}=data;
  const mass=slider('mass',()=>{const target=rows[mass()].summary.min_head_t_s;el('drive-time').value=nearest(times,target);paint()});
  const index=slider('drive-time',paint);
  const ticks=()=>[nearest(times,.19),nearest(times,rows[mass()].summary.min_head_t_s),times.length-1];
  const pins=['drive-pulse','drive-lag','drive-end'];
  el('drive-time').max=times.length-1;
  el('drive-time').value=ticks()[1];
  const mm=a=>a.map(v=>1000*v);
  const comparator=mm(fixed.head_y_m);
  function paint(){
    const r=rows[mass()],i=index();
    label('mass',fmt(r.base_mass_kg,0)+' kg');
    label('drive-time',fmt(times[i],4)+' s');
    graph('mass-trace',times,mm(r.head_y_m),comparator,[-53,30],[0,.3,.6,.9,1.2],[-50,-25,0,25],i,
      'Head motion in millimetres over time in seconds. Selected '+fmt(times[i],3)+' seconds, '+fmt(1000*r.head_y_m[i])+' millimetres.');
    show('load-back',r.reaction_N[i],'N',1);
    show('base-speed',r.speed_m_s[i],'m/s',3);
    show('mass-head',1000*r.head_y_m[i],'mm');
    show('fixed-lag',-1000*fixed.summary.min_head_y_m,'mm');
    show('two-lag',-1000*r.summary.min_head_y_m,'mm');
    show('peak-reaction',r.summary.peak_abs_reaction_N,'N',1);
    show('coast-speed',r.summary.end_speed_m_s,'m/s',3);
    const at=ticks();
    pins.forEach((name,j)=>el(name).setAttribute('aria-pressed',String(at[j]===i)));
  }
  pins.forEach((name,j)=>{el(name).onclick=()=>{el('drive-time').value=ticks()[j];paint()}});
  return paint;
}
function install(name,file,make){
  const panel=el(name==='lift'?'lift-study':'base-study');
  let busy=false;
  async function start(){
    if(!panel.open||busy)return;
    busy=true;
    try {
      const res=await fetch(new URL(file,import.meta.url));
      if(!res.ok)throw Error();
      const data=await res.json(), work=el(name+'-workbench');
      const paint=make(data);
      work.hidden=false;
      paint();
      el(name+'-status').hidden=true;
      if('ResizeObserver' in window)new ResizeObserver(()=>{if(panel.open)paint()}).observe(work);
      else window.addEventListener('resize',paint);
      panel.addEventListener('toggle',()=>{if(panel.open)paint()});
    } catch {
      el(name+'-status').textContent='Could not load the samples. Reopen this section to try again.';
      el(name+'-workbench').hidden=true;busy=false;
    }
  }
  panel.addEventListener('toggle',start);
  if(location.hash==='#'+panel.id)panel.open=true;
  start();
}
install('lift','./wing.json',wing);
install('drive','./drive.json',drive);
