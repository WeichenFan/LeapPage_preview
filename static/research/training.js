// Each selection is a recorded evaluation. Lines only connect sampled checkpoints.
const bus = new URL('./training.json', import.meta.url);
bus.search = new URL(import.meta.url).search;
const fmt = n => n.toLocaleString('en-US');
const time = seconds => Math.floor(Math.round(seconds) / 60) + ' min ' + Math.round(seconds) % 60 + ' s';
const skin = {blue:'#a4c8e4',gold:'#e6cfad',ink:'#f4f0e8',quiet:'#b1b4b2',rule:'#343a3d',bg:'#111416'};

function mount(root, records) {
  if (!Array.isArray(records) || records.length !== 16 || !records.every((r,i) =>
      Number.isInteger(r.update) && Number.isFinite(r.seconds) && r.seconds > (records[i-1]?.seconds || 0)
      && r.seconds <= 2400 && ['standard','randomized'].every(key => {
        const v=r[key];
        return v.planar > 0 && v.planar < .5 && Number.isFinite(v.yaw) && Number.isInteger(v.falls);
      }))) throw new Error('Missing G1 checkpoints.');
  const get = name => root.querySelector('.gt-' + name);
  const chart = get('graph'), brush = get('brush'), slider = get('select');
  const controls = [...root.querySelectorAll('[data-gt-step]')];
  const cells = [...get('data').querySelectorAll('tbody td')];
  let selected=records.findIndex(r=>r.update===2000);
  let w=0,h=0,points=[],drag=null;
  const el=(tag,attrs,text,parent=chart)=>{
    const node=document.createElementNS('http://www.w3.org/2000/svg',tag);
    for(const [name,val] of Object.entries(attrs))node.setAttribute(name,val);
    if(text!==undefined)node.textContent=text;
    parent.append(node);
    return node;
  };
  const line=(x,y,X,Y,stroke,width=1,attrs={})=>el('line',{x1:x,y1:y,x2:X,y2:Y,stroke,'stroke-width':width,...attrs});
  const label=(x,y,text,align='middle',color=skin.quiet,attrs={})=>el('text',{x,y,fill:color,'text-anchor':align,...attrs},text);
  function mark(x,y,key,r,active){
    const ink=key==='standard'?skin.blue:skin.gold;
    if(active)el('circle',{cx:x,cy:y,r:r+3,fill:skin.bg});
    const style={fill:active?ink:skin.bg,stroke:ink,'stroke-width':active?1.6:1.35};
    if(key==='standard')el('circle',{cx:x,cy:y,r,...style});
    else el('path',{d:'M'+x+' '+(y-r)+' l'+r+' '+r+' -'+r+' '+r+' -'+r+' -'+r+' Z',...style});
  }
  function paint(){
    w=chart.clientWidth;h=chart.clientHeight;
    if(w<120||h<80)return;
    const compact=w<490;
    const start=39,stop=w-12;
    const top=10,bottom=h-76;
    const rows=h-48;
    const x=seconds=>start+(stop-start)*seconds/2400;
    const y=value=>top+(bottom-top)*Math.log(.5/value)/Math.log(.5/.006);
    chart.replaceChildren();
    chart.setAttribute('viewBox','0 0 '+w+' '+h);
    points=records.map(r=>x(r.seconds));
    for(const tick of [.5,.1,.05,.02,.01]){
      const pos=y(tick);
      line(start,pos,stop,pos,skin.rule);
      label(start-8,pos+4,tick.toFixed(2),'end');
    }
    for(const minute of [0,10,20,30,40]){
      const pos=x(minute*60);
      line(pos,rows+11,pos,rows+16,'#717574');
      label(pos,h-12,String(minute));
    }
    const t=points[selected];
    line(t,top-6,t,rows-8,'#bfc2be',1,{'stroke-dasharray':'2 3'});
    // A row of observed counts shares the time axis. Zeroes stay explicit.
    const gap=points[1]-points[0],dense=gap<17;
    line(2,rows,19,rows,skin.gold,1.25,{'stroke-dasharray':'4 3'});
    mark(10,rows,'randomized',3,false);
    records.forEach((r,i)=>{
      const n=r.randomized.falls,xx=points[i];
      // Preserve the 102 and 18 counts even on a 320 px screen.
      const secondShift=dense?Math.max(0,13-gap):0;
      const shift=i===0?secondShift+Math.max(0,(dense?19:22)-gap):i===1?secondShift:0;
      const node=label(xx-shift,rows+4,n,'middle',n?skin.gold:(i===selected?skin.ink:'#a7adad'));
      if(dense)node.style.fontSize='11px';
      if(i===selected)node.style.fontWeight='650';
    });
    line(start,rows+11,stop,rows+11,'#515759');
    const keys=['randomized','standard'];
    for(const key of keys){
      const p=records.map((r,i)=>points[i]+','+y(r[key].planar)).join(' ');
      el('polyline',{points:p,fill:'none',stroke:key==='standard'?skin.blue:skin.gold,
        'stroke-width':1.7,'stroke-linecap':'round','stroke-linejoin':'round',
        'stroke-dasharray':key==='standard'?'none':'5 4'});
    }
    // Distinct nested markers preserve near-coincident readings at the first checks.
    for(const [i,r] of records.entries()){
      const px=points[i],a=y(r.standard.planar),b=y(r.randomized.planar),focus=i===selected;
      if(Math.abs(a-b)<(focus?9:4.1)){
        const rad=focus?6.2:3.65;
        el('path',{d:'M'+px+' '+(b-rad)+' l'+rad+' '+rad+' -'+rad+' '+rad+' -'+rad+' -'+rad+' Z',
          fill:skin.bg,stroke:skin.gold,'stroke-width':1.35});
        el('circle',{cx:px,cy:a,r:focus?3.15:1.9,fill:skin.blue});
      }else{
        for(const key of keys)mark(px,y(r[key].planar),key,focus?(compact?3.35:4.1):(compact?2.15:2.75),focus);
      }
    }
    el('path',{d:'M'+t+' '+(rows+10)+'l-4 6h8Z',fill:skin.ink});
  }
  function choose(index,announce=false){
    selected=Math.min(records.length-1,Math.max(0,index));
    const r=records[selected], when=time(r.seconds);
    get('index').textContent='Update '+fmt(r.update);
    get('clock').textContent=when;
    const spoken=[];
    for(const [i,mode] of ['standard','randomized'].entries()){
      const v=r[mode], n=i===0?15:240;
      const msgs=[v.planar.toFixed(4),v.yaw.toFixed(4),v.falls+' / '+n];
      msgs.forEach((text,j)=>cells[i*3+j].textContent=text);
      spoken.push(mode+' grid, '+msgs[0]+' metres per second planar error, '+msgs[1]+
        ' radians per second yaw error, '+v.falls+' falls in '+n);
    }
    const description='Update '+fmt(r.update)+', '+when+'. '+spoken.join('. ')+'.';
    slider.value=String(selected);
    slider.setAttribute('aria-valuetext',description);
    controls[0].disabled=selected===0;
    controls[1].disabled=selected===records.length-1;
    if(announce)get('live').textContent=description;
    paint();
  }
  function pick(clientX){
    if(!points.length)return;
    const x=clientX-chart.getBoundingClientRect().left;
    const next=points.reduce((best,v,i)=>Math.abs(x-v)<Math.abs(x-points[best])?i:best,0);
    if(next!==selected)choose(next);
  }
  slider.addEventListener('input',()=>choose(slider.valueAsNumber));
  controls.forEach(btn=>btn.addEventListener('click',()=>choose(selected+Number(btn.dataset.gtStep),true)));
  brush.addEventListener('pointerdown',e=>{
    if(e.button!==0||drag!==null)return;
    drag=e.pointerId;brush.setPointerCapture(drag);
    if(e.pointerType==='mouse')slider.focus({preventScroll:true});
    pick(e.clientX);
  });
  brush.addEventListener('pointermove',e=>{if(e.pointerId===drag)pick(e.clientX)});
  for(const event of ['pointerup','pointercancel','lostpointercapture'])
    brush.addEventListener(event,e=>{if(e.pointerId===drag)drag=null});
  get('plot').hidden=get('controls').hidden=get('prompt').hidden=false;
  choose(selected);
  const observer=new ResizeObserver(()=>{if(chart.clientWidth!==w||chart.clientHeight!==h)paint()});
  observer.observe(chart);
}
const panel=document.querySelector('#learning .gt-history');
if(panel){
  fetch(bus).then(response=>{
    if(!response.ok)throw new Error('Training data unavailable');
    return response.json();
  }).then(data=>mount(panel,data)).catch(error=>console.warn('G1 training history:',error.message));
}
