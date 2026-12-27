import {trajectory,limit,horizon} from './dynamics.js?v=1227p';
import {createTorus} from './torus.js?v=1227p';
const by=id=>document.getElementById('fl-'+id);
const el=(tag,s)=>{const n=document.createElement(tag);n.textContent=s;return n};
const ink='#f4f0e8',grey='#a8b0b2',gold='#e6cfad',blue='#b1cee8',rust='#ffba83',line='#363d40';
const palette={open:'#bdc0c2',pd:blue,fit:rust,lag:'#f9e5b3'};
const names=['open','pd','fit','lag'];
const pressed=(list,key,v)=>list.forEach(b=>b.setAttribute('aria-pressed',String(b.dataset[key]===v)));
const fmt=x=>x.toLocaleString('en-US');
const read=async file=>{const r=await fetch(new URL(file+'.json?v=1227p',import.meta.url));if(!r.ok)throw new Error('Missing '+file);return r.json()};
function canvas(node){
 const w=node.clientWidth,h=node.clientHeight,r=Math.min(window.devicePixelRatio||1,2);
 const g=node.getContext('2d');
 if(node.width!==Math.round(w*r)||node.height!==Math.round(h*r)){
   node.width=Math.round(w*r);node.height=Math.round(h*r);
 }
 g.setTransform(r,0,0,r,0,0);g.clearRect(0,0,w,h);g.lineCap='round';g.lineJoin='round';g.font='12px -apple-system,BlinkMacSystemFont,system-ui,sans-serif';
 return {g,w,h};
}
function path(g,pts,color,width=1,dash=[],close=false){
 g.beginPath();for(const p of pts)g.lineTo(...p);if(close)g.closePath();g.strokeStyle=color;g.lineWidth=width;
 g.setLineDash(dash);g.stroke();g.setLineDash([]);
}
function circle(g,x,y,r,c,fill,width=1){
 g.beginPath();g.arc(x,y,r,0,Math.PI*2);
 if(fill){g.fillStyle=fill;g.fill()}
 if(c){g.strokeStyle=c;g.lineWidth=width;g.stroke()}
}
function cross(z,touch){
 const {g,w,h}=canvas(by('ring'));if(w<20||h<20)return;
 const r=Math.min(w,h)*.415,x=w/2,y=h/2,b=y-z*r;
 circle(g,x,y,r+4,'#4a5152',null,5);circle(g,x,y,r,'#a5acaa',null,1.3);
 for(let j=0;j<24;j++){
  const a=j*Math.PI/12,dx=Math.cos(a),dy=Math.sin(a);
  path(g,[[x+r*dx,y+r*dy],[x+(r+5)*dx,y+(r+5)*dy]],j%6?'#939893':'#fff8ea',j%6?1:2);
 }
 path(g,[[x-r,y],[x+r,y]],'#7a8182',1,[3,4]);
 path(g,[[x,y-r],[x,y+r]],'#7a8182',1,[3,4]);
 const grad=g.createRadialGradient(x,b,0,x,b,r*.6);
 grad.addColorStop(0,'#ffe8b45e');grad.addColorStop(.8,'#e6ae7226');grad.addColorStop(1,'#e6ae7259');
 circle(g,x,b,r*.6,touch?rust:gold,grad,1.8);
 for(let i=1;i<6;i++)circle(g,x,b,r*.1*i,'#efd9ad54');
 circle(g,x,b,3,null,ink);
 if(touch)circle(g,x,y-Math.sign(z)*r,5,ink,rust,1.5);
 else if(w>200){const sign=z<0?-1:1;
   path(g,[[x,y-sign*r],[x,b-sign*.6*r]],blue,2);
 }
}
function chart(curves,active,t){
 const {g,w,h}=canvas(by('plot'));
 const X=x=>37+(w-51)*x/3,Y=z=>11+(h-37)*(.5-z/(2*limit));
 for(const y of [-limit,0,limit]){
   path(g,[[X(0),Y(y)],[X(3),Y(y)]],y?line:'#4a5154',1,y?[4,4]:[]);
   g.textAlign='right';g.fillStyle=grey;g.fillText(y.toFixed(1),X(0)-8,Y(y)+4)
 }
 for(let i=0;i<=3;i++){g.textAlign='center';g.fillText(String(i),X(i),h-4)}
 for(const name of [...names.filter(n=>n!==active),active]){
  const c=curves[name],points=[];
  for(let j=0;j<=290;j++){let s=c.end*j/290;points.push([X(s),Y(c.at(s)[0])])}
  g.globalAlpha=name===active?1:.58;
  path(g,points,palette[name],name===active?2.4:1.45);
  if(c.hit)circle(g,...points.at(-1),3,null,palette[name]);
 }
 g.globalAlpha=1;path(g,[[X(t),Y(.4)],[X(t),Y(-.4)]],'#eff6fd85');
 circle(g,X(t),Y(curves[active].at(t)[0]),4.1,'#111416',ink,1.2);
}
async function play(){
 const d=await read('control'),modes=by('modes').querySelectorAll('button');
 let mode='fit',delay=5,curves={},time=0,playing=false,last=0,anim=0,rig;
 const reduced=matchMedia('(prefers-reduced-motion:reduce)').matches;
 try{
   by('torus').hidden=false;
   rig=createTorus(by('torus'),{orbit:true,maxDpr:1.65,maxPixels:1450000});
   by('poster').hidden=true;document.querySelector('.fl-views').hidden=false;
   const cams=[by('default'),by('side'),by('top')];
   cams.forEach((b,i)=>b.onclick=()=>{
     if(i===0)rig.resetView();
     else rig.setView(i===1?{yaw:-73,pitch:25,distance:18.95}:{yaw:-25,pitch:72,distance:18.9});
     cams.forEach(btn=>btn.setAttribute('aria-pressed',String(btn===b)));
   });
   by('torus').addEventListener('pointerdown',()=>cams.forEach(b=>b.setAttribute('aria-pressed','false')));
 }catch{by('torus').hidden=true;by('poster').hidden=false;by('poster').querySelector('img').alt='Static reference view. The section diagram and trace carry the live motion.';
   const notice=el('span','Static view · Follow the section');notice.className='fl-views';by('vessel').append(notice)}
 function paint(){
   const c=curves[mode],z=c.at(time)[0],contact=c.hit&&time>=c.end-1e-9;
   if(rig)rig.setState({z,time,contact});
   cross(z,contact);chart(curves,mode,time);
   by('time').value=time;by('time').setAttribute('aria-valuetext',time.toFixed(3)+' of '+c.end.toFixed(3));
   by('when').textContent=time.toFixed(3)+' / 3';
   by('z').textContent=z.toFixed(3);by('gap').textContent=Math.max(0,limit-Math.abs(z)).toFixed(3);
   by('live').textContent=contact?'Contact':time>=c.end?'Clear at t = 3':'In bounds';by('live').dataset.hit=contact;
 }
 function toggle(on){
   cancelAnimationFrame(anim);playing=on;last=0;
   by('play').textContent=on?'Pause':time>=curves[mode].end?'Replay':'Play';
   by('play').setAttribute('aria-label',by('play').textContent+' simulation');
   if(on)anim=requestAnimationFrame(step);
 }
 function step(now){
   if(!playing)return;
   if(last)time=Math.min(curves[mode].end,time+Math.min(100,now-last)/2800);
   last=now;paint();
   if(time>=curves[mode].end)toggle(false);else anim=requestAnimationFrame(step)
 }
 function choose(run){
   curves=Object.fromEntries(names.map(n=>[n,trajectory(n,delay,d)]));
   pressed(modes,'mode',mode);
   const c=curves[mode];time=0;by('time').max=c.end;by('time').step=c.end/3000;
   by('lag').textContent=delay+(delay===1?' step':' steps');
   by('metric').textContent=mode==='pd'?'Continuous envelope':'Starts touching the wall';
   let count=mode==='open'?4096:mode==='pd'?0:d[mode].learned[delay].contacts;
   by('score').textContent=mode==='pd'?'0 ≤ z < 0.40':fmt(count)+' / 4,096';
   let note=mode==='open'?'Without any input every tested start touches the wall. The selected path first hits at t = '+c.end.toFixed(3)+'.':
     mode==='pd'?'Continuous feedback has no sensing delay here. Lean verifies its all-time bound on the stated box. The delay slider changes the two learned traces.':
     (mode==='fit'?'Trained with current observations. ':'Trained with delays of zero to five steps. ')+
     (c.hit?'This path touches at t = '+c.end.toFixed(3)+'. ':'This path stays clear through t = 3. ')+
     'Spectral radius '+d.challenge[mode][delay].fixed.rho.toFixed(3)+
     (d.challenge[mode][delay].fixed.rho>=1?' indicates a growing mode.':' indicates decay in the linear model.');
   by('explain').textContent=note;
   paint();toggle(run)
 }
 modes.forEach(b=>b.onclick=()=>{mode=b.dataset.mode;choose(!reduced)});
 by('delay').oninput=e=>{delay=Number(e.currentTarget.value);if(!['fit','lag'].includes(mode))mode='fit';choose(false)};
 by('delay').onchange=()=>{if(!reduced)toggle(true)};
 by('time').oninput=e=>{time=Math.min(curves[mode].end,Number(e.currentTarget.value));toggle(false);paint()};
 by('play').onclick=()=>{if(time>=curves[mode].end)time=0;toggle(!playing)};
 by('reset').onclick=()=>choose(false);
 document.addEventListener('visibilitychange',()=>{if(document.hidden)toggle(false)});
 const watch=new IntersectionObserver(([entry])=>{if(!entry.isIntersecting&&playing)toggle(false)});
 watch.observe(by('vessel'));
 choose(!reduced&&scrollY<innerHeight*.5&&!location.hash);
 new ResizeObserver(paint).observe(by('ring'));
}
function drawOutline(ref,model){
 const {g,w,h}=canvas(by('outline')),all=ref.concat(model);
 const xs=all.map(p=>p[0]),ys=all.map(p=>p[1]);
 const lo=Math.min(...xs),hi=Math.max(...xs),b=Math.min(...ys),t=Math.max(...ys);
 const scale=Math.min((w-54)/(hi-lo),(h-48)/(t-b)),X=x=>w*.5+(x-(lo+hi)/2)*scale,Y=y=>h*.5-(y-(t+b)/2)*scale;
 const spacing=[.05,.1,.2,.5,1,2,5].find(x=>x*scale>37)||10;
 for(let i=Math.ceil((b-(h/scale))/spacing);i*spacing<t+h/scale;i++){
  const y=Y(i*spacing);if(y>6&&y<h-6)path(g,[[0,y],[w,y]],i===0?'#61696b':'#23292a',1,i===0?[4,4]:[]);
 }
 for(let i=Math.ceil((lo-w/scale)/spacing);i*spacing<hi+w/scale;i++){
  const x=X(i*spacing);if(x>6&&x<w-6)path(g,[[x,0],[x,h]],'#23292a')
 }
 const proj=a=>a.map(([r,z])=>[X(r),Y(z)]);
 path(g,proj(ref),gold,2.7,[],true);g.fillStyle='#c2904d10';g.fill();
 path(g,proj(model),blue,1.85,[5,4],true);
 const l=spacing*scale;
 path(g,[[1,h-6],[1,h-1],[l+1,h-1],[l+1,h-6]],ink,1.5);g.fillStyle=grey;g.fillText(spacing+' m',1,h-12);
 g.textAlign='right';g.fillText('Z ↑',w-2,16);g.fillText('R →',w-2,h-3);
}
async function boundaries(){
 const [mast,sim]=await Promise.all([read('mast'),read('geometry')]);
 let source='mast',method='circle';
 const selector=by('shot'),tabs=by('source').querySelectorAll('button');
 for(const r of mast.records){
  const tr=document.createElement('tr');
  for(const [i,value] of [r.shot,r.accepted,r.steps,r.summary.hold_mm.median.toFixed(2),r.summary.shift_mm.median.toFixed(2),r.summary.better].entries()){
   const td=el(i?'td':'th',value);
   if(!i)td.scope='row';
   tr.append(td)
  }
  by('rows').append(tr)
 }
 const labels={circle:'Circle',ellipse:'Ellipse',fourier4:'4 harmonics',fourier12:'12 harmonics'};
 const buttons=Object.keys(labels).map(k=>{
   const b=el('button','');b.dataset.model=k;
   b.append(el('span',labels[k]),el('strong',''));
   b.onclick=()=>{method=k;redraw()};by('fits').append(b);return b;
 });
 function redraw(){
   const fromMast=source==='mast',k=selector.value;
   const s=fromMast?mast.records.find(x=>String(x.shot)===k):sim[k];
   if(!s)return;
   const curves=fromMast?s.example:s;
   const scores=fromMast?s.series.find(x=>x.index===s.example.index).shape_mm:
       Object.fromEntries(Object.entries(s.fits).map(([k,v])=>[k,v.symmetric_m*1000]));
   by('context').textContent=fromMast?'MAST '+k+' · '+s.example.time_s.toFixed(3)+' s · EFIT':s.name+' · Normalized flux '+s.level;
   by('reading').textContent=scores[method].toFixed(2)+' mm RMS';
   by('caption').textContent=fromMast?'At this time the reconstructed outline encloses '+s.series.find(x=>x.index===s.example.index).area_m2.toFixed(3)+' m². The error describes a fit to that outline.':
      'The inner contour encloses '+s.area_m2.toFixed(3)+' m². Its outer trace has an end gap of '+s.outer_end_gap_m.toFixed(2)+' m and is excluded from the area.';
   buttons.forEach(b=>b.querySelector('strong').textContent=scores[b.dataset.model].toFixed(2)+' mm');
   pressed(buttons,'model',method);
   drawOutline(fromMast?curves.reference:curves.sample_m,curves.approx[method]);
   by('outline').setAttribute('aria-label',by('context').textContent+', '+labels[method]+', '+by('reading').textContent)
 }
 function change(){
   pressed(tabs,'src',source);
   const m=source==='mast';
   by('source-name').textContent=m?'Discharge':'Model';
   by('file').href='static/fusion/'+(m?'mast':'geometry')+'.json';
   selector.replaceChildren(...(m?mast.records.map(r=>new Option(r.shot+(r.partition==='development'?' · Development':''),r.shot)):Object.entries(sim).map(([k,r])=>new Option(r.name,k))));
   selector.value=m?'30424':'diiid';redraw()
 }
 tabs.forEach(b=>b.onclick=()=>{source=b.dataset.src;change()});
 selector.onchange=redraw;change();new ResizeObserver(redraw).observe(by('outline'));
}
async function radial(){
 const d=await read('points'),control=by('radtime');
 function draw(){
  const f=d.frames[+control.value],{g,w,h}=canvas(by('disk'));if(!f)return;
  by('radt').textContent=Number(f.time).toFixed(4);
  const r=Math.min(w*.211,h*.345),x=w*.248,y=h*.52;
  for(let i=d.cells-1;i>=0;i--){
    const value=f.cn_means[i];
    const color='rgb('+[25+230*value,33+200*value,39+151*value].map(Math.round).join(',')+')';
    circle(g,x,y,d.faces[i+1]*r,null,color);
  }
  for(let i=1;i<=4;i++)circle(g,x,y,r*i/4,'#c5c4b859');
  path(g,[[x,y],[x+r,y]],ink,1.1);
  const X=r=>w*.533+r*(w*.407),Y=t=>y+r-2*r*t;
  for(const y0 of [0,.5,1])path(g,[[X(0),Y(y0)],[X(1),Y(y0)]],line);
  path(g,d.point_r.map((t,i)=>[X(t),Y(f.pointwise[i])]),gold,2);
  f.cn_means.forEach((q,i)=>{const x=X(d.centers[i]);path(g,[[X(d.faces[i]),Y(f.exact_means[i])],[X(d.faces[i+1]),Y(f.exact_means[i])]],'#f6e6d6',1);circle(g,x,Y(q),1.85,null,blue)});
  g.fillStyle=grey;g.font=(w<400?11:13)+'px system-ui';g.textAlign='center';
  g.fillText('32 annuli',x,h-14);g.fillText('Radius 0 – 1',X(.5),h-14);
  g.fillStyle=gold;g.fillText('Analytic curve',x,22);
  g.fillStyle=blue;g.fillText('Cell means',X(.5),22);
 }
 control.oninput=draw;draw();new ResizeObserver(draw).observe(by('disk'))
}
for(const load of [play,boundaries,radial])load().catch(e=>{
  by('error').hidden=false;by('error').textContent='Part of this experiment could not load. Refresh to retry or use the downloads below.';console.error(e)
});
