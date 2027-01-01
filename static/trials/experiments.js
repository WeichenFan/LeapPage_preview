(() => {
'use strict';
// Axisymmetric equilibrium. mm, microlitres, mN/m. z increases from apex to capillary.
const radius=0.75, target=7.5, density=960;
function profile(R,gamma,ds=.005,save=false,gravity=9.81){
 const B=density*gravity*1e-3/gamma;
 let r=ds,z=ds*ds/(2*R),p=ds/R,V=Math.PI*ds**4/(4*R),points=[[0,0]];
 const deriv=(x,y,a)=>[Math.cos(a),Math.sin(a),2/R-B*y-Math.sin(a)/x,Math.PI*x*x*Math.sin(a)];
 for(let i=0;i<9/ds;i++){
  const k=deriv(r,z,p), mid=(v,t)=>deriv(r+t*v[0],z+t*v[1],p+t*v[2]),l=mid(k,ds/2),m=mid(l,ds/2),n=mid(m,ds);
  const inc=j=>ds*(k[j]+2*l[j]+2*m[j]+n[j])/6;
  let dr=inc(0),dz=inc(1);
  if(r>=radius && r+dr<=radius && dr<0){
   let t=(radius-r)/dr; z+=t*dz; V+=t*inc(3);points.push([radius,z]);return {R,z,V,points};
  }
  if(p>Math.PI || (p>Math.PI/2 && p+inc(2)<Math.PI/2))break;
  r+=dr;z+=dz;p+=inc(2);V+=inc(3);if(save)points.push([r,z]);
 }
 return null;
}
function solve(g,ds=.005,gravity=9.81){
 let low=.8,high=0;
 for(let i=0;i<65;i++){
  let R=.8+i*.015, trial=profile(R,g,ds,false,gravity);
  if(!trial)continue;
  if(trial.V>=target){high=R;break}low=R;
 }
 if(!high)return null;
 for(let i=0;i<23;i++){
  let R=(low+high)/2, trial=profile(R,g,ds,false,gravity);
  if(trial && trial.V<target)low=R;else high=R;
 }
 return profile(high,g,ds,true,gravity);
}

const scenes=[
 {key:'drop',title:'The shape of a drop',field:'Surface tension',
  question:'Can we predict the outline of a drop before a robot makes it?',
  desc:'Gravity stretches a hanging drop. Surface tension pulls it back. Change the tension and compare the outline with the dashed 72 mN/m reference.',
  label:'Surface tension',input:[24,72,1,32],unit:'mN/m',
  limit:'These inputs are examples. The experimental test needs density and tension from a water–ethanol molecular simulation, then a separate camera image.',
  method:'<p>The Young–Laplace balance is γ(1/R₁ + 1/R₂) = Δp₀ − Δρgz, with z measured upward from the lowest point. We integrate the axisymmetric profile and vary apex curvature to match 7.5 µL at a pinned 0.75 mm rim. Density difference is fixed at 960 kg/m³. The animation sweeps tension through a series of static equilibria.</p><p>For each mixture, estimate liquid and vapor densities and surface tension independently. In a periodic slab with two interfaces, γ = Lᶻ ⟨Pᶻᶻ − (Pˣˣ + Pʸʸ)/2⟩ / 2. Freeze these inputs before comparing the predicted outline with a side view.</p><a href="https://cmpj2.icmp.lviv.ua/index.php/cmpj/article/view/57">Mixture simulations</a> · <a href="https://www.sciencedirect.com/science/article/pii/S002197971500466X">Pendant drops</a>'},
 {key:'paper',title:'Two drops on paper',field:'Wicking and pH',
  question:'How does a clear drop turn a blue spot pink?',
  desc:'The robot starts with a flat sheet of white paper. First it adds a blue-violet red cabbage indicator. Then it adds a clear acidic drop at the same spot. The center turns pink as the acid spreads.',
  label:'Time between drops',input:[1,7,.25,3],unit:'s',
  limit:'This model illustrates a possible color response. The spreading rates and colors need calibration on real paper.',
  method:'<p>Start with dry white paper. At 1 s, the indicator lands. After a delay Δ, a second drop lands. We model each radius as √(K × elapsed time since contact), with zero radius before contact. We use K = 24 mm²/s for the indicator and 16 mm²/s for the acid. The pink area lies inside both fronts.</p><p>The control substitutes neutral water. We assume no pink change in that case. The model omits dilution, finite drop volume and paper grain direction. Test it by filming both runs under the same lighting and comparing the two radii against time and a pH color reference.</p><a href="https://www.acs.org/education/activities/red-cabbage-indicator.html">American Chemical Society · Red cabbage indicator</a>'},
 {key:'glass',title:'A grip on glass',field:'Contact and friction',
  question:'Can a longer squeeze keep a wet glass plate from slipping?',
  desc:'A ledge supports the glass while the pads squeeze. The ledge retracts as the pads lift. The red mark tracks slip relative to the pads.',
  label:'Hold before lifting',input:[.05,1.5,.05,.25],unit:'s',
  limit:'An idealized squeeze film and an assumed friction law. The wet and dry predictions need independent force and slip measurements.',
  method:'<p>For circular parallel pads under constant normal force F, h(t) = [h₀⁻² + 4Ft/(3πμR⁴)]⁻½. Each pad has radius 10 mm and load 2 N. Water viscosity is 1 mPa·s and the initial gap is 25 µm. The drawing enlarges the film.</p><p>For illustration we hold friction fixed at lift onset and assume f = 0.12 + 0.48/(1 + (h/5 µm)²). A dry pad uses 0.60. At release the plate and pads have zero relative velocity. Assume the full pad load throughout the idealized lift window, even if the plate starts to slide. Relative slip in the first 60 ms is ½ max(0, g + a − 2Ff/m)t² with mass 0.15 kg and upward acceleration 1 m/s². This simplified model ignores static–kinetic transitions, roughness and pad deformation.</p>'}
];
const $=id=>document.getElementById('exp-'+id), modal=$('lab'), screen=$('screen'), ctx=screen.getContext('2d');
const hero=document.getElementById('trials'), buttons=[...hero.querySelectorAll('.exp-nav button')], art=[...hero.querySelectorAll('.exp-art img')];
const scaleButtons=[...modal.querySelectorAll('.exp-scales button')];
const shots=[
 [['lab','A robot prepares water–ethanol mixtures. Reserve one composition for a prediction before revealing its camera image.'],['surface','Start with water. In the mixture, count ethanol molecules near the interface and in the bulk. Use the simulated stress difference to estimate surface tension.']],
 [['sheet','A blue-violet indicator drop hangs above dry white paper. A second pipette will deliver clear acid to the same spot.'],['wicking','Liquid enters the spaces between cellulose fibers. The local acidity changes the color of the indicator. Is the pink edge behind the wet edge?']],
 [['glass','Grip opposite faces above a ledge. Vary the hold time, then withdraw the ledge as the pads rise. Track the red mark.'],['film','Water drains through gaps in the pads. Compare the wet and dry trials at the same hold time to separate drainage from rubber deformation.']]
];
function view(scale){
 scaleButtons.forEach((b,i)=>b.setAttribute('aria-pressed',String(i===scale)));
 const photo=scale!==2;
 $('inset').hidden=!photo;screen.hidden=photo;modal.querySelector('.exp-transport').hidden=photo;
 if(photo){
  stop();const [src,caption]=shots[index][scale];
  $('shot').src='static/trials/'+src+'.webp';$('story').textContent=caption;
 }
}
scaleButtons.forEach((b,i)=>b.onclick=()=>{view(i);if(i===2&&!playing&&!reduced.matches&&!observations&&!photo)play()});
const reduced=matchMedia('(prefers-reduced-motion: reduce)');
let index=0, rotate=!reduced.matches, timer, playing=false, frame, start, progress=0, observations=null, photo=null;
function automatic(on){
 rotate=on;clearInterval(timer);
 $('auto').textContent=on?'Ⅱ':'▶';
 $('auto').setAttribute('aria-label',on?'Pause scene changes':'Resume scene changes');
 if(on)timer=setInterval(()=>{if(!modal.open&&!document.hidden&&scrollY<hero.clientHeight*.8&&!hero.contains(document.activeElement))select((index+1)%3)},11000);
}
let photos=[];
function select(i){
 photos.forEach(clearTimeout);photos=[];
 hero.classList.toggle('paper-active',i===1);
 index=i;const s=scenes[i];
 art.forEach((x,k)=>x.classList.toggle('on',i===k));
 if(i===1&&!reduced.matches){
  [3,4].forEach((shot,k)=>photos.push(setTimeout(()=>{
   art.forEach((x,j)=>x.classList.toggle('on',j===shot));
  },[2800,5650][k])));
 }
 buttons.forEach((b,k)=>b.setAttribute('aria-pressed',String(i===k)));
 hero.querySelector('.exp-kicker').textContent='0'+(i+1)+'  /  '+s.field;
 document.getElementById('name').textContent=s.title;
 $('question').textContent=s.question;
}
const cyan='#91e5fc',amber='#ffd093',white='#f5f9ff',muted='#9db1c4',pi=Math.PI;
function stroke(pts,c,w=2,dash=[]){
 ctx.beginPath();pts.forEach(([x,y],i)=>i?ctx.lineTo(x,y):ctx.moveTo(x,y));
 ctx.setLineDash(dash);ctx.lineWidth=w;ctx.strokeStyle=c;ctx.stroke();ctx.setLineDash([]);
}
function text(s,x,y,c=white,size=25,align='left'){
 ctx.font='500 '+size+'px "Helvetica Neue",Arial,sans-serif';ctx.fillStyle=c;ctx.textAlign=align;ctx.fillText(s,x,y);
}
function fill(pts,c){
 ctx.beginPath();pts.forEach(([x,y],i)=>i?ctx.lineTo(x,y):ctx.moveTo(x,y));ctx.closePath();ctx.fillStyle=c;ctx.fill();
}
function grad(x,y,w,h,colors){
 const g=ctx.createLinearGradient(x,y,x+w,y+h);colors.forEach((c,i)=>g.addColorStop(i/(colors.length-1),c));return g;
}
function rect(x,y,w,h,c){ctx.fillStyle=c;ctx.fillRect(x,y,w,h)}
const steel=(x,w)=>grad(x,0,w,0,['#202932','#c2b6a1','#656363','#151f28','#405566','#e4f5ff','#222f39']);
function base(a,b){
 const g=ctx.createRadialGradient(540,400,15,540,400,650);g.addColorStop(0,'#1b2c39');g.addColorStop(1,'#070b10');rect(0,0,1100,900,g);
 for(let i=50;i<1080;i+=50)for(let j=115;j<800;j+=50)rect(i,j,1.7,1.7,'#526371');
 text(a,54,71,white,31);text(b,1046,71,cyan,27,'right');
}
const cache=new Map();
function drop(g){
 const k=Math.round(g*4)/4;
 if(!cache.has(k))cache.set(k,solve(k));
 return cache.get(k);
}
function lineFor(p){
 const xy=(x,z)=>[550+x*214,161+214*(p.z-z)];
 return [...p.points.map(([x,z])=>xy(-x,z)).reverse(),...p.points.map(([x,z])=>xy(x,z))];
}
function drawDrop(u,v){
 const g=observations||photo?v:Math.round((72+(v-72)*Math.min(1,u*1.4))*4)/4;
 const p=drop(g),pts=lineFor(p);
 base('Equilibrium profile',g+' mN/m');
 rect(389,95,322,66,steel(389,322));rect(389,157,322,4,'#dee5e7');
 fill(pts,grad(290,0,520,0,['#ffcb815c','#59452e44','#0e1c28cc','#04263988','#7fe2ff75']));
 if(photo){
  const {img,x,y,ppm}=photo,scale=214/ppm;
  ctx.save();ctx.beginPath();ctx.rect(26,92,1048,715);ctx.clip();
  ctx.drawImage(img,550-scale*x,161-scale*y,img.width*scale,img.height*scale);ctx.restore();
 }
 stroke(pts,cyan,4);
 stroke(lineFor(drop(72)),amber,2.6,[9,9]);
 stroke([[44,161],[44,375]],white,3);[161,375].forEach(y=>stroke([[37,y],[51,y]],white,3));
 text('1 mm',65,275,white,25);
 if(observations)for(const [z,left,right] of observations)for(const x of [left,right]){
  ctx.beginPath();ctx.arc(550+214*x,161+214*z,3.75,0,2*pi);ctx.fillStyle='#ff8977';ctx.fill();
 }
 text('Model   '+p.z.toFixed(3)+' mm',55,838,cyan,30);text(observations?'●   Camera edges':'– –   Reference',1045,838,observations?'#ff8977':amber,27,'right');
 $('readout').textContent='Final height   '+drop(v).z.toFixed(3)+' mm';
}
function paperState(t,delay,water=false){
 const wet=Math.sqrt(24*Math.max(0,t-1));
 return {wet,pink:water?0:Math.min(wet,Math.sqrt(16*Math.max(0,t-1-delay)))};

}
let grain,waterOnly=false;
$('control').onclick=()=>{
 waterOnly=!waterOnly;
 $('control').setAttribute('aria-pressed',String(waterOnly));
 $('control').textContent=waterOnly?'Use acid for the second drop':'Use water for the second drop';
 view(2);stop();paint(reduced.matches?1:0);if(!reduced.matches)play();
};
function drawPaper(u,delay){
 const t=10*u,{wet,pink}=paperState(t,delay,waterOnly),scale=17;
 base(t<1?'White paper':t<1+delay?'01   Blue-violet indicator':waterOnly?'02   Neutral water':'02   Clear acid',t.toFixed(2)+' s');
 const cx=550,cy=443;
 rect(108,146,890,605,'#03060e');
 rect(105,139,890,604,'#abbbdb');
 rect(105,139,890,601,grad(105,139,490,530,['#ffffff','#f4f3ee','#dedfdd']));
 function disk(r,stops){
  if(!r)return;
  const g=ctx.createRadialGradient(cx,cy,0,cx,cy,r*scale);
  stops.forEach(([u,c])=>g.addColorStop(u,c));
  ctx.fillStyle=g;ctx.beginPath();ctx.arc(cx,cy,r*scale,0,2*pi);ctx.fill();
 }
 disk(wet,[[0,'#47289a'],[.85,'#273b9f'],[.97,'#4649a3'],[1,'#6864b260']]);
 disk(pink,[[0,'#ff759c'],[.58,'#f22e78'],[.88,'#d81470'],[1,'#ad217c']]);
 if(!grain){
  grain=document.createElement('canvas');grain.width=890;grain.height=601;
  const pen=grain.getContext('2d');let seed=47;
  const rand=()=>((seed=seed*16807%2147483647)/2147483647);
  for(let i=0;i<42000;i++){
   const x=rand()*890,y=rand()*601,theta=rand()*2*pi,l=1+rand()*6;
   pen.strokeStyle=i%2?'#ffffff23':'#0014381c';pen.beginPath();pen.moveTo(x,y);
   pen.lineTo(x+l*Math.cos(theta),y+l*Math.sin(theta));pen.stroke();
  }
 }
 ctx.drawImage(grain,105,139);
 const timeLeft=t<1?1-t:1+delay-t;
 if(timeLeft>0&&timeLeft<=1){
  const r=15+12*timeLeft;
  const bead=ctx.createRadialGradient(cx-6,cy-6,1,cx,cy,r);
  bead.addColorStop(0,'#ffffff');bead.addColorStop(.24,t<1?'#585acf':'#efeff799');bead.addColorStop(1,t<1?'#190e5f':'#91a6cc99');
  ctx.beginPath();ctx.arc(cx,cy,r,0,2*pi);ctx.fillStyle=bead;ctx.fill();
 }
 stroke([[134,700],[219,700]],'#263747',4);text('5 mm',134,681,'#263747',21);
 text('Indicator   '+wet.toFixed(1)+' mm',55,838,cyan,30);
 text('Pink radius   '+pink.toFixed(1)+' mm',1045,838,'#ff95bc',30,'right');
 $('readout').textContent=t<1?'Dry white paper':t<1+delay?'Indicator spreading':waterOnly?'Water control · no pink predicted':'Blue rim   '+(wet-pink).toFixed(2)+' mm';
}
function gripState(hold){
 const h=1e6/Math.sqrt(1/(25e-6)**2+4*2*hold/(3*pi*.001*.01**4));
 const f=.12+.48/(1+(h/5)**2),a=Math.max(0,9.81+1-4*f/.15);
 return {h,f,slip:500*a*.06**2};
}
function drawGrip(u,hold){
 const lift=Math.max(0,Math.min(1,(u-.60)/.32)),t=hold*Math.min(1,u/.60);
 const {h}=gripState(t),end=gripState(hold),slip=end.slip*lift*lift;
 base(lift?'Lift · pad frame':'Hold · pad frame',lift?(60*lift).toFixed(0)+' ms':t.toFixed(2)+' s');
 const gap=4+h*3.25,y=196+slip*10;
 if(!lift)rect(398,631,304,33,steel(398,304));
 rect(465,y,170,435,grad(465,0,170,0,['#83bddbb0','#14334760','#213b4b90','#a5e8ff80']));
 stroke([[465,y],[635,y],[635,y+435],[465,y+435],[465,y]],'#a4cadf',3);
 for(let side of [-1,1]){
  ctx.save();ctx.translate(550,0);ctx.scale(side,1);
  rect(85,291,gap,204,grad(85,0,gap,0,['#4598c6','#93eeff','#1f688e']));
  rect(85+gap,263,143,260,grad(0,263,0,260,['#495562','#10161c','#414854']));
  for(let j=0;j<11;j++)rect(86+gap,276+22*j,94,5,'#070d13');
  rect(228+gap,235,116,316,steel(228+gap,116));rect(344+gap,312,160,162,steel(344+gap,160));
  ctx.restore();
 }
 stroke([[479,390],[621,390]],amber,3,[8,6]);rect(505,y+190,90,8,'#ff6047');
 text('Water   '+h.toFixed(1)+' µm',55,838,cyan,30);text('Slip   '+slip.toFixed(2)+' mm',1045,838,white,30,'right');
 text('Film enlarged   /   dashed line shows dry grip',550,790,muted,25,'center');
 $('readout').textContent='Slip after 60 ms   '+end.slip.toFixed(2)+' mm';
}
const param=$('param'),range=$('time'),file=$('file');
function paint(u){
 progress=Math.max(0,Math.min(1,u));range.value=Math.round(1000*progress);
 $('clock').textContent=Math.round(100*progress)+'%';
 const v=Number(param.value);$('value').textContent=v+' '+scenes[index].unit;
 [drawDrop,drawPaper,drawGrip][index](progress,v);
}
function stop(){
 playing=false;cancelAnimationFrame(frame);
 $('play').textContent=progress>=1?'Replay':'Play';
}
function tick(now){
 paint((now-start)/10000);
 if(progress>=1)stop();else frame=requestAnimationFrame(tick);
}
function play(){
 if(playing)return stop();
 if(progress>=1)paint(0);
 start=performance.now()-progress*10000;playing=true;$('play').textContent='Pause';frame=requestAnimationFrame(tick);
}
function clearPoints(){
 observations=null;photo=null;$('photo').value='';$('photo-state').textContent='';
 for(const id of ['x','y','ppm'])$(id).value='';
 param.disabled=false;range.disabled=false;$('play').disabled=false;
 $('clear').hidden=true;$('score').textContent='No observations loaded.';file.value='';
}
function openScene(i){
 stop();select(i);automatic(false);clearPoints();view(2);
 const d=scenes[i];
 $('title').textContent=d.title;$('field').textContent=d.field;
 $('param-label').textContent=d.label;$('limit').textContent=d.limit;
 $('desc').textContent=d.desc;$('method').innerHTML=d.method;
 $('next').textContent='Next   /   '+scenes[(i+1)%3].title+'  →';
 screen.setAttribute('aria-label',d.title+' · '+d.desc);
 modal.querySelectorAll('details').forEach(x=>x.open=false);
 $('match').hidden=i!==0;
 waterOnly=false;$('control').hidden=i!==1;$('control').setAttribute('aria-pressed','false');
 $('control').textContent='Use water for the second drop';
 [param.min,param.max,param.step,param.value]=d.input;
 if(!modal.open)modal.showModal();
 if(/^https?:$/.test(location.protocol))history.replaceState(history.state,'','#'+d.key+'-experiment');
 modal.scrollTop=0;paint(reduced.matches?1:0);stop();
 if(!reduced.matches)play();
}
function edges(csv,p){
 const rows=csv.trim().split(/\r?\n/);
 if(rows.shift().trim()!=='z_mm,left_mm,right_mm'||rows.length<3||rows.length>10000)throw Error('Expected the three named columns and 3–10,000 rows.');
 const data=rows.map(line=>{
  const fields=line.split(',');
  if(fields.length!==3||fields.some(x=>!x.trim()||!Number.isFinite(+x)))throw Error('Each row must contain three finite numbers.');
  return fields.map(Number);
 });
 let sum=0,worst=0,count=0,j=p.points.length-1;
 for(let i=0;i<data.length;i++){
  const [z,L,R]=data[i];
  if(z<0||z>3.1||L>0||R<0||L< -2.4||R>2.4||(i&&z<=data[i-1][0]))throw Error('Check units, signed edges and increasing depth. Display limits are ±2.4 mm across and 3.1 mm down.');
  if(z>p.z)continue;
  const h=p.z-z;
  while(j>1&&p.points[j-1][1]>h)j--;
  const [a,b]=p.points[j-1],[c,d]=p.points[j],rad=a+(c-a)*(h-b)/(d-b);
  sum+=(L+rad)**2+(R-rad)**2;worst=Math.max(worst,Math.abs(L+rad),Math.abs(R-rad));count++;
 }
 if(count<3)throw Error('Fewer than three rows overlap the prediction.');
 return {data,rms:Math.sqrt(sum/(2*count)),worst,count};
}
function lockView(){
 view(2);stop();paint(1);stop();param.disabled=true;range.disabled=true;$('play').disabled=true;$('clear').hidden=false;
}
$('overlay').onclick=async()=>{
 const chosen=$('photo').files[0];
 const [ppm,x,y]=['ppm','x','y'].map(id=>$(id).valueAsNumber);
 try{
  if(!chosen||!['image/png','image/jpeg','image/webp'].includes(chosen.type)||chosen.size>16000000)throw Error('Select a PNG, JPEG or WebP under 16 MB.');
  if(!(Number.isFinite(ppm)&&ppm>0&&Number.isFinite(x)&&x>=0&&Number.isFinite(y)&&y>=0))throw Error('Enter a positive pixel scale and both coordinates.');
  const img=await createImageBitmap(chosen);
  if($('photo').files[0]!==chosen||!modal.open)return;
  if(x>=img.width||y>=img.height)throw Error('The rim center is outside the photo.');
  photo={img,ppm,x,y};lockView();$('photo-state').textContent='Photo overlaid at the supplied calibration. The blue line is the model.';
 }catch(e){$('photo-state').textContent=e.message}
};
file.onchange=async()=>{
 const f=file.files[0];if(!f)return;
 view(2);stop();paint(1);stop();param.disabled=true;
 try{
  if(f.size>1000000)throw Error('CSV must be smaller than 1 MB.');
  const raw=await f.text();if(file.files[0]!==f||!modal.open)return;
  const {data,rms,worst,count}=edges(raw,drop(+param.value));
  observations=data;const depth=data[data.length-1][0]-drop(+param.value).z;const coverage=(Math.min(data[data.length-1][0],drop(+param.value).z)-data[0][0])/drop(+param.value).z;
  $('score').textContent='Overlap edge RMS '+(rms*1000).toFixed(1)+' µm · maximum '+(worst*1000).toFixed(1)+' µm · '+count+' of '+data.length+' rows overlap. Rows span '+(coverage*100).toFixed(1)+'% of model height. Deepest sample minus predicted tip '+(depth>0?'+':'')+depth.toFixed(3)+' mm. Only shared depths are scored.';
  range.disabled=true;$('play').disabled=true;$('clear').hidden=false;paint(1);
 }catch(e){file.value='';observations=null;if(!photo)clearPoints();$('score').textContent=e.message;paint(1)}
};
$('clear').onclick=()=>{clearPoints();paint(1);stop()};
$('auto').onclick=()=>automatic(!rotate);
buttons.forEach((b,i)=>b.onclick=()=>{automatic(false);select(i)});
$('start').hidden=$('auto').hidden=false;
$('start').onclick=()=>openScene(index);$('next').onclick=()=>openScene((index+1)%3);
$('close').onclick=()=>modal.close();modal.onclose=()=>{
 stop();clearPoints();
 if(/^https?:$/.test(location.protocol)&&linkedScene()>=0)history.replaceState(history.state,'',location.pathname+location.search);
};
$('play').onclick=play;
range.oninput=()=>{paint(+range.value/1000);stop()};
param.oninput=()=>{view(2);paint(1);stop()};
reduced.addEventListener('change',()=>{if(reduced.matches){automatic(false);stop()}});
const linkedScene=()=>scenes.findIndex(s=>location.hash==='#'+s.key+'-experiment');
addEventListener('hashchange',()=>{
 const i=linkedScene();
 if(i>=0)openScene(i);
 else {if(modal.open)modal.close();if(location.hash==='#paper'){automatic(false);select(1)}}
});
const fromLink=linkedScene();
if(fromLink>=0)openScene(fromLink);
else if(location.hash==='#paper'){automatic(false);select(1)}
else automatic(rotate);
})();
