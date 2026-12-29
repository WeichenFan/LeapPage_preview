// LeanSim G1 replay. This module only mounts sections that opt in by URL.
const cameras = {
  track:   {yaw:-42,pitch:7,distance:3.82,focus:'body'},
  profile: {yaw:-90,pitch:6,distance:3.91,focus:'body'},
  knees:   {yaw:-56,pitch:8,distance:1.33,focus:'knees'},
  feet:    {yaw:-55,pitch:8,distance:1.23,focus:'feet'}
};
const fixed=(x,n=2)=>Number(x.toFixed(n)).toFixed(n).replace('-','−');
const speedText=x=>fixed(x,Math.abs(x)>0&&Math.abs(x)<.01?5:3);
const controls=r=>(r.frames-1)/4;
const end=r=>controls(r)*.02;
const title=r=>r.kind==='home'?'Untrained · Home pose':r.kind==='fixture'?'Untrained · Test motion':
  r.update===0?'Initial policy':'Update '+r.update.toLocaleString('en-US');
function validate(r){
  const n=r.frames;
  if(r.version!==1||!Number.isInteger(n)||n<5||n>2001||(n-1)%4||r.dt!==.005||
     !['actor','fixture','home'].includes(r.kind)||!/^motion(?:-[0-9]+-[a-f0-9]{16})?\.gz(?:\?v=[a-f0-9]{16})?$/.test(r.motion))
    throw Error('Unexpected motion metadata.');
  if(r.kind==='home')return;
  const softEnd=r.fall==null?controls(r):r.fall-1;
  if(!Number.isFinite(r.command)||!(r.threshold>0)||!Number.isInteger(r.settle)||r.settle<0||
     !Number.isInteger(softEnd)||softEnd<0||softEnd>controls(r)||
     r.score?.count!==Math.max(0,softEnd-r.settle)||
     (r.score.count?!Number.isFinite(r.score.mean):r.score.mean!==null)||
     ![r.speed,r.left,r.right].every(a=>Array.isArray(a)&&a.length===n&&a.every(Number.isFinite))||
     r.contact?.length!==n||!/^[0-3]+$/.test(r.contact))throw Error('Invalid observations.');
}
function makeChart(canvas){
  const plot=canvas.getContext('2d'),cache=document.createElement('canvas'),ink=cache.getContext('2d');
  let data=null,w,h,px,pos=0,values=[];
  const x=u=>6+(w-12)*u;
  function paint(u=pos){
    pos=u;
    if(!data||w<=12)return;
    plot.clearRect(0,0,w,h);plot.drawImage(cache,0,0,w,h);
    const at=x(u);
    plot.fillStyle='#f4f0e8';plot.fillRect(at-.65,3,1.3,h-6);
    const y=values[Math.min(data.frames-1,Math.floor(u*(data.frames-1)+1e-7))]??h*.5;
    plot.beginPath();plot.arc(at,y,4.5,0,Math.PI*2);plot.fill();
    plot.strokeStyle='#101314';plot.lineWidth=1.3;plot.stroke();
  }
  function refresh(r=data){
    if(!r)return;
    data=r;w=canvas.clientWidth;h=canvas.clientHeight;
    if(w<=12||!h)return;
    px=Math.max(1,Math.min(3,devicePixelRatio||1));
    for(const node of [canvas,cache]){
      node.width=Math.round(w*px);node.height=Math.round(h*px);
    }
    plot.setTransform(px,0,0,px,0,0);ink.setTransform(px,0,0,px,0,0);
    const speed=r.speed||[],lo=Math.min(0,r.command??0,...speed),hi=Math.max(0,r.command??0,...speed);
    const y=v=>hi>lo?h-9-(v-lo)*(h-18)/(hi-lo):h*.5;
    values=speed.map(y);
    function line(ax,ay,bx,by,color,width=1,dash=[]){
      ink.setLineDash(dash);ink.beginPath();ink.moveTo(ax,ay);ink.lineTo(bx,by);
      ink.strokeStyle=color;ink.lineWidth=width;ink.stroke();
    }
    for(let i=0;i<=end(r);i++)line(x(i/end(r)),4,x(i/end(r)),h-4,'#ffffff17');
    line(x(0),y(0),x(1),y(0),'#ffffff42');
    if(speed.length){
      line(x(0),y(r.command),x(1),y(r.command),'#e6cfadcf',1.15,[4,4]);
      const split=r.fall===null?r.frames-1:r.fall*4;
      function trace(from,to,color){
        ink.setLineDash([]);ink.beginPath();ink.lineJoin='round';
        for(let i=from;i<=to;i++)ink.lineTo(x(i/(r.frames-1)),values[i]);
        ink.lineWidth=1.55;ink.strokeStyle=color;ink.stroke();
      }
      trace(0,split,'#f0eee7');
      if(r.fall!==null){
        trace(split,r.frames-1,'#8e9292');
        const when=x(split/(r.frames-1));
        line(when,4,when,h-4,'#e2a776',1.1);
        ink.beginPath();ink.moveTo(when-4,1);ink.lineTo(when,7);ink.lineTo(when+4,1);
        ink.fillStyle='#e2a776';ink.fill();
      }
    }
    paint();
  }
  return {paint,refresh};
}

export function mountG1(root){
  if(!root?.dataset.g1Src||root.dataset.g1Mounted)return;
  const src=new URL(root.dataset.g1Src,document.baseURI);
  if(src.origin!==new URL(import.meta.url).origin)return;
  root.dataset.g1Mounted='yes';
  const one=name=>root.querySelector('.g1-'+name);
  const elements=Object.fromEntries(['model','notice','views','live','actual','left','right','lsole','rsole',
      'fall','target','play','scrub','clock','rate','below','runs','result','protocol','timing','source','chart'].map(s=>[s,one(s)]));
  const {model,notice,play,scrub,rate}=elements;
  const chart=makeChart(elements.chart);
  const stop=new AbortController();
  const listen=(node,type,fn)=>node.addEventListener(type,fn,{signal:stop.signal});
  const cams=[...root.querySelectorAll('[data-g1-view]')];
  const motion=matchMedia('(prefers-reduced-motion: reduce)');
  const views=Object.keys(cameras);
  let run=null,view=null,ready=false,loading=false,closed=false,initial=false,last=-1,progress=0;
  let choices=[],activeCamera='track',rateIndex=0;
  const rates=[1,.5,.25];
  const clockNow=elements.clock.querySelector('b'),clockEnd=elements.clock.querySelector('span');
  const standard=elements.source.querySelector('span');
  const path=play.querySelector('path');
  const describe=(message,visible=true)=>{notice.textContent=message;notice.hidden=!visible};
  function playing(active){
    if(play.dataset.playing===String(active))return;
    play.dataset.playing=String(active);
    play.setAttribute('aria-label',active?'Pause G1 replay':'Play G1 replay');
    path.setAttribute('d',active?'M5 4h5v16H5ZM14 4h5v16h-5Z':'M7 3.6 21 12 7 20.4Z');
  }
  function toggle(){
    if(!view||!ready)return;
    view.playing?view.pause():view.play();
  }
  function camera(key,apply=true){
    if(!Object.hasOwn(cameras,key))return;
    activeCamera=key;
    for(const b of cams)b.setAttribute('aria-pressed',String(b.dataset.g1View===key));
    if(apply)view?.setView(cameras[key]);
  }
  function frame({time,playing:active}){
    if(!ready||closed||!run)return;
    const seconds=Math.max(0,Math.min(time,end(run)));
    const i=Math.min(run.frames-1,Math.floor(seconds/run.dt+1e-7));
    progress=seconds;
    playing(active);
    chart.paint(seconds/end(run));
    if(i===last)return;
    last=i;
    scrub.value=String(i*run.dt);
    const stamp=fixed(i*run.dt,3);
    clockNow.textContent=stamp;
    scrub.setAttribute('aria-valuetext',stamp+' of '+fixed(end(run))+' seconds');
    if(!run.speed)return;
    elements.actual.textContent=fixed(run.speed[i]);
    elements.left.textContent=fixed(run.left[i],0)+'°';
    elements.right.textContent=fixed(run.right[i],0)+'°';
    for(const [node,bit] of [[elements.lsole,1],[elements.rsole,2]]){
      const yes=Boolean(Number(run.contact[i])&bit);
      node.textContent=yes?'Yes':'No';node.dataset.on=String(yes);
    }
    elements.fall.hidden=run.fall==null||i<4*run.fall;
  }
  function seek(t){
    if(!ready)return;
    if(view){view.pause();view.seek(t)}
    else frame({time:t,playing:false});
  }
  function explain(r){
    const measured=r.kind!=='home';
    standard.textContent=r.kind!=='actor'?title(r):'MuJoCo · '+title(r);
    elements.live.hidden=!measured;
    elements.below.hidden=false;
    elements.fall.hidden=true;
    const result=elements.result;
    result.replaceChildren();
    const strong=document.createElement('strong');
    if(!measured){
      strong.textContent='Untrained home pose.';
      result.append(strong,' The same model pose is held throughout this timing check.');
      elements.protocol.textContent='A single home keyframe is repeated. No trial measurements are shown.';
      elements.timing.textContent='';
      return;
    }
    const threshold=Number((r.threshold*100).toFixed(4));
    elements.target.textContent='Target '+fixed(r.command);
    if(r.fall!==null)elements.fall.textContent='Fall · '+fixed(r.fall*.02)+' s';
    if(r.kind==='fixture')strong.textContent='Untrained test motion. ';
    strong.textContent+=r.fall===null?'No fall in '+Number(end(r).toFixed(3))+' s.':
      'Fall at '+fixed(r.fall*.02)+' s.';
    const summary=r.score.count?' Mean forward speed was '+speedText(r.score.mean)+' m/s against a '+fixed(r.command)+
      ' m/s command.':' No control steps qualified for a mean speed.';
    result.append(strong,summary);
    elements.protocol.textContent='The solid trace shows forward pelvis speed along the robot’s heading. The dashed line marks the command. The speed axis fits each recording and includes zero. On a full recording, each vertical interval marks one second.'+
      (r.fall!==null?' The amber marker shows the first fall. Any motion after it is dimmed in the trace and excluded from scoring.':'')+
      ' The screen shows knee joint angles in degrees. A foot counts as in contact if the lowest point of its sole is less than '+threshold+' cm above the floor. This threshold does not measure force.';
    const start=r.settle+1,finish=r.fall===null?controls(r):r.fall-1;
    const windowText=r.score.count?'The mean uses the '+r.score.count+' eligible post-action samples from control '+start+' through '+finish+'.':
      'There are no eligible samples after the '+r.settle+' settling controls.';
    elements.timing.textContent=(r.kind==='actor'?title(r)+' uses '+(r.actor==='ema'?'exponentially averaged':'live')+' weights. ':'')+
      'The recording contains '+r.frames.toLocaleString('en-US')+' poses at 5 ms intervals. The player interpolates the poses, while numbers use the latest recorded sample. Each action spans four samples. '+windowText+
      ' Scoring excludes the first '+r.settle+' controls and ends before a fall.';
  }
  function freeze(locked){
    ready=!locked&&!!run;
    play.disabled=rate.disabled=locked||!view;
    scrub.disabled=locked;
    for(const c of cams)c.disabled=locked||!view;
    elements.runs.setAttribute('aria-busy',String(locked));
    if(locked)playing(false);
  }
  async function select(r){
    if(closed||loading||r===run)return;
    loading=true;
    const first=Number(root.dataset.g1Start);
    const start=run===null?(Number.isFinite(first)?Math.max(0,first):0):progress;
    view?.pause();freeze(true);
    describe('Loading the replay…');model.style.visibility='hidden';
    let issue='';
    try{
      const url=new URL(r.motion,src);
      if(!view){
        const {createG1}=await import('../../humanoid/g1-viewer.js');
        if(closed)return;
        view=await createG1(model,{motion:url,onFrame:frame,onReset:()=>camera('track',false)});
        if(closed){view.destroy();return}
      }else await view.load(url);
      if(view.frameCount!==r.frames||Math.abs(view.duration-end(r))>1e-9)
        throw Error('Motion and chart disagree.');
      if(activeCamera!=='track')view.setView(cameras[activeCamera]);
      model.style.visibility='';
    }catch(error){
      if(closed)return;
      view?.destroy();view=null;
      issue='3D replay unavailable. Scrub the recorded values below.';
      console.warn('G1 replay:',error.message);
    }finally{loading=false}
    if(closed)return;
    run=r;last=-1;
    describe(issue,Boolean(issue));
    for(const b of choices)b.setAttribute('aria-pressed',String(b.record===run));
    scrub.max=String(end(r));scrub.step=String(r.dt);
    clockEnd.textContent='/ '+fixed(end(r))+' s';
    explain(r);chart.refresh(r);freeze(false);
    view?.setRate(rates[rateIndex]);
    seek(Math.min(start,end(r)));
  }
  async function begin(){
    if(closed||initial)return;
    initial=true;
    describe('Loading the replay…');
    try{
      const response=await fetch(src,{signal:stop.signal});
      if(!response.ok)throw Error('Recording unavailable.');
      const data=await response.json(),runs=data.runs??[data];
      if(data.version!==1||!runs.length)throw Error('No recordings.');
      runs.forEach(validate);
      choices=[...runs].sort((a,b)=>a.update-b.update).map(r=>{
        const b=document.createElement('button');
        b.type='button';b.textContent=r.kind==='actor'?r.update.toLocaleString('en-US'):title(r);b.record=r;
        b.title=title(r);b.setAttribute('aria-label',title(r));
        b.setAttribute('aria-pressed','false');
        listen(b,'click',()=>select(r));elements.runs.append(b);
        return b;
      });
      if(choices.length===1)elements.runs.hidden=true;
      elements.runs.dataset.many=String(choices.length>=4);
      await select(runs[0]);
    }catch(error){
      if(closed)return;
      describe('This recording could not be loaded.');
      console.warn('G1 observations:',error.message);
    }
  }
  listen(play,'click',toggle);
  listen(rate,'click',()=>{
    rateIndex=(rateIndex+1)%rates.length;
    view?.setRate(rates[rateIndex]);
    rate.textContent=['1×','½×','¼×'][rateIndex];
    rate.setAttribute('aria-label','Playback speed, '+['real time','half speed','quarter speed'][rateIndex]);
  });
  listen(scrub,'pointerdown',()=>view?.pause());
  listen(scrub,'input',()=>seek(scrub.valueAsNumber));
  listen(scrub,'keydown',e=>{
    if(e.altKey||e.ctrlKey||e.metaKey)return;
    if(e.key===' '||e.key==='k'){e.preventDefault();if(!e.repeat)toggle()}
    if(['1','2','3','4'].includes(e.key)&&view){e.preventDefault();camera(views[Number(e.key)-1])}
  });
  for(const b of cams)listen(b,'click',()=>camera(b.dataset.g1View));
  listen(motion,'change',()=>{if(motion.matches)view?.pause()});
  listen(model,'webglcontextlost',()=>{freeze(true);describe('The 3D view is reconnecting…')});
  listen(model,'webglcontextrestored',()=>{if(run){freeze(false);describe('',false)}});
  const resize=new ResizeObserver(()=>{if(run)chart.refresh(run)});resize.observe(elements.chart);
  const near=new IntersectionObserver(items=>{
    if(items[0].isIntersecting){near.disconnect();begin()}
  },{rootMargin:'400px 0px'});
  const inView=new IntersectionObserver(items=>{if(!items[0].isIntersecting)view?.pause()});
  near.observe(root);inView.observe(one('deck'));
  listen(window,'pagehide',e=>{if(e.persisted)view?.pause();else destroy()});
  function destroy(){
    if(closed)return;
    closed=true;stop.abort();view?.destroy();near.disconnect();inView.disconnect();
    resize.disconnect();delete root.dataset.g1Mounted;elements.runs.replaceChildren();
  }
  return {destroy};
}
document.querySelectorAll('section[data-g1-src]').forEach(mountG1);
