/* A common film clock for the three sampled conditions. The scalar model has
   its own input range. Only explicit film choices move both clocks and dials. */
const pick=(node,q)=>node.querySelector(q);
const all=(node,q)=>Array.from(node.querySelectorAll(q));
const dec=(x,p=5)=>Number(x).toLocaleString('en-US',{maximumSignificantDigits:p}).replace(/^-/, '−');
const units=(x,u)=>dec(x)+(u?(/^[°%]/.test(u)?'':'\u2009')+u:'');
const motion=matchMedia('(prefers-reduced-motion: reduce)');
const economize=matchMedia('(prefers-reduced-data: reduce)');
const canStart=()=>!(motion.matches||economize.matches||navigator.connection?.saveData);
const fmt=s=>(Math.floor(s/60))+':'+(s%60).toFixed(2).padStart(5,'0');
export function mountFilm(box) {
  if(box.controller)return box.controller;
  const board=pick(box,'.pv-board'), labels=all(box,'.pv-select button');
  const film=all(box,'video.pv-view');
  const master=pick(box,'.pv-cinema'), bar=pick(box,'.pv-seek');
  const run=pick(box,'.pv-play'), vs=pick(box,'.pv-compare'), scale=pick(box,'.pv-rate');
  const expand=pick(box,'.pv-large'), note=pick(box,'.pv-warning');
  const alt=pick(box,'.pv-other'), altSelect=pick(alt,'select');
  const seconds=+box.dataset.duration, fps=+box.dataset.fps;
  let active=+box.dataset.start, second=active===0?2:0, compare=false;
  let wants=canStart(), visible=false, resume=false, hidden=false, animate=0;
  let t=0, serial=0, rate=1, connecting=false, scrubbing=false;
  const pair=()=>compare?[film[active],film[second]]:[film[active]];
  const now=()=>wants&&visible&&!hidden&&!document.hidden&&!scrubbing;
  const label=(b,s)=>{b.title=s;b.setAttribute('aria-label',s)};
  function playState() {
    const on=wants&&!scrubbing;
    run.dataset.on=String(on);
    label(run,(on?'Pause':'Play')+' experiment');
  }
  function display(s) {
    t=Math.max(0,Math.min(seconds,s));
    if(!scrubbing)bar.value=String(t);
    bar.setAttribute('aria-valuetext',t.toFixed(2)+' of '+seconds.toFixed(2)+' seconds');
    pick(box,'.pv-timer').textContent=fmt(t);
  }
  function stop(clock=false) {
    ++serial;connecting=false;cancelAnimationFrame(animate);
    if(clock&&film[active].readyState>0&&!scrubbing)display(film[active].currentTime);
    for(const f of film){f.pause();f.playbackRate=rate;}
    playState();
  }
  function goTo(v,s) {
    if(v.readyState===0)return;
    const at=Math.min(s,seconds-.51/fps);
    if(Math.abs(v.currentTime-at)>.002)v.currentTime=Math.max(0,at);
  }
  function move(s) {
    display(s);
    for(const v of pair())goTo(v,t);
  }
  function tick() {
    if(!now())return;
    const a=film[active];
    display(a.currentTime);
    if(compare){
      const b=film[second];
      const gap=b.currentTime-a.currentTime;
      if(Math.abs(gap)>1.35/fps&&!b.seeking&&a.currentTime<seconds-.12)goTo(b,t);
      else if(!b.seeking){
        const adjusted=Math.abs(gap)>.4/fps?rate*Math.max(.93,Math.min(1.07,1-gap*1.4)):rate;
        if(Math.abs(b.playbackRate-adjusted)>.002)b.playbackRate=adjusted;
      }
    }
    animate=requestAnimationFrame(tick);
  }
  function fault() {
    wants=false;stop();
    note.textContent='This clip could not play. Open the film directly or choose another setting.';
    note.hidden=false;
  }
  function load(v) {
    if(!v.hasAttribute('src') || v.error){
      v.muted=true;v.src=v.dataset.src;v.load();
    }
  }
  function start() {
    if(!now()||connecting)return;
    const current=pair();
    current.forEach(load);
    if(current.some(v=>v.readyState<2))return;
    if(t>seconds-.5/fps)move(0);
    const id=++serial;
    connecting=true;
    cancelAnimationFrame(animate);
    Promise.all(current.map(v=>{goTo(v,t);v.playbackRate=rate;return v.play()})).then(()=>{
      if(id!==serial)return;
      connecting=false;
      if(now())tick();else stop();
    }).catch(err=>{
      if(id!==serial)return;
      wants=false;stop();
      if(err.name!=='NotAllowedError'&&err.name!=='AbortError')fault();
    });
  }
  function redraw(syncModel=true) {
    stop();
    note.hidden=true;
    if(active===second)second=active===0?2:0;
    altSelect.value=String(second);
    for(const opt of altSelect.options) opt.disabled=Number(opt.value)===active;
    vs.setAttribute('aria-pressed',String(compare));
    alt.hidden=!compare;box.classList.toggle('pv-double',compare);
    const cur=labels[active];
    for (const [i,button] of labels.entries()) {
      const selected=active===i,v=film[i], show=selected||(compare&&i===second);
      button.setAttribute('aria-pressed',String(selected));
      const frame=v.parentElement;
      frame.hidden=!show;
      frame.style.order=selected?'1':'2';
      if(show){
        if(!v.poster)v.poster=v.dataset.poster;
        if(visible&&(wants||t>0||syncModel||compare))load(v);
        goTo(v,t);
      }
    }
    pick(box,'.pv-file').href=film[active].dataset.src;
    const reading=pick(box,'.pv-reading');if(reading)reading.textContent=cur.dataset.reading||'';
    pick(box,'.pv-caption').textContent=cur.dataset.caption;
    if(syncModel)box.dispatchEvent(new CustomEvent('condition',{detail:active}));
    box.dataset.selected=String(active);
    playState();start();
  }
  labels.forEach((button,i)=>button.addEventListener('click',()=>{
    if(i===second)second=active;
    active=i;redraw();
  }));
  vs.addEventListener('click',()=>{compare=!compare;redraw(false)});
  altSelect.addEventListener('change',()=>{second=Number(altSelect.value);redraw(false)});
  run.addEventListener('click',()=>{
    if(wants){wants=false;stop(true)}
    else{wants=true;visible=true;note.hidden=true;playState();start()}
  });
  board.addEventListener('click',()=>run.click());
  pick(box,'.pv-restart').addEventListener('click',()=>{
    stop();wants=true;visible=true;move(0);playState();start();
  });
  scale.addEventListener('change',()=>{
    rate=Number(scale.value);
    for(const v of pair())v.playbackRate=rate;
  });
  bar.max=String(seconds);bar.step=String(1/fps);
  function begin(){
    if(scrubbing)return;
    resume=wants;scrubbing=true;stop();
    for(const v of pair())load(v);
  }
  function finish(){
    if(!scrubbing)return;
    scrubbing=false;wants=resume;move(Number(bar.value));playState();start();
  }
  bar.addEventListener('input',()=>{begin();move(Number(bar.value))});
  for(const e of ['pointerup','change','pointercancel','blur','keyup'])bar.addEventListener(e,finish);
  function fullState(){label(expand,document.fullscreenElement?'Exit fullscreen':'View fullscreen')}
  if(!master.requestFullscreen || document.fullscreenEnabled===false)expand.hidden=true;
  else expand.addEventListener('click',async()=>{
    try{if(document.fullscreenElement)await document.exitFullscreen();else await master.requestFullscreen()}
    catch(_){if(film[active].webkitEnterFullscreen)film[active].webkitEnterFullscreen();else expand.hidden=true;}
  });
  document.addEventListener('fullscreenchange',fullState);
  for(const [i,v] of film.entries()){
    v.controls=false;
    v.addEventListener('error',()=>{if(pair().includes(v))fault()});
    v.addEventListener('loadedmetadata',()=>{
      if(Math.abs(v.duration-seconds)>.075){fault();return}
      if(pair().includes(v))goTo(v,t);
    });
    // A seek on a loaded film can need another frame without another loadeddata.
    // Resume only a waiting player. A running comparison corrects its own clock.
    const ready=()=>{
      const current=pair();
      if(now() && current.includes(v) && current.some(el=>el.paused))start();
    };
    v.addEventListener('loadeddata',ready);
    v.addEventListener('canplay',ready);
    v.addEventListener('seeked',ready);
    v.addEventListener('ended',()=>{
      if(i!==active || !now())return;
      stop();move(0);start();
    });
  }
  const screen=()=>{
    hidden=document.hidden;
    if(!now())stop(true);else start();
  };
  document.addEventListener('visibilitychange',screen);
  motion.addEventListener('change',()=>{if(motion.matches){wants=false;stop(true)}});
  if('IntersectionObserver' in window){
    new IntersectionObserver(entries=>{
      visible=entries[0].isIntersecting;
      if(visible)start();else stop(true);
    },{threshold:.04}).observe(master);
  }else visible=true;
  box.controller={active:()=>active,select:i=>{active=i;redraw(false)},refresh:()=>redraw(false)};
  redraw(false);display(0);
  box.dataset.mounted='true';
  return box.controller;
}
for(const box of all(document,'.pv'))mountFilm(box);
