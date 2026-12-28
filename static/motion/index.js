// Draw SI samples. Only circular advection and rigid rotation are analytical.
const el = id => document.getElementById(id);
const text = (id,v) => { el(id).textContent = v; };
const last = a => a[a.length-1];
const fmt = (n,d=2) => {
  const v = n.toFixed(d);
  return (Number(v) === 0 ? Math.abs(n).toFixed(d) : v).replace('-', '−');
};
function metric(id,n,unit,d) {
  const suffix = document.createElement('small');
  suffix.textContent = unit;
  el(id).replaceChildren(fmt(n,d)+' ',suffix);
}
function nearest(a,x) {
  let lo=0, hi=a.length-1;
  while (hi-lo>1) {
    const mid = (lo+hi)>>1;
    if (a[mid] < x) lo=mid;
    else hi=mid;
  }
  return Math.abs(a[lo]-x) < Math.abs(a[hi]-x) ? lo : hi;
}
function best(values,compare,begin=0,end=values.length) {
  let j=begin;
  for (let i=begin+1;i<end;++i) if(compare(values[i],values[j])) j=i;
  return j;
}
function check(data,key,columns=[]) {
  const a = data[key];
  if (!Array.isArray(a) || a.length<2 ||
      !a.every((v,i) => Number.isFinite(v) && (!i || v>a[i-1]))) throw Error(key);
  for (const name of columns) {
    const xs = data[name];
    if (!Array.isArray(xs) || xs.length!==a.length || !xs.every(Number.isFinite)) throw Error(name);
  }
}
function range(id,count,start,update) {
  const input=el(id);
  input.max = count-1;
  input.value = start;
  input.addEventListener('input',()=>update(+input.value));
}
function readout(id,v,description=v) {
  text(id+'-value',v);
  el(id).setAttribute('aria-valuetext',description);
}

// Use the actual layout width to keep all SVG tick labels at 12 CSS pixels.
const left=39, margin=17;
const tick = (x,y,t,anchor='middle') =>
  `<text x="${x}" y="${y}" text-anchor="${anchor}">${t}</text>`;
const line = (x1,y1,x2,y2,cls,style='') =>
  `<path class="${cls}" d="M${x1} ${y1}L${x2} ${y2}" ${style}/>`;
const dot = (x,y,cls) => `<circle cx="${x}" cy="${y}" r="4.6" class="${cls}"/>`;
const trace = (points,cls,style='') =>
  `<path class="${cls}" d="M${points}" fill="none" stroke-width="2" stroke-linejoin="round" ${style}/>`;
const xy = (x,y) => x.toFixed(2)+' '+y.toFixed(2);
function chart(id,axis,select,create) {
  const svg = el(id);
  const right = () => svg.clientWidth-margin;
  let selected=0, setMarker;
  function size() {
    if (!svg.clientWidth || !svg.clientHeight) return;
    const h=svg.clientHeight, edge=right();
    const x = v => left+(edge-left)*v/last(axis);
    svg.setAttribute('viewBox','0 0 '+svg.clientWidth+' '+h);
    const {base,marker} = create(edge,h,x);
    svg.innerHTML = base+'<g></g>';
    const cursor=svg.lastElementChild;
    setMarker = i => { cursor.innerHTML=marker(i); };
    setMarker(selected);
  }
  size();
  if ('ResizeObserver' in window) new ResizeObserver(size).observe(svg);
  else window.addEventListener('resize',size);
  function point(e) {
    const t = (e.clientX-svg.getBoundingClientRect().left-left)/(right()-left);
    select(nearest(axis,t*last(axis)));
  }
  svg.addEventListener('pointerdown', e => {
    if (!e.isPrimary || e.button!==0) return;
    svg.setPointerCapture(e.pointerId);
    point(e);
  });
  svg.addEventListener('pointermove', e => {
    if (svg.hasPointerCapture(e.pointerId)) point(e);
  });
  return i => { selected=i; setMarker?.(i); };
}

function wakePlot(w) {
  const radii=w.r_m, rates=w.omega_rad_s, ages=w.age_s;
  const speeds=radii.map((r,i)=>r*rates[i]);
  const core=nearest(radii,w.core_m), R=last(radii);
  const maximum=best(speeds,(a,b)=>a>b);
  el('wake-live').hidden=false;
  range('radius',radii.length,core,redraw);
  range('age',ages.length,nearest(ages,1.65),redraw);
  const mark=chart('speed',radii,i=>{
    el('radius').value=i;
    redraw();
  },(right,h,x)=>{
    const bottom=h-26, top=12;
    const max=Math.ceil(speeds[maximum]*2)/2;
    const y=v=>bottom-v*(bottom-top)/max;
    let base='';
    for(let j=0;j<=4;++j) {
      const v=max*j/4;
      base+=line(left,y(v),right,y(v),j?'grid':'zero')+tick(left-7,y(v)+4,Number(v.toFixed(2)),'end');
    }
    for(let j=0;j<=3;++j) {
      const v=j*R/3;
      base+=tick(x(v),h-4,Number(v.toFixed(2)));
    }
    base+=line(x(w.core_m),top,x(w.core_m),bottom,'zero','stroke-dasharray="3 4"');
    base+=trace(radii.map((r,i)=>xy(x(r),y(speeds[i]))).join('L'),'reference');
    return {base,marker:i=>line(x(radii[i]),bottom,x(radii[i]),y(speeds[i]),'active')+
      dot(x(radii[i]),y(speeds[i]),'point')};
  });
  function redraw() {
    const i=+el('radius').value, t=ages[+el('age').value];
    const r=radii[i], angular=rates[i], phase=t*angular;
    const turns = r ? fmt(phase/(2*Math.PI))+' turns' : 'fixed on the axis';
    readout('radius',fmt(r,3)+' m',fmt(r,3)+' metres, '+fmt(speeds[i],3)+' metres per second, '+turns);
    readout('age',fmt(t,3)+' s',fmt(t,3)+' seconds, '+turns+', '+fmt(w.sink_m_s*t*1000,1)+' millimetres of descent');
    text('rate-label',r===0 ? 'Rate limit at axis' : 'Angular rate');
    text('release-distance',fmt(w.speed_m_s*t,1)+' m travelled');
    metric('rate',angular,'rad/s',2);
    metric('linear',speeds[i],'m/s',3);
    if (r===0) text('turns','On axis');
    else metric('turns',phase/(2*Math.PI),'rev',2);
    metric('descent',w.sink_m_s*t*1000,'mm',1);
    mark(i);
    const scale=103/R;
    function section(sign) {
      const cx=sign<0?119:357, cy=119;
      const X=(v,a)=>cx+sign*scale*v*Math.cos(a);
      const Y=(v,a)=>cy-scale*v*Math.sin(a);
      const curve=radii.map((v,k)=>xy(X(v,t*rates[k]),Y(v,t*rates[k]))).join('L');
      const marks=radii.map((v,k)=>k%10?'':
        `<circle cx="${X(v,t*rates[k])}" cy="${Y(v,t*rates[k])}" r="1.8" fill="#f7f3ea"/>`).join('');
      // Side signs mirror the outward coordinate without distorting either section.
      const arrow=`M${cx+sign*109} ${cy+8}l${-sign*2} -22l${-sign*6} 8m${sign*6} -8l${sign*8} 5`;
      return `<g fill="none" stroke="#626466" stroke-width="1">
        <circle cx="${cx}" cy="${cy}" r="103"/>
        <circle cx="${cx}" cy="${cy}" r="${w.core_m*scale}" stroke-dasharray="3 5"/>
        <path d="M${cx} ${cy}h${103*sign}" stroke="#8e8f8e"/>
        <path d="M${cx-4} ${cy}h8m-4 -4v8" stroke="#e1ded7"/>
        <path d="${arrow}" stroke="#ff928b" stroke-width="2"/>
        <circle cx="${cx}" cy="${cy}" r="${r*scale}" stroke="#ff928b" stroke-opacity=".54"/>
        <path d="M${curve}" stroke="#f8f5ed" stroke-width="1.9" stroke-linejoin="round"/>
        ${marks}<circle cx="${X(r,phase)}" cy="${Y(r,phase)}" r="5.7" fill="#ff928b" stroke="#131519" stroke-width="2"/>
      </g>`;
    }
    el('orbits').innerHTML=section(-1)+section(1);
    el('orbits').setAttribute('aria-label',`After ${fmt(t,3)} seconds the row winds clockwise on the left and counterclockwise on the right. `+
      (r ? `The chosen tracer turns ${fmt(phase/(2*Math.PI))} revolutions.` : 'A tracer on the axis stays there.'));
  }
  text('wake-reading',`At the core radius of ${fmt(w.core_m)} m the tracer reaches ${fmt(speeds[maximum])} m/s. Move inwards and the angular rate rises, but the circle shrinks. At the centre the tracer stays on the axis.`);
  text('wake-law',`The ideal circulation Γ is ${fmt(w.gamma_m2_s)} m²/s and the core radius a is ${fmt(w.core_m)} m. The partner vortex lowers each centre at ${fmt(w.sink_m_s*1000,1)} mm/s. The section keeps its orientation at release.`);
  redraw();
}

function seatPlot(s,c,video) {
  const T=s.t_s, a=s.accel_m_s2;
  const q=s.torso_m.map(v=>1000*v), y=s.head_y_m.map(v=>1000*v);
  const peak=best(a,(v,b)=>v>b);
  const brake=nearest(T,1.2), stop=T.length-1;
  const lag=best(y,(v,b)=>v<b,peak,brake);
  const rebound=best(y,(v,b)=>v>b,lag,brake);
  const events={peak,lag,return:rebound,brake,stop};
  const input=el('sample');
  el('seat-live').hidden=false;
  function pick(i) {
    video.pause();
    draw(i);
  }
  range('sample',T.length,lag,pick);
  for (const [id,i] of Object.entries(events)) el(id).onclick=()=>{
    pick(i);
    text('selection',el('sample').getAttribute('aria-valuetext'));
  };
  const mark=chart('response',T,pick,(right,h,x)=>{
    const top=11, split=h*.29, lower=split+24, bottom=h-25;
    const magnitude = 10*Math.ceil(y.reduce((v,n,i)=>Math.max(v,Math.abs(n),Math.abs(q[i])),0)/10);
    const minA=-Math.ceil(s.brake_m_s2/5)*5;
    const drive=v=>split-(v-minA)*(split-top)/(30-minA);
    const offset=v=>(bottom+lower)/2-v*(bottom-lower)/(2*magnitude);
    let base='';
    const ticks=[0,1.2,2.4,last(T)].filter((t,i)=>i===3 || x(last(T))-x(t)>51);
    for (const t of ticks) {
      base+=line(x(t),top,x(t),bottom,'grid')+tick(x(t),h-5,Number(t.toFixed(2)));
    }
    for (const [map,labels] of [[drive,[30,0]],[offset,[magnitude,0,-magnitude]]]) {
      for (const v of labels) {
        base+=line(left,map(v),right,map(v),v===0?'zero':'grid')+
          tick(left-8,map(v)+4,fmt(v,0),'end');
      }
    }
    // The brake acceleration is right-continuous at the switches.
    let inputPath='';
    T.forEach((t,i)=>{
      if(i===brake || i===stop) inputPath+='L'+xy(x(t),drive(a[i-1]));
      inputPath+=(i?'L':'')+xy(x(t),drive(a[i]));
    });
    base+=trace(inputPath,'drive');
    base+=trace(T.map((t,i)=>xy(x(t),offset(q[i]))).join('L'),'reference','stroke-dasharray="5 4"');
    base+=trace(T.map((t,i)=>xy(x(t),offset(y[i]))).join('L'),'active');
    return {base,marker(i) {
      const at=x(T[i]);
      return line(at,top,at,bottom,'active','stroke-opacity=".55"')+
        dot(at,drive(a[i]),'drive surround')+
        dot(at,offset(q[i]),'reference surround')+
        dot(at,offset(y[i]),'point');
    }};
  });
  const frameFor=i=>nearest(c.sim_s,c.trigger_s+T[i]);
  let current=-1;
  function draw(i) {
    if (current===i) return;
    current=i;
    input.value=i;
    readout('sample',fmt(T[i],3)+' s',
      fmt(T[i],3)+' seconds. Head '+fmt(y[i],1)+' millimetres. Slide '+fmt(q[i],1)+
      ' millimetres. Acceleration '+fmt(a[i],1)+' metres per second squared.');
    for(const [id,k] of Object.entries(events)) el(id).setAttribute('aria-pressed',String(i===k));
    const theta=s.pitch_rad[i]*180/Math.PI;
    metric('accel',a[i],'m/s²',1);
    metric('head',y[i],'mm',1);
    metric('torso',q[i],'mm',1);
    metric('pitch',theta,'°',2);
    mark(i);
    const p=224+q[i]*128/220;
    el('slide').setAttribute('transform',`translate(${p} 206)`);
    el('lever').setAttribute('transform',`translate(${p} 206) rotate(${theta})`);
    let spring='M54 181H68';
    for(let j=0;j<16;++j)
      spring+='L'+xy(68+(j+.5)*(p-122)/16,181+(j%2?6:-6));
    el('spring').setAttribute('d',spring+`L${p-54} 181H${p-32}V194`);
    el('damper').setAttribute('d',`M${p-40} 205H${p-130}m0 -6v12`);
    el('fixture').setAttribute('aria-label',`At ${fmt(T[i],3)} seconds the slide offset is ${fmt(q[i],1)} mm, the head offset is ${fmt(y[i],1)} mm and the pitch is ${fmt(theta)} degrees.`);
    const within=c.trigger_s+T[i]<=last(c.sim_s)+.000001;
    el('sample-frame').disabled=!within;
    text('sample-frame',within ? `Film frame at ${fmt(c.film_s[frameFor(i)])} s ↑` : 'Outside the film excerpt');
    text('seat-reading',`The head centre falls ${fmt(-y[lag],1)} mm behind its starting position at ${fmt(T[lag],3)} s, then reaches ${fmt(y[rebound],1)} mm ahead in the sampled rebound. At the selected instant the car travels at ${fmt(s.speed_m_s[i],2)} m/s.`);
  }
  text('seat-law',`Braking at ${fmt(s.brake_m_s2,1)} m/s² brings the car to rest at ${fmt(last(T),3)} s. At this last sample the head centre is still ${fmt(y[stop],2)} mm forward. The film holds the final pose. The slide and hinge start at rest in the car. A fourth-order Runge–Kutta solver advances the coupled equations at ${s.hz.toLocaleString('en-US')} Hz. The drive remains prescribed.`);
  draw(lag);
  return {draw,frame:()=>c.film_s[frameFor(+input.value)]};
}

function linkMovie(s,c,video,fixture) {
  const notice=el('movie-note');
  let pending, preview=null;
  function seek(seconds,play) {
    notice.hidden=true;
    preview=play?null:seconds;
    video.pause();
    if(video.readyState>=1) video.currentTime=seconds;
    else {
      pending=seconds;
      video.preload='metadata';
      if(video.networkState!==video.NETWORK_LOADING) video.load();
    }
    video.scrollIntoView({block:'center'});
    video.focus({preventScroll:true});
    if(play) video.play().catch(()=>{
      if(!video.error) {
        notice.textContent='Use the player’s play control to start the film.';
        notice.hidden=false;
      }
    });
  }
  video.addEventListener('loadedmetadata',()=>{
    if(pending!==undefined) {
      video.currentTime=pending;
      pending=undefined;
    }
  });
  // A media timestamp identifies the presented frame. A running playhead
  // falls between timestamps and belongs to the earlier frame instead.
  function sync(film,presented,follow) {
    if (film>last(c.film_s)+.0001) {
      text('clock','Film · '+fmt(film)+' s');
      if(follow) fixture.draw(s.t_s.length-1);
      return;
    }
    let k=nearest(c.film_s,film);
    if(!presented && k>0 && c.film_s[k]>film+.0001) --k;
    const sim=c.sim_s[k], local=sim-c.trigger_s;
    const t=Math.max(0,Math.min(last(s.t_s),local));
    const clock=local<0 ? 'Scene '+fmt(sim,3)+' s' :
      'Fixture '+fmt(t,3)+' s'+(local>=last(s.t_s)?' · stopped':'');
    text('clock','Film '+fmt(c.film_s[k])+' s  ·  '+clock);
    if(follow) fixture.draw(nearest(s.t_s,t));
  }
  const presentedFrames=typeof video.requestVideoFrameCallback==='function';
  let frameRequest=null;
  function followFrame(now,frame) {
    frameRequest=null;
    if(video.paused) return;
    sync(frame.mediaTime,true,true);
    if(frame.mediaTime<last(c.film_s)) frameRequest=video.requestVideoFrameCallback(followFrame);
  }
  function watch() {
    if(presentedFrames && !video.paused && frameRequest===null)
      frameRequest=video.requestVideoFrameCallback(followFrame);
  }
  video.addEventListener('play',()=>{
    preview=null;
    watch();
  });
  video.addEventListener('timeupdate',()=>{
    if(!presentedFrames || video.currentTime>last(c.film_s)+.04)
      sync(video.currentTime,false,!video.paused);
  });
  video.addEventListener('seeked',()=>{
    // A frame lookup may round to a slightly different time. Preserve
    // the selected solver sample until the viewer starts playback.
    const lookup=preview!==null && Math.abs(video.currentTime-preview)<.01;
    sync(video.currentTime,false,!lookup);
    preview=null;
    watch();
  });
  watch();
  document.addEventListener('visibilitychange',()=>{ if(document.hidden) video.pause(); });
  el('jump-wing').onclick=()=>seek(0,true);
  el('jump-car').onclick=()=>seek(c.film_s[nearest(c.sim_s,c.trigger_s-.08)],true);
  el('jump-wing').disabled=el('jump-car').disabled=false;
  el('sample-frame').onclick=()=>seek(fixture.frame(),false);
  if(video.currentTime>0) sync(video.currentTime,false,!video.paused);
}

const movie=el('traverse');
movie.addEventListener('error',()=>{
  text('movie-note','The film could not load. The two interactive studies work independently.');
  el('movie-note').hidden=false;
});
async function load() {
  const response=await fetch(new URL('./data.json?v=gate55',import.meta.url));
  if(!response.ok) throw Error('Motion data unavailable');
  const {wake:w,seat:s,clock:c}=await response.json();
  check(w,'r_m',['omega_rad_s']);
  check(w,'age_s');
  check(s,'t_s',['torso_m','head_y_m','pitch_rad','accel_m_s2','speed_m_s']);
  check(c,'film_s',['sim_s']);
  check(c,'sim_s');
  if(![w.speed_m_s,w.core_m,w.gamma_m2_s,w.sink_m_s,s.brake_m_s2,s.hz,c.trigger_s].every(Number.isFinite))
    throw Error('Missing model parameters');
  const initial = location.hash;
  wakePlot(w);
  const fixture=seatPlot(s,c,movie);
  linkMovie(s,c,movie,fixture);
  // The plots above a deep link acquire their height after the fetch.
  if(initial==='#seat' || initial==='#wake') {
    requestAnimationFrame(()=>{
      if(location.hash===initial) el(initial.slice(1)).scrollIntoView();
    });
  }
}
load().catch(()=>{
  text('load-error','The numerical data could not load. Reload the page to retry. The film and model notes are still available.');
  el('load-error').hidden=false;
});
