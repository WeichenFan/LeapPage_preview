// Load only the rendition that the common player will actually use.
const small=matchMedia("(max-width: 720px)").matches||navigator.connection?.saveData;
const player=document.querySelector(".pv");
if(small)for(const el of player.querySelectorAll("video[data-small]"))el.dataset.src=el.dataset.small;
const launch=import("./projection.js?v=10").then(({mountFilm})=>mountFilm(player));

async function study(root) {
  const el=s=>root.querySelector(s), status=el("#rs-status");
  function check(good){if(!good)throw new Error("Return study is inconsistent");}
  const u=new URL(root.dataset.sweep,document.baseURI);
  check(u.origin===location.origin);
  const res=await fetch(u,{mode:"same-origin"});
  check(res.ok);
  const {loads,winds,delays,codes,grid}=await res.json();
  const titles=["Caught","Missed","Reserve reached"],letters=["✓","×","–"];
  check(codes.join("|")==="caught|missed|reserve|unresolved"&&
    loads.join(",")==="330,340,350,360,370"&&winds.join(",")==="-6,-4,-2,0,2,4,6,8,10,12,14");
  check(delays.length===28&&delays.every((v,i)=>v===(i===0 ? .11 : (i+1)/10)));
  check(grid.length===loads.length&&grid.every(plane=>plane.length===delays.length&&plane.every(row=>/^[012]{11}$/.test(row))));
  const controller=await launch, presets=[[4,0,5],[4,27,5],[0,0,5]];
  check(presets.every(([l,d,w],i)=>grid[l][d][w]===String(i)));
  const delay=el("#rs-delay"), film=el("#rs-film"),info=el("#rs-info");
  let load=4,wind=5,match=-1;
  const button=(area,onClick)=>{
    const b=document.createElement("button");
    b.type="button"; b.addEventListener("click",onClick);area.append(b);return b;
  };
  const signed=v=>(v===0?"":v<0?"−":"+")+Math.abs(v);
  const weights=loads.map((quantity,i)=>{
    const b=button(el("#rs-load"),()=>{load=i;paint()});
    b.textContent=quantity+" t";return b;
  });
  const rows=winds.map((v,i)=>{
    const b=button(el("#rs-runs"),()=>{wind=i;paint()});
    const mark=document.createElement("i"), num=document.createElement("span");
    mark.setAttribute("aria-hidden","true");num.textContent=signed(v);
    b.append(mark,num);
    return [b,mark];
  });
  function paint(){
    const j=delay.valueAsNumber, flags=grid[load][j], lag=delays[j].toFixed(2)+" s";
    const count=flag=>[...flags].filter(x=>x===flag).length;
    weights.forEach((b,i)=>b.setAttribute("aria-pressed",String(load===i)));
    delay.setAttribute("aria-valuetext",lag);
    el("#rs-lag").value=lag;
    const n=count("0");
    el("#rs-count").textContent=n+" / 11";
    el("#rs-stats").textContent=count("1")+" missed · "+count("2")+" reserve";
    rows.forEach(([b,mark],i)=>{
      b.setAttribute("aria-label",signed(winds[i])+" m/s, "+titles[flags[i]]);
      b.setAttribute("aria-pressed",String(i===wind));
      mark.dataset.code=flags[i];mark.textContent=letters[flags[i]];
    });
    info.textContent=titles[flags[wind]]+" · "+loads[load]+" t · "+lag+" delay · "+signed(winds[wind])+" m/s";
    match=presets.findIndex(([l,d,w])=>l===load&&d===j&&w===wind);
    film.hidden=match===-1;
  }
  function sync(){
    const preset=presets[controller.active()];
    load=preset[0];delay.value=String(preset[1]);wind=preset[2];paint();
  }
  delay.addEventListener("input",paint);
  el("#rs-sync").addEventListener("click",sync);
  film.addEventListener("click",()=>{
    if(match>=0){controller.select(match);player.querySelector(".pv-restart").click();}
  });
  new MutationObserver(sync).observe(player,{attributes:true,attributeFilter:["data-selected"]});
  sync();
  status.hidden=true;
  el(".rs-body").hidden=false;
  el(".rs-key").hidden=false;
}
const root=document.querySelector("[data-sweep]");
study(root).catch(()=>root.querySelector("#rs-status").textContent="The return study is unavailable. The film and recorded data can still be opened below.");
await launch;


/* One existing projection.js clock. This component never plays, pauses or rewrites a video. */
const $ = (p,s) => p.querySelector(s);
const number = [0,1,2].map(n => new Intl.NumberFormat("en-US", {
  minimumFractionDigits:n, maximumFractionDigits:n
}));
function fmt(v,n=0) {
  return number[n].format(Math.abs(v)<.5*10**-n ? 0 : v).replace(/^-/,"−");
}
const length = v => fmt(v,Math.abs(v)<10?2:Math.abs(v)<100?1:0)+" m";
const signals = [
  ["height","Height","Catch pin above supports (m)",s => length(s.height)],
  ["speed","Speed","Speed (m/s)",s => fmt(s.speed,s.speed<10?2:1)+" m/s"],
  ["tilt","Tilt","Tilt from vertical (°)",s => fmt(s.tilt,1)+"°"],
  ["fuel","Propellant","Propellant remaining (kg)",s => fmt(s.fuel)+" kg"],
  ["throttle","Engine command","Throttle command per engine (%)",s => s.engines+" · "+fmt(s.throttle)+"%"],
  ["gimbal","Gimbal","Gimbal angle (°)",s => fmt(s.gimbal,1)+"°"],
  ["vz","Vertical speed","Vertical velocity (m/s)",s => fmt(s.vz,Math.abs(s.vz)<10?2:1)+" m/s"],
  ["offset","Offset","Horizontal distance to target (m)",s => length(s.offset)],
  ["flow","Flow","Propellant flow (kg/s)",s => fmt(s.flow)+" kg/s"],
  ["roll","Roll rate","Body rotation about the long axis (°/s)",s => fmt(s.roll,2)+"°/s"],
  ["force","Support","Combined support force (kN)",s => fmt(s.force,1)+" kN"],
  ["travel","Travel","Larger support displacement (mm)",s => fmt(s.travel,1)+" mm"]
];
function show(node,text) {
  if(node.textContent!==text) node.textContent=text;
}
function html(parent,tag,cls,label) {
  const n=document.createElement(tag);
  n.className=cls;
  if(label!=null) n.textContent=label;
  parent.append(n);
  return n;
}
function svg(parent,tag,cls,attrs,text) {
  const n=document.createElementNS("http://www.w3.org/2000/svg",tag);
  n.setAttribute("class",cls);
  for(const [k,v] of Object.entries(attrs)) n.setAttribute(k,v);
  if(text!=null)n.textContent=text;
  parent.append(n);
  return n;
}
function guard(ok) {
  if(!ok)throw Error("Unexpected flight data");
}
const finite=Number.isFinite;
const label=x => typeof x==="string" && x.trim().length>0;
function decode(d,seconds,count) {
  guard(d.version===1 && finite(d.duration) && d.duration>0 && Math.abs(d.duration-seconds)<.001);
  const events = items => {
    guard(Array.isArray(items));
    items.forEach(([v,title],i) => guard(finite(v) && v>=0 && v<=d.duration &&
      label(title) && (!i || v>=items[i-1][0])));
    return items;
  };
  const stages=events(d.stages);
  guard(stages[0]?.[0]===0 && d.runs.length===count && count===3 &&
        new Set(d.fields).size===d.fields.length);
  const fields=["video","time","height","vx","vy","vz","tilt","fuel","engines","throttle","gimbal","offset","support","stroke","massFlow","rollRate"];
  const indices=fields.map(k=>d.fields.indexOf(k));
  guard(indices.every(k=>k>=0));
  const runs=d.runs.map(r => {
    guard(label(r.label) && ["Caught","Missed","Aborted"].includes(r.status) &&
          typeof r.reason==="string" && r.rows.length>=2);
    const outcome=r.outcomeVideo ?? d.duration;
    guard(finite(outcome) && outcome>=0 && outcome<=d.duration);
    let prev=-Infinity,clock=-Infinity;
    const rows=r.rows.map(row=>{
      guard(Array.isArray(row) && row.length===d.fields.length && indices.every(i=>finite(row[i])));
      const [video,time,height,vx,vy,vz,tilt,fuel,engines,throttle,gimbal,offset,support,stroke,flow,roll]=indices.map(i=>row[i]);
      guard(video>=0 && video<=d.duration+.00001 && video>prev && time>=clock &&
            Number.isInteger(engines) && engines>=0 && throttle>=0 && throttle<=1);
      prev=video; clock=time;
      return {video,time,height,speed:Math.hypot(vx,vy,vz),tilt,fuel,engines,
              throttle:100*throttle,gimbal,offset,vz,flow,roll,force:support/1000,travel:stroke*1000};
    });
    guard(rows[0].video===0);
    return {name:r.label,rows,events:events(r.events||[]),outcome,status:r.status,reason:r.reason};
  });
  return {runs,stages,duration:d.duration};
}

// Last complete sample at or before the indicated film time. No interpolation
// across engine changes, terminal transitions or nonuniform time compression.
function at(rows,t,time) {
  let lo=0,hi=rows.length;
  while(lo<hi) {
    const mid=(lo+hi)>>1;
    if(time(rows[mid])<=t+5.1e-7)lo=mid+1;else hi=mid;
  }
  return lo-1;
}
const timestamp=s=>s.video;
const onset=e=>e[0];

function axis(values) {
  let lo=0,hi=0;
  for(const v of values){lo=Math.min(v,lo);hi=Math.max(v,hi);}
  if(lo===hi)hi=1;
  const target=(hi-lo)/3, base=10**Math.floor(Math.log10(target));
  const step=base*[1,2,2.5,5,10].find(n=>n*base>=target);
  const a=Math.floor(lo/step), b=Math.ceil(hi/step);
  const marks=[];
  for(let i=a;i<=b;i++)marks.push(i*step);
  const digits=Math.max(0,Math.min(5,1-Math.floor(Math.log10(step))));
  const text=n=>Number(n.toFixed(digits)).toLocaleString("en-US",{maximumFractionDigits:digits}).replace(/^-/,"−");
  return {marks,lo:a*step,hi:b*step,text};
}

function chart(root,runs,signal,duration) {
  const graph=$(root,".ret-chart"),area=$(root,".ret-plot");
  const w=area.clientWidth,h=area.clientHeight;
  if(w<100 || h<60)return ()=>{};
  const [key,,title]=signal;
  const scale=axis(runs.flatMap(r=>r.rows.map(s=>s[key])));
  const left=10+Math.max(...scale.marks.map(n=>scale.text(n).length))*7.5;
  const right=w-15,top=11,bottom=h-27;
  const x=t=>left+t/duration*(right-left);
  const y=v=>top+(scale.hi-v)/(scale.hi-scale.lo)*(bottom-top);
  show($(root,"#ret-axis"),title);
  area.style.setProperty("--ret-left",(left-7)+"px");
  area.style.setProperty("--ret-right",(w-right-7)+"px");
  graph.setAttribute("viewBox","0 0 "+w+" "+h);
  const g=document.createDocumentFragment();
  function rule(cls,x1,y1,x2,y2) { return svg(g,"line",cls,{x1,y1,x2,y2}); }
  function text(x,y,value,anchor) {svg(g,"text","ret-tick",{x,y,"text-anchor":anchor},value);}
  for(const v of scale.marks) {
    rule(v===0?"ret-zero":"ret-grid",left,y(v),right,y(v));
    text(left-8,y(v)+4,scale.text(v),"end");
  }
  const ticks=axis([duration]);
  const step=w<380 ? ticks.marks[1] : ticks.marks[1]/2;
  for(let i=0;i*step<duration;i++){
    const t=i*step;
    if(i && x(t)>right-48)break;
    rule("ret-cross",x(t),top,x(t),bottom+4);
    text(x(t),bottom+20,ticks.text(t),"middle");
  }
  rule("ret-cross",right,top,right,bottom+4);
  text(right+6,bottom+20,fmt(duration,Number.isInteger(duration)?0:2),"end");
  for(const [i,r] of runs.entries()){
    const pts=r.rows.map(s=>x(s.video).toFixed(2)+","+y(s[key]).toFixed(2));
    const path="M"+pts.join(" L");
    if(!i) {
      const start=x(r.rows[0].video),end=x(r.rows.at(-1).video);
      svg(g,"path","ret-wash",{d:path+" L"+end+","+y(0)+" L"+start+","+y(0)+"Z"});
    }
    if(i)svg(g,"path","ret-halo",{d:path});
    svg(g,"path",i?"ret-path ret-other":"ret-path",{d:path});
  }
  const cursor=rule("ret-cursor",0,top-4,0,bottom+5);
  const dots=runs.map((r,i)=>svg(g,"circle",i?"ret-second":"ret-dot",{r:i?5.6:3.8}));
  graph.replaceChildren(g);
  return (t,samples)=>{
    cursor.setAttribute("transform","translate("+x(t)+" 0)");
    for(const [i,s] of samples.entries()){
      dots[i].setAttribute("cx",x(s.video));
      dots[i].setAttribute("cy",y(s[key]));
    }
  };
}

function connect(root,box,data) {
  const {runs,stages,duration}=data;
  const bar=$(box,".pv-seek"),vs=$(box,".pv-compare"),alt=$(box,".pv-other select");
  const scrub=$(root,".ret-scrub"),phase=$(root,".ret-phase"),clock=$(root,".ret-clock");
  const cards=$(root,".ret-runs"),fields=$(root,".ret-metrics"),jumps=$(root,".ret-jumps");
  const labels=[...box.querySelectorAll(".pv-select button")];
  const videos=[...box.querySelectorAll(".pv-view")];
  const fps=Number(box.dataset.fps);
  guard(fps>0 && bar && vs && alt && labels.length===runs.length && videos.length===runs.length);
  let selected=0, pair=[], painted="", driving=false, sampleMark="", paint=()=>{};
  scrub.max=String(duration);
  scrub.step=String(1/fps);
  const current=()=>{
    const a=labels.findIndex(b=>b.getAttribute("aria-pressed")==="true");
    const other=Number(alt.value);
    return vs.getAttribute("aria-pressed")==="true" ? [a,other]:[a];
  };
  const buttons=signals.map(([key,name],i)=>{
    const n=html(fields,"button","ret-metric");
    n.type="button";
    html(n,"span","ret-name",name);
    const readings=[0,1].map(j=>html(n,"span","ret-value ret-slot"+j));
    n.addEventListener("click",()=>{
      selected=i;
      render(true);
    });
    return {n,readings};
  });
  const tracks=[0,1].map(i=>{
    const n=html(cards,"div","ret-run ret-slot"+i);
    n.setAttribute("role","listitem");
    const name=html(n,"span","ret-nameplate");
    const time=html(n,"span","ret-sim");
    const offset=html(n,"span","ret-offset");
    const status=html(n,"span","ret-status");
    const reason=html(n,"span","ret-reason");
    reason.setAttribute("aria-live","polite");
    return {n,name,time,offset,status,reason};
  });
  function steer(t,commit=false) {
    if(box.dataset.mounted!=="true")return;
    // Use the original scrub interface. It alone controls resume, rate and both players.
    bar.value=String(t);
    driving=true;
    bar.dispatchEvent(new Event("input",{bubbles:true}));
    if(commit)finish();
  }
  function finish() {
    if(!driving)return;
    driving=false;
    bar.dispatchEvent(new Event("change",{bubbles:true}));
    render();
  }
  const jump=t=>steer(Math.min(duration,Math.ceil(t*fps-2e-5)/fps),true);
  const keys=stages.map(([t,title])=>{
    const n=html(jumps,"button","ret-jump");
    n.type="button";
    html(n,"span","ret-cue",title);
    html(n,"span","ret-stamp",fmt(t,2)+" s");
    n.addEventListener("click",()=>jump(t));
    return n;
  });
  const timestampLabel=$(root,".ret-clock b");
  $(root,".ret-result").addEventListener("click",()=>{
    const when=Math.max(...pair.map(r=>r.outcome));
    jump(when);
  });
  function render(rebuild=false) {
    if(box.dataset.mounted!=="true")return;
    if(root.dataset.returnMounted!=="ready"){
      root.setAttribute("aria-busy","false");
      $(root,".ret-notice").hidden=true;
      $(root,".ret-body").hidden=false;
      clock.hidden=false;
      root.dataset.returnMounted="ready";
    }
    const indices=current(), identity=indices.join("/")+"."+selected;
    if(indices.some(i=>!runs[i]) || new Set(indices).size!==indices.length)return;
    const first=videos[indices[0]];
    const live=!driving && !first.paused && !first.seeking && first.readyState>=2;
    const t=Math.max(0,Math.min(duration, live ? first.currentTime : Number(bar.value)));
    const stage=at(stages,t,onset);
    const redraw=rebuild||identity!==painted;
    if(redraw){
      pair=indices.map(i=>runs[i]);
      painted=identity;
      root.classList.toggle("ret-compared",pair.length===2);
      tracks[1].n.hidden=pair.length<2;
      for(const [i,{n,readings}] of buttons.entries()){
        n.setAttribute("aria-pressed",String(i===selected));
        readings[1].hidden=pair.length<2;
      }
      paint=chart(root,pair,signals[selected],duration);
    }
    if(!driving)scrub.value=String(t);
    show(timestampLabel,fmt(t,2)+" s");
    const samples=pair.map(r=>r.rows[at(r.rows,t,timestamp)]);
    paint(t,samples);
    const mark=[stage,...samples.map(s=>s.video),
      ...pair.map(r=>at(r.events,t,onset)),...pair.map(r=>t>=r.outcome-5.1e-7)].join(":");
    if(!redraw && mark===sampleMark)return;
    sampleMark=mark;
    show(phase,"Stage "+(stage+1)+" of "+stages.length);
    keys.forEach((b,i)=>{
      if(i===stage)b.setAttribute("aria-current","step");else b.removeAttribute("aria-current");
    });
    const summary=[];
    for(const [i,r] of pair.entries()){
      const el=tracks[i], s=samples[i], done=t>=r.outcome-5.1e-7;
      const event=r.events[at(r.events,t,onset)]?.[1];
      const eventText=event && !/\b(caught|missed|abort(?:ed)?)\b/i.test(event)
        ? event : stages[stage][1];
      show(el.name,r.name);
      show(el.time,"T+"+fmt(s.time,2)+" s");
      show(el.offset,"Offset "+length(s.offset));
      show(el.status,done?r.status:eventText);
      el.status.classList.toggle("ret-final",done);
      show(el.reason,done?r.reason:"");
      el.reason.hidden=!done||!r.reason;
      summary.push(r.name+", "+signals[selected][3](s)+", "+el.status.textContent);
    }
    for(const [i,{n,readings}] of buttons.entries()){
      const values=samples.map(s=>signals[i][3](s));
      values.forEach((v,j)=>show(readings[j],v));
      const description=signals[i][0]==="throttle"?"Engine count and throttle command per engine":signals[i][1];
      n.setAttribute("aria-label",description+". "+values.map((v,j)=>pair[j].name+", "+v).join(". "));
    }
    scrub.setAttribute("aria-valuetext",fmt(t,2)+" film seconds. "+summary.join(". "));
  }

  scrub.addEventListener("input",()=>steer(scrub.valueAsNumber));
  for(const name of ["change","blur","keyup","pointerup","pointercancel"])scrub.addEventListener(name,finish);
  bar.addEventListener("input",()=>render());
  bar.addEventListener("change",()=>render());
  alt.addEventListener("change",()=>render());
  // projection.js updates aria-valuetext every frame, including seeks, switches and loop resets.
  const watch=new MutationObserver(()=>render());
  watch.observe(bar,{attributes:true,attributeFilter:["aria-valuetext"]});
  watch.observe(box,{attributes:true,attributeFilter:["data-selected","data-mounted"]});
  watch.observe(vs,{attributes:true,attributeFilter:["aria-pressed"]});
  const sizing=()=>render(true);
  if("ResizeObserver" in window)new ResizeObserver(sizing).observe($(root,".ret-plot"));
  else window.addEventListener("resize",sizing);
  window.addEventListener("pageshow",sizing);
  render(true);
}

export async function mountReturn(root) {
  if(root.dataset.returnMounted)return;
  root.dataset.returnMounted="loading";
  try{
    const box=document.querySelector(".pv#try")||document.querySelector(".pv");
    const url=new URL(root.dataset.returnSrc,document.baseURI);
    guard(box && url.origin===location.origin);
    const response=await fetch(url,{mode:"same-origin",credentials:"same-origin"});
    guard(response.ok);
    const data=decode(await response.json(),Number(box.dataset.duration),box.querySelectorAll(".pv-view").length);
    show($(root,".ret-notice"),"Waiting for the film controls…");
    connect(root,box,data);
  }catch{
    root.dataset.returnMounted="error";
    root.setAttribute("aria-busy","false");
    $(root,".ret-body").hidden=true;
    $(root,".ret-clock").hidden=true;
    const note=$(root,".ret-notice");
    show(note,"The flight data could not be matched to this film. The video controls are still available.");
    note.hidden=false;
  }
}
for(const panel of document.querySelectorAll(".ret-instrument[data-return-src]"))mountReturn(panel);
