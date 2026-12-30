// Read sampled controls at the timeline cursor. Never infer them from event text.
const COFFEE='coffee_machine_ec260_bk', FRYER='air_fryer_hd9252_90';
// Positive about +Y is clockwise from the front. Order here is physical, not numeric.
const stops=[
  {code:3,angle:-Math.PI/4,label:'Steam'},
  {code:0,angle:0,label:'Off'},
  {code:1,angle:Math.PI/4,label:'On'},
  {code:2,angle:Math.PI/2,label:'Dispense'}
];
const pads=['power','menu','time_up','time_down','temp_up','temp_down'];
const padLabels=['Power','Menu','Time +','Time −','Temperature +','Temperature −'];
const recipes={
  [COFFEE]:['selector_code valve_open',{},
    'Dial stops illustrate selector codes. A valve bit shows closed or fully open. Lamp colours stay fixed.'],
  [FRYER]:[['drawer_open',...pads].join(' '),{},
    'The drawer switch shows seated or withdrawn. Touch depth is illustrative. The display stays fixed.'],
  kettle_bke820_us:['key_code on_base',{1:['green','175 °F'],6:['keep','Keep Warm'],7:['start','Start']},
    'The base switch places the vessel at either end of the illustrated lift.'],
  microwave_jvm3160:['key_code door_open',{1:['digit_1','1'],14:['start','Start'],15:['cancel','Cancel']},
    'An open switch shows the door at 90°. The controller can accept a pad later than the press.'],
  toaster_hd2581_01:['key_code press stop',{},
    'Press or latch holds the lever down. The dial stays still because the model has no Reheat mark.'],
  rice_cooker_ns_tsc10:['key_code',{1:['start','Start'],3:['cancel','Cancel'],4:['warm','Keep Warm']},''],
  fan_jllds01xy:['key_code',{1:['power','Power'],2:['speed_mode','Speed'],3:['swing','Sweep'],4:['delay','Timer']},
    'The blade and head stay still.'],
  blender_ksb4027:['dial_code start_stop',{},
    'The dial follows the printed program index. The blade stays still.']
};
const requireData=ok=>{if(!ok)throw Error('Inconsistent appliance inputs');};
const seconds=v=>Number(v.toFixed(4))+' s';

// Only the two matched assemblies need a guided manual sequence. Do not infer one
// from the names of parts in other products. Physical records use mm, except the
// slide switch threshold, which is already in metres.
export function positionGuide(s){
  if(s.id!==COFFEE&&s.id!==FRYER)return null;
  const joints=new Map(s.joints.map(j=>[j.part,j]));
  const same=(a,b)=>Array.isArray(a)&&a.length===b.length&&a.every((x,i)=>x===b[i]);
  const check=(part,kind,axis,limits,signal='manual',parent='body',threshold=undefined)=>{
    const j=joints.get(part);
    requireData(j?.kind===kind&&j.signal===signal&&j.parent===parent&&
      same(j.limits,limits)&&(!axis||same(j.axis,axis))&&j.threshold===threshold);
  };
  if(s.id===COFFEE){
    check('selector','hinge',[0,1,0],[-Math.PI/4,Math.PI/2],'selector_code');
    check('steam_knob','hinge',[1,0,0],[0,Math.PI/2],'valve_open','body',0);
    check('tank','slide',[0,0,1],[0,212]);
    check('lid','hinge',[-1,0,0],[0,.54*Math.PI]);
    return {
      stops,
      block(part,q){
        if(part==='tank'&&q.lid<Math.PI/2)return 'Open the lid to at least 90° before lifting the tank.';
        if(part==='lid'&&q.tank>0)return 'Lower the tank before moving the lid.';
      },
      explain(part,q){
        if(part==='selector')return 'Turn clockwise from Steam through Off and On to Dispense.';
        if(part==='steam_knob')return q.steam_knob>0?'Valve open. The angle does not specify flow.':'Valve closed.';
        if(part==='portafilter')return 'Turn the handle left to show the unlock motion. The holder stays attached.';
        if(part==='lid')return 'At 90° the viewer allows the water tank to lift.';
        return '';
      }
    };
  }
  check('drawer','slide',[0,-1,0],[0,270],'drawer_open','body',.003);
  check('basket','slide',[0,0,1],[0,114],'manual','drawer');
  check('release','slide',[0,0,-1],[0,2],'manual','basket');
  for(const pad of pads)check(pad,'slide',null,[0,1],pad);
  return {
    block(part,q){
      if(part==='drawer'&&(q.basket>0||q.release>0))return 'Lower the basket and reset the release before moving the drawer.';
      if(part==='release'&&q.basket>0)return 'Lower the basket before moving the release.';
      if((part==='basket'||part==='release')&&q.drawer<270)return 'Pull the drawer fully out before using the basket release.';
      if(part==='basket'&&q.release<2)return 'Press the release fully before lifting the basket.';
    },
    explain(part,q){
      const status=q.drawer>3?'Drawer unseated · switch open.':
        q.drawer>0?'Drawer displaced · switch closed.':'Drawer seated · switch closed.';
      const info=part==='drawer'?' The switch opens past 3 mm.':
        part==='release'?' Press to 2 mm to lift the basket.':
        pads.includes(part)?' Touch depth is illustrative.':'';
      return status+info;
    }
  };
}

async function sampleHash(t,n){
  const series=t.channels.map(c=>c.values);
  if(t.panel?.key_code)series.push(t.panel.key_code);
  requireData(series.length<=5&&series.every(a=>Array.isArray(a)&&a.length===n));
  const block=new DataView(new ArrayBuffer((3+n*series.length)*8));
  let offset=0;
  function put(f){requireData(Number.isFinite(f));block.setFloat64(offset,f,true);offset+=8;}
  put(t.dt_s);put(n);put(series.length);
  for(const a of series)for(const f of a)put(f);
  const hash=new Uint8Array(await crypto.subtle.digest('SHA-256',block.buffer));
  return Array.from(hash,b=>b.toString(16).padStart(2,'0')).join('');
}

// Pure preparation with no WebGL dependency, also used by the browser checks.
export async function prepareControls(manifest,id,t,s){
  const n=t.channels[0].values.length,a=manifest.items?.[id];
  requireData(Object.hasOwn(recipes,id)&&s.id===id&&manifest.schema==='leansim.appliance-control-inputs/1'
    &&n>1&&n<=10000&&n===a?.samples&&t.dt_s===a.dt_s&&a.sample_sha256===await sampleHash(t,n));
  const [names,keys,note]=recipes[id];
  const guide=positionGuide(s);
  requireData(Array.isArray(a.fields)&&a.fields.length===names.split(' ').length&&
    a.fields.every((v,i)=>v===names.split(' ')[i])&&Array.isArray(a.changes)
    &&a.changes.length>0&&a.changes.length<=n&&a.changes[0][0]===0);
  const joints=new Map(s.joints.map(j=>[j.part,j]));
  const travel=(part,kind='slide')=>{
    const j=joints.get(part);
    requireData(j?.kind===kind&&j.limits[0]===0&&Number.isFinite(j.limits[1])&&j.limits[1]>0);
    return j.limits[1]/(kind==='slide'?1000:1);
  };
  const channel=(label,unit='0/1',max=1)=>{
    const found=t.channels.filter(c=>c.label===label);
    requireData(found.length===1&&found[0].unit===unit&&
      found[0].values.every(x=>Number.isSafeInteger(x)&&x>=0&&x<=max));
    return found[0].values;
  };
  const latch=id==='toaster_hd2581_01'?channel('Latch engaged'):null;
  const door=id==='microwave_jvm3160'?channel('Door open'):null;
  const start=id==='blender_ksb4027'?channel('Start button'):null;
  const selector=id===COFFEE?channel('Selector','code',3):null;
  const valve=selector&&t.channels.some(c=>c.label==='Valve open')?channel('Valve open','bit'):null;
  const drawer=id===FRYER?channel('Drawer open','bit'):null;
  const entries=[];
  for(let j=0;j<a.changes.length;j++){
    const row=a.changes[j],i=row[0],end=a.changes[j+1]?.[0]??n;
    requireData(Array.isArray(row)&&row.length===a.fields.length+1&&row.every(Number.isSafeInteger)
      &&i>=0&&end>i&&end<=n&&row.slice(2).every(x=>x===0||x===1));
    const [,code,x,stop]=row;
    let q={},title=[];
    if(selector){
      const detent=guide.stops.find(d=>d.code===code);
      requireData(detent);
      q.selector=detent.angle;
      q.steam_knob=x*travel('steam_knob','hinge');
      title.push(detent.label+' (code '+code+')',x?'Valve open':'Valve closed');
    }else if(drawer){
      requireData(code===0||code===1);
      q.drawer=code*travel('drawer');
      title.push(code?'Drawer unseated':'Drawer seated');
      pads.forEach((pad,index)=>{
        const bit=row[index+2];
        q[pad]=bit*travel(pad);
        if(bit)title.push(padLabels[index]);
      });
    }else if(start){
      requireData(code===0||code===9);
      q.dial=travel('dial','hinge')*(code/10);
      q.start=x*travel('start');
      title.push(code?'Clean':'Dial at 0');
      if(x)title.push('Start');
    }else if(latch){
      requireData(code===4||code===9);
      q.cancel=stop*travel('cancel');
      title.push(code===4?'Setting 4':'Reheat');
      if(x)title.push('Lever pressed');
      if(stop)title.push('Stop');
    }else {
      if(code){
        requireData(Object.hasOwn(keys,code));
        const [part,label]=keys[code];
        q[part]=travel(part);
        title.push(label+' pressed');
      }
      if(door){
        q.door=x*travel('door','hinge');
        title.push(x?'Door open':'Door closed');
      }else if(id==='kettle_bke820_us'){
        q.vessel=(1-x)*travel('vessel');
        title.push(x?'On base':'Off base');
      }
    }
    for(let k=i;k<end;k++){
      if(door)requireData(door[k]===x);
      if(start)requireData(start[k]===x);
      if(selector)requireData(selector[k]===code);
      if(valve)requireData(valve[k]===x);
      if(drawer)requireData(drawer[k]===code);
      if(t.panel?.key_code)requireData(t.panel.key_code[k]===code);
      if(k!==i&&(!latch||latch[k]===latch[k-1]))continue;
      const pose={...q},words=title.slice();
      if(latch){
        pose.carriage=(x||latch[k])?travel('carriage'):0;
        words.push(latch[k]?'Latched':'Released');
      }
      entries.push({i:k,pose,text:words.join(' · ')||'Keys released'});
    }
  }
  return {entries,note};
}

let pending;
async function inputs(){
  if(!pending)pending=fetch(new URL('./appliance-controls.json?v=controls2',import.meta.url))
    .then(r=>{requireData(r.ok);return r.json();}).catch(e=>{pending=null;throw e;});
  return pending;
}

// Both the cycle and the model may finish loading first. Each detail view owns
// its own clock and manual pose. Switching products destroys this binding.
export function controlReplay(id){
  let clock=null,host=null,index=0,active=false,last=-1;
  function sync(i){
    index=i;
    if(!host?.data||!active)return;
    const {entries}=host.data;
    const at=entries.findLastIndex(e=>e.i<=i),entry=entries[at];
    host.readout.textContent=seconds(i*clock.t.dt_s)+' · '+entry.text;
    host.prev.disabled=i===0;
    host.next.disabled=at===entries.length-1;
    if(at===last)return;
    last=at;
    try{host.viewer.pose(entry.pose);}catch{host.fail();}
  }
  function manual(){
    if(!active||!host)return;
    active=false;
    host.panel.hidden=true;
    host.manual.hidden=false;
    host.toggle.textContent='Replay controls';
    host.toggle.setAttribute('aria-pressed','false');
    try{host.restore();}catch{host.fail();}
  }
  async function connect(){
    const h=host;
    if(!clock||!h||h.requested)return;
    h.requested=true;
    try{
      const data=await prepareControls(await inputs(),id,clock.t,h.spec);
      if(h!==host)return;
      h.data=data;
      h.hint.textContent='Recorded inputs set illustrative poses. Previous and Next step through changes. '+data.note;
      h.toggle.hidden=false;
    }catch{
      if(h===host)h.error.textContent='Control replay unavailable. You can still move parts manually.';
    }
  }
  function mount({root,spec,viewer,signal,restore,fail}){
    const element=(tag,cls,text)=>{
      const e=document.createElement(tag);e.className=cls;e.textContent=text;
      if(tag==='button')e.type='button';
      return e;
    };
    const manualBox=element('div','ap-manual','');
    manualBox.append(...root.querySelectorAll('.ap-motion-row,#ap-pose,.ap-guidance'));
    const bar=element('div','ap-events',''),panel=element('div','ap-replay-panel','');
    const toggle=element('button','ap-replay','Replay controls');
    toggle.setAttribute('aria-pressed','false');
    const readout=element('p','ap-input-position',''),hint=element('p','ap-small','');
    const prev=element('button','ap-previous-input','← Previous');
    const next=element('button','ap-next-input','Next →');
    const play=element('button','ap-replay-play',clock?.play.textContent||'Play cycle');
    const nav=element('div','ap-events','');
    const error=element('span','ap-small','');
    bar.append(toggle,error);nav.append(prev,play,next);panel.append(readout,nav,hint);
    toggle.hidden=panel.hidden=true;
    root.append(bar,manualBox,panel);
    const h=host={viewer,spec,restore,fail,readout,hint,toggle,prev,next,play,
                  panel,error,manual:manualBox};
    toggle.onclick=()=>{
      if(active){manual();return;}
      if(host!==h||!h.data)return;
      active=true;last=-1;manualBox.hidden=true;panel.hidden=false;
      toggle.textContent='Manual controls';
      toggle.setAttribute('aria-pressed','true');
      sync(index);
    };
    prev.onclick=()=>clock.seek(h.data.entries.findLast(e=>e.i<index).i);
    next.onclick=()=>clock.seek(h.data.entries.find(e=>e.i>index).i);
    play.onclick=()=>clock.play.click();
    signal.addEventListener('abort',()=>{
      if(host===h){host=null;active=false;last=-1;}
    },{once:true});
    connect();
  }
  function bind(t,seek,play){
    clock={t,seek,play};
    connect();
  }
  function transport(){
    if(host&&clock)host.play.textContent=clock.play.textContent;
  }
  // A 52-minute controller run plays in seconds. On automatic playback visit
  // every input boundary even if several samples elapsed during one paint.
  // Direct scrubbing and the jump buttons always use the exact requested row.
  function advance(desired){
    if(!active||desired<=index)return desired;
    const edge=host.data.entries.find(e=>e.i>index);
    return edge?Math.min(desired,edge.i):desired;
  }
  return {mount,bind,sync,transport,manual,advance};
}
