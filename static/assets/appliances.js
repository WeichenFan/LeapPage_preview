import {controlReplay} from './control-replay.js?v=controls2';
// A controller preview never confers product qualification or a physical rating.
import {frontPanel} from './appliance-panels.js?v=body1';
import {hasSpecimen, specimen} from './appliance-room.js?v=controls2';

const scopes={manual:'Product manual',family:'Family example',example:'Example'};
const publicHosts=new Set(['products.geappliances.com','www.geappliances.com','www.breville.com',
  'www.documents.philips.com','www.philips.com','www.philips.ng',
  'www.zojirushi.com','ams-go.buy.mi.com','www.mi.com','www.kitchenaid.com','www.delonghi.com','dls.delonghigroup.com','ot-dam.versuni.com','dam.versuni.com']);
const panels={
  kettle_bke820_us:{
    keys:'Choose 175, 185, 195, 200 or 212 °F. Keep Warm can be armed before or during heating, or within a minute of completion.',
    signals:'Heater command, target temperature, remaining hold time and indicators. After boiling, the hold target drops to about 200 °F.'
  },
  microwave_jvm3160:{
    keys:'Enter a time and power level, add 30 seconds, pause or cancel. Pads with code 18 report an unsupported program, including the Potato preset.',
    signals:'Microwave energy budget, lamp, blower, turntable and buzzer commands. The heating budget depends on the duty cycle.'
  },
  toaster_hd2581_01:{
    keys:'Select one of eight settings or choose reheat, defrost or bun warming. The lever starts the cycle and STOP cancels it.',
    signals:'Heater demand, carriage latch and spring-return request. These commands do not measure carriage motion.'
  },
  rice_cooker_ns_tsc10:{
    keys:'Menu selects White/Sushi, Quick or Brown. Start confirms a cook or a finish time. Keep Warm switches between Regular and Extended. Unsupported program starts enter an unheated hold.',
    signals:'The display follows a model clock and preset durations. Electrical input is a simulated power budget. Neither food temperature nor doneness is measured.'
  },
  fan_jllds01xy:{
    keys:'Press Power to start, then hold it on a separate press to stop. Tap Speed to change levels or hold it for Sleep. Sweep requests oscillation. Timer selects one, two or three hours, then clears.',
    signals:'The lights show the timer setting for five seconds, then speed. The 90° sweep is a command. The drawing does not measure blade speed, head position or airflow.'
  },

  coffee_machine_ec260_bk:{
    keys:'Turn the dial to On and wait for the ready lamp. Dispense with the valve closed to brew. Turn back to On to stop the pump.',
    signals:'The selector and steam valve drive pump and heater requests. Readiness and water availability are external inputs. The model leaves flow rate, pressure and temperature open.'
  },
  air_fryer_hd9252_90:{
    keys:'Press Power, choose a preset with Menu and tap Power to start. Pull out the pan to pause. A manual pause stays in effect after you put it back.',
    signals:'The clock advances while the program runs. Heat demand is supplied separately. The power trace uses the whole-appliance rating during heat requests.'
  },
  blender_ksb4027:{
    keys:'Choose speed 1–5 or select a program and press Start/Stop. For Pulse, press at O, hold the dial at P and release it to stop.',
    signals:'The active interval includes the final sample of a program. The timer reports how many intervals remain after that step. Blade speed and energy use are unknown.'
  }
};
const text=v=>typeof v==='string'&&v.trim();
const node=(tag,copy,cls)=>{
  const e=document.createElement(tag);
  if(copy!=null) e.textContent=copy;
  if(cls) e.className=cls;
  return e;
};
function official(item) {
  if(!text(item?.label)||!text(item.href)) return false;
  try {
    const url=new URL(item.href);
    return url.protocol==='https:'&&publicHosts.has(url.hostname)&&!url.username&&!url.password;
  } catch { return false; }
}
export function entries(data) {
  if(data?.schema!=='leansim.appliances/1'||!Array.isArray(data.items)||!data.items.length)
    throw Error('Missing appliance inventory');
  const seen=new Set();
  return data.items.map(d=>{
    if(!text(d?.id)||!/^[a-z0-9_]+$/.test(d.id)||seen.has(d.id)||!Object.hasOwn(scopes,d.scope)
      ||![d.name,d.family,d.summary,d.limits].every(text)
      ||![d.controls,d.inputs,d.outputs,d.electrical,d.rated_outputs,d.materials].every(a=>Array.isArray(a)&&a.every(text)))
      throw Error('Incomplete appliance record');
    seen.add(d.id);
    const key='appliance/'+d.id, tag=scopes[d.scope];
    const sources=Array.isArray(d.sources)?d.sources.filter(official):[];
    const subgroup=d.family.replaceAll('_',' ').replace(/^./,c=>c.toUpperCase());
    return {key,path:key,id:d.id,kind:'appliance',origin:'appliance',name:d.name,summary:d.summary,
      ...(hasSpecimen(d)?{media:'static/assets/appliances/'+d.id+'/studio.webp'}:{}),
      family:d.family,subgroup,tag,availability:tag,working:false,sourceType:'study',
      materials:d.materials,roles:d.controls,capabilities:[...d.inputs,...d.outputs,...d.electrical],
      aliases:[d.id.replaceAll('_',' '),'household appliances'],device:{...d,sources}};
  }).sort((a,b)=>Number(b.device.scope==='manual')-Number(a.device.scope==='manual') ||
    a.name.localeCompare(b.name,'en'));
}

function section(parent,title) {
  const s=node('section',null,'ap-section');
  s.append(node('h3',title));
  parent.append(s);
  return s;
}
function lines(parent,title,items,empty) {
  const box=section(parent,title);
  if(!items.length) { box.append(node('p',empty)); return; }
  const ul=node('ul');
  for(const item of items) ul.append(node('li',item));
  box.append(ul);
}
function interfaceList(parent,title,items,summary) {
  const box=section(parent,title);
  if(summary) box.append(node('p',summary));
  const tags=node('div',null,'ap-fields');
  for(const item of items) tags.append(node('code',item));
  if(summary||items.length>10) {
    const more=node('details');
    more.append(node('summary','Model fields · '+items.length),tags);
    box.append(more);
  } else box.append(tags);
}
function download(container,name,label,body,type,urls) {
  const a=node('a',label,'ap-download');
  a.href=URL.createObjectURL(new Blob([body],{type}));
  a.download=name;
  urls.push(a.href);
  container.append(a);
}
export function documentation({device:d}) {
  const box=node('section',null,'ap-section ap-docs');
  box.append(node('h3','Documentation'));
  if(d.evidence) box.append(node('p',d.evidence));
  for(const {label,href} of d.sources) {
    const a=node('a',label+' ↗');
    a.href=href;
    a.target='_blank'; a.rel='noopener noreferrer';
    box.append(a);
  }
  if(!d.sources.length) box.append(node('p','No manufacturer document is linked for this preview.','ap-small'));
  return box;
}

let traces;
async function readTrace(id) {
  if(!traces) traces=fetch(new URL('./appliance-traces.json?v=controls2',import.meta.url))
    .then(r=>r.ok?r.json():null);
  const all=await traces;
  const t=all?.schema==='leansim.appliance-traces/1'&&all.items?.[id];
  const n=t?.channels?.[0]?.values?.length;
  if(!text(t?.caption)||!Number.isFinite(t.dt_s)||t.dt_s<=0||!Number.isFinite(n*t.dt_s)||n<2||
      !Array.isArray(t.channels)||t.channels.length<2||t.channels.length>4||
      !t.channels.every(c=>text(c.label)&&text(c.unit)&&Array.isArray(c.values)&&
        c.values.length===n&&c.values.every(Number.isFinite))||
      !Array.isArray(t.events??[])||!(t.events??[]).every(e=>Number.isInteger(e.i)&&e.i>=0&&e.i<n&&text(e.label)))
    throw Error('Inconsistent appliance samples');
  return t;
}
const fmt=new Intl.NumberFormat('en',{maximumSignificantDigits:6});
function svg(tag,attrs) {
  const el=document.createElementNS('http://www.w3.org/2000/svg',tag);
  for(const [k,v] of Object.entries(attrs)) el.setAttribute(k,v);
  return el;
}
function channel(box,{label,unit,values}) {
  const row=node('div',null,'ap-channel');
  const head=node('div',null,'ap-line'), value=node('strong');
  head.append(node('span',label),value);
  const low=values.reduce((a,b)=>Math.min(a,b)), high=values.reduce((a,b)=>Math.max(a,b));
  const x=i=>1000*i/(values.length-1), y=v=>low===high?26:47-42*(v-low)/(high-low);
  const plot=svg('svg',{viewBox:'0 0 1000 52',preserveAspectRatio:'none','aria-hidden':'true'});
  // Zero-order hold to the next observation. Keep every switching instant.
  let path='M0 '+y(values[0]);
  values.forEach((v,i)=>{if(i&&v!==values[i-1]) path+='H'+x(i)+'V'+y(v);});
  const cursor=svg('line',{y1:0,y2:52});
  plot.append(svg('path',{d:path+'H1000'}),cursor);
  const binary=unit==='0/1'||unit==='bit', fmtVal=v=>unit==='°C'?v.toFixed(1):fmt.format(v);
  const range=low===high?'Constant at '+fmtVal(low):fmtVal(low)+' to '+fmtVal(high);
  const words=label==='Door open'?['Closed','Open']:label==='Latch engaged'?['Released','Engaged']:['Off','On'];
  row.append(head,plot,node('small',binary?words.join(' / '):'Scale · '+range+' '+unit,'ap-small'));
  box.append(row);
  return i=>{
    value.textContent=binary?words[values[i]]:fmtVal(values[i])+' '+unit;
    cursor.setAttribute('x1',x(i)); cursor.setAttribute('x2',x(i));
    return label+' '+value.textContent;
  };
}
function csv(t,fields=[]) {
  const quote=s=>'"'+s.replaceAll('"','""')+'"';
  const labels=t.channels.map(c=>quote('Channel · '+c.label+' ('+c.unit+')'));
  for(const f of fields) labels.push(quote((f.name==='key_code'?'Input':'Panel')+' · '+f.name));
  const lines=[['sample','time_s',...labels].join(',')];
  const series=[...t.channels,...fields];
  t.channels[0].values.forEach((_,i)=>lines.push([i,Number((i*t.dt_s).toFixed(8)),...series.map(c=>c.values[i])].join(',')));
  return lines.join('\r\n')+'\r\n';
}
function timeline(box,t,id,urls,panel,replay) {
  const n=t.channels[0].values.length, output=node('output');
  const label=node('label',null,'ap-line');
  const slider=node('input');
  slider.id='ap-time'; slider.type='range'; slider.min=0; slider.max=n-1; slider.value=0;
  label.htmlFor=slider.id;
  label.append(node('span',panel?'Sample start':'Sample time'),output);
  const time=i=>fmt.format(i*t.dt_s)+' s';
  box.append(node('p',t.caption),label,slider);
  const update=t.channels.map(c=>channel(box,c));
  const sync=()=>{
    const i=Number(slider.value);
    replay.sync(i);
    const mark=(t.events??[]).filter(e=>e.i<=i).at(-1);
    current.textContent=mark?mark.label:'Ready';
    output.textContent=time(i)+' / '+time(n-1);
    const values=update.map(fn=>fn(i));
    if(panel) values.unshift(panel.sync(i));
    slider.setAttribute('aria-valuetext',[time(i),...values].join(', '));
  };
  const play=node('button','Play cycle','ap-play');
  play.type='button';
  const bar=node('div',null,'ap-line ap-transport'), current=node('span','', 'ap-small');
  bar.append(play,current);
  box.insertBefore(bar,label);
  let frame=null;
  const pause=()=>{
    if(frame!==null)cancelAnimationFrame(frame);
    frame=null;
    play.textContent=Number(slider.value)===n-1?'Replay':'Play cycle';
    replay.transport();
  };
  play.onclick=()=>{
    if(frame!==null){pause();return;}
    const offset=Number(slider.value)===n-1?0:Number(slider.value);
    const start=performance.now();
    const advance=now=>{
      if(!box.isConnected||!box.closest('dialog[open]')){pause();return;}
      const desired=Math.min(n-1,offset+Math.floor((n-1)*Math.max(0,now-start)/12000));
      slider.value=replay.advance(desired);
      sync();
      if(Number(slider.value)>=n-1){pause();return;}
      frame=requestAnimationFrame(advance);
    };
    play.textContent='Pause';
    replay.transport();
    advance(start);
  };
  slider.oninput=()=>{pause();sync();};
  replay.bind(t,i=>{slider.value=i;pause();sync();},play);
  sync();
  if(t.events?.length) {
    const events=node('div',null,'ap-events');
    for(const e of t.events) {
      const b=node('button',e.label+' · '+time(e.i));
      b.type='button';
      b.onclick=()=>{slider.value=e.i;pause();sync();slider.focus({preventScroll:true});};
      events.append(b);
    }
    if(t.events.length>5) {
      const expander=node('details');
      expander.append(node('summary','Jump to an event'),events);
      box.append(expander);
    } else box.append(events);
  }
  const timing=panel?' Each sample pairs the key input with the panel state returned by that step.':'';
  box.append(node('p','Playback takes about 12 seconds. The clock shows simulated time.'+timing,'ap-small'));
  download(box,id+'.csv','Download samples · CSV',csv(t,panel?.fields),'text/csv;charset=utf-8',urls);
  return pause;
}
export function detail({device:d},left,body) {
  let active=true, stop=null, retire=null;
  const urls=[];
  if(hasSpecimen(d)) {
    const replay=controlReplay(d.id);
    retire=specimen(left,d,publicHosts,replay);
    const box=section(left,'Simulated cycle'), status=node('p','Loading samples…','ap-small');
    const bind=frontPanel(box,d.id);
    box.append(status);
    readTrace(d.id).then(t=>{
      if(!active) return;
      stop=timeline(box,t,d.id,urls,bind?.(t),replay);
      status.remove();
    }).catch(()=>{if(active) status.textContent='The sample trace is unavailable.';});
  }
  interfaceList(left,'Controls',d.controls,panels[d.id]?.keys);
  interfaceList(left,'Input signals',d.inputs);
  lines(body,'Electrical input',d.electrical,'No input rating specified.');
  if(d.rated_outputs.length&&d.id!=='blender_ksb4027') lines(body,'Rated output',d.rated_outputs);
  interfaceList(body,'Model outputs',d.outputs,panels[d.id]?.signals);
  section(body,'Model limits').append(node('p',d.limits));
  if(d.materials.length) lines(body,'Construction notes',d.materials);
  const record={status:'preview'};
  for(const key of ['id','name','family','scope','summary','controls','inputs','electrical',
    'rated_outputs','outputs','materials','limits','evidence','sources']) record[key]=d[key];
  download(left,d.id+'.json','Download model summary · JSON',
    JSON.stringify(record,null,2)+'\n','application/json;charset=utf-8',urls);
  return ()=>{active=false;stop?.();retire?.();urls.forEach(url=>URL.revokeObjectURL(url));};
}
