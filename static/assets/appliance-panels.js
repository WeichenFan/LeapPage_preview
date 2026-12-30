// A read-only view of recorded controller columns. No pose or sensor interpolation.
const rice='rice_cooker_ns_tsc10', fan='fan_jllds01xy';
const limits={
  [rice]:{key_code:8,menu:7,mode:6,display_clock:1,time_min:1439,display_countdown:1,
    shown_minutes:110,display_target:1,target:1439,display_warm:1,shown_hours:12,held:1},
  [fan]:{key_code:5,speed:3,sleep_light:1,oscillate:1,timer_display:1,
    led_1:1,led_2:1,led_3:1,ticks_left:108000}
};
const keys={
  [rice]:['Released','Start / Reheat','Menu','Cancel','Keep Warm','Timer','Advance','Reverse','Multiple'],
  [fan]:['Released','Power','Speed / Mode','Oscillation','Timer','Multiple']
};
const modes=['Idle','Reserved','Cooking','Regular warm','Extended warm','Reheating','Held'];
const menus=['White / Sushi','Quick','Mixed','Porridge','Sweet','Brown','Cake','Steam'];
const two=x=>String(x).padStart(2,'0');
const clock=min=>two(Math.floor(min/60))+':'+two(min%60);
const active=(el,value)=>el.classList.toggle('is-on',Boolean(value));

// Failure leaves the key map static and does not remove an otherwise usable trace.
function columns(id,t) {
  const p=t.panel,n=t.channels[0].values.length;
  if(!p||!Object.entries(limits[id]).every(([k,max])=>Array.isArray(p[k])&&
    p[k].length===n&&p[k].every(v=>Number.isInteger(v)&&v>=0&&v<=max))) return null;
  for(let i=0;i<n;i++) {
    if(id===rice) {
      const views=p.display_clock[i]+p.display_countdown[i]+p.display_target[i]+p.display_warm[i];
      if(views>1||Boolean(p.held[i])!==(p.mode[i]===6)) return null;
    } else if(p.led_1[i]<p.led_2[i]||p.led_2[i]<p.led_3[i]||
      (!p.timer_display[i]&&p.led_1[i]+p.led_2[i]+p.led_3[i]!==p.speed[i])) return null;
  }
  return Object.keys(limits[id]).map(k=>({name:k,values:p[k]}));
}

function draw(parent,tag,attrs={},value) {
  const el=document.createElementNS('http://www.w3.org/2000/svg',tag);
  for(const [k,v] of Object.entries(attrs)) el.setAttribute(k,v);
  if(value!=null) el.textContent=value;
  parent.append(el);
  return el;
}
const path=(p,d,cls='')=>draw(p,'path',{d,class:cls});
const rect=(p,x,y,width,height,rx,cls='')=>draw(p,'rect',{x,y,width,height,rx,class:cls});
const circle=(p,cx,cy,r,cls='')=>draw(p,'circle',{cx,cy,r,class:cls});
const label=(p,x,y,s,cls='')=>draw(p,'text',{x,y,class:cls},s);
const group=(p,transform,cls='')=>draw(p,'g',{transform,class:cls});

function cooker(view) {
  rect(view,5,6,380,164,39,'ap-shell');
  rect(view,11,12,368,152,34,'ap-seam');
  const pad=(n,x,y,w,h,words)=>{
    const g=group(view,'translate('+x+' '+y+')','ap-key');
    g.dataset.key=n;
    rect(g,-w/2,-h/2,w,h,Math.min(18,h/2),'ap-key-face');
    words.forEach((word,j)=>label(g,0,5+15*(j-(words.length-1)/2),word));
    return g;
  };
  pad(3,65,54,83,40,['Cancel']);
  pad(4,65,107,83,49,['Keep','warm']);
  pad(1,325,54,83,49,['Start','Reheat']);
  pad(5,325,107,83,40,['Timer']);
  pad(7,133,137,36,34,['−']);
  pad(2,195,137,75,34,['Menu']);
  pad(6,257,137,36,34,['+']);
  rect(view,115,23,160,88,12,'ap-lcd');
  const menu=label(view,195,42,'Program','ap-legend');
  const value=label(view,195,77,'– –','ap-digits');
  const which=label(view,195,100,'Display','ap-legend');
  return (p,i)=>{
    const program=menus[p.menu[i]], mode=modes[p.mode[i]];
    let shown='– –', legend=mode;
    if(p.display_clock[i]) {shown=clock(p.time_min[i]);legend='Clock';}
    if(p.display_target[i]) {shown=clock(p.target[i]);legend='Finish time';}
    if(p.display_countdown[i]) {shown=String(p.shown_minutes[i]);legend='Minutes left';}
    if(p.display_warm[i]) {shown=String(p.shown_hours[i]);legend='Hours warm';}
    menu.textContent=program; value.textContent=shown; which.textContent=legend;
    return [mode,program,shown==='– –'?'':legend+' '+shown].filter(Boolean).join(' · ');
  };
}

function standingFan(view) {
  // The grille is a static illustration. Its seven blades do not encode a measured RPM.
  const head=group(view,'translate(74 67)');
  path(head,'M-5 52 V83 M5 52 V83 M-32 86 Q0 78 32 86 L36 91 H-36 Z','ap-shell');
  circle(head,0,0,54,'ap-shell');
  circle(head,0,0,50,'ap-seam');
  for(let i=0;i<7;i++) {
    const blade=group(head,'rotate('+(360*i/7)+')');
    path(blade,'M-4 -6 Q-17 -21 -9 -42 Q-2 -49 16 -40 Q24 -32 5 -8 Z','ap-blade');
  }
  for(let i=0;i<18;i++) {
    const rib=group(head,'rotate('+(i*20)+')');
    path(rib,'M0 -11 L0 -50','ap-seam');
  }
  circle(head,0,0,34,'ap-seam');
  circle(head,0,0,11,'ap-shell');
  rect(view,141,15,243,145,26,'ap-shell');
  const lights=group(view,'translate(0 0)');
  const legend=label(lights,190,39,'Level','ap-legend');
  const leds=[172,190,208].map(x=>circle(lights,x,54,4,'ap-lamp'));
  const sleep=group(view,'translate(256 37)','ap-signal');
  path(sleep,'M3 -8 A8 8 0 1 0 8 3 A8 8 0 0 1 3 -8 Z');
  label(sleep,0,24,'Sleep','ap-legend');
  const swing=group(view,'translate(335 37)','ap-signal');
  path(swing,'M-16 1 Q0 -12 16 1 M-16 -5 V1 L-10 2 M16 -5 V1 L10 2');
  label(swing,0,24,'90° sweep','ap-legend');
  path(view,'M153 70 H372','ap-seam');
  const labels=['Power','Speed','Sweep','Timer'];
  const icons=[
    'M0 -11 V0 M-6 -7 A10 10 0 1 0 6 -7',
    'M-9 6 V1 M-2 6 V-4 M5 6 V-9',
    'M-12 -2 Q0 -12 12 -2 M-12 -7 V-2 H-7 M12 -7 V-2 H7 M0 1 V10 M-6 10 H6',
    'M-3 -12 H3 M0 -12 V-9 M0 -4 V1 L4 4 M0 -9 A10 10 0 1 0 .001 -9'
  ];
  for(let j=0;j<4;j++) {
    const button=group(view,'translate('+(175+58*j)+' 102)','ap-key');
    button.dataset.key=j+1;
    circle(button,0,0,21,'ap-key-face');
    path(button,icons[j],'ap-key-icon');
    label(button,0,41,labels[j],'ap-legend');
  }
  return (p,i)=>{
    legend.textContent=p.timer_display[i]?'Timer':'Speed';
    leds.forEach((lamp,j)=>active(lamp,p['led_'+(j+1)][i]));
    active(sleep,p.sleep_light[i]); active(swing,p.oscillate[i]);
    const level=p.speed[i]?'Speed '+p.speed[i]:'Off';
    const ticks=p.ticks_left[i], seconds=Math.ceil(ticks/10);
    const left=two(Math.floor(seconds/3600))+':'+two(Math.floor(seconds/60)%60)+':'+two(seconds%60);
    const bits=[level];
    if(p.speed[i]) bits.push(p.sleep_light[i]?'Sleep':'Direct',p.oscillate[i]?'Sweep on':'Sweep off');
    if(ticks) bits.push(left+' left');
    else if(p.timer_display[i]) bits.push('Timer off');
    return bits.join(' · ');
  };
}

export function frontPanel(box,id) {
  if(!Object.hasOwn(limits,id)) return null;
  const figure=document.createElement('figure');
  figure.className='ap-panel';
  const view=draw(figure,'svg',{viewBox:'0 0 390 176',role:'img',
    'aria-label':id===rice?'Rice cooker controls, schematic layout':'Fan controls and stationary grille, schematic layout'});
  const render=id===rice?cooker(view):standingFan(view);
  const pads=view.querySelectorAll('[data-key]');
  const caption=document.createElement('figcaption');
  const note=document.createElement('span'), input=document.createElement('span');
  const state=document.createElement('strong');
  note.textContent='Control layout · schematic';
  caption.append(note,input,state); figure.append(caption); box.append(figure);
  return t=>{
    const fields=columns(id,t);
    if(!fields||t.dt_s!==(id===fan ? 0.1 : 1)) return null;
    figure.classList.add('ap-sampled');
    note.textContent='Panel schematic';
    return {fields, sync(i){
      const key=t.panel.key_code[i];
      for(const pad of pads) active(pad,Number(pad.dataset.key)===key);
      input.textContent=key?'Input · '+keys[id][key]:'Keys released';
      state.textContent=render(t.panel,i);
      return input.textContent+', '+state.textContent;
    }};
  };
}
