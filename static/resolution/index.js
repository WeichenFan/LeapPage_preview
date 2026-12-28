// Replay recorded observations at integer indices. The browser never steps a solver.
const $ = id => document.getElementById(id);
const put = (id, value) => { $(id).textContent = value; };
const names = {camera:'Camera', task:'Task', mixed:'Mixed', coarse:'Coarse', full:'Full',
  adaptive:'Adaptive', narrow:'Narrow', jump:'Jump'};
const integer = n => n.toLocaleString('en-US');
const total = a => a.reduce((x, y) => x + y, 0);
const fmt = (n, figures = 4) => n === 0 ? '0' : String(+n.toPrecision(figures)).replace('-', '−');
const signed = n => (n > 0 ? '+' : '') + fmt(n);
const two = n => String(n).padStart(2, '0');

function group(id, refresh) {
  const el = $(id);
  el.addEventListener('click', e => {
    const choice = e.target.closest('button');
    if (!choice || choice.getAttribute('aria-pressed') === 'true') return;
    for (const b of el.children) b.setAttribute('aria-pressed', String(choice === b));
    refresh();
  });
  return () => el.querySelector('[aria-pressed="true"]').dataset.mode;
}

function linkSlider(id, redraw) {
  const el = $(id);
  el.addEventListener('input', redraw);
  const observer = new ResizeObserver(redraw);
  observer.observe(el);
  return () => Number(el.value) - 1;
}

function table(id, data, modes, row) {
  for (const mode of modes) {
    const tr = $(id).insertRow();
    tr.dataset.mode = mode;
    const title = document.createElement('th');
    title.scope = 'row';
    title.textContent = names[mode];
    tr.append(title);
    for (const value of row(data.summary[mode])) tr.insertCell().textContent = value;
  }
}
function mark(id, mode) {
  for (const tr of $(id).rows) tr.toggleAttribute('data-active', tr.dataset.mode === mode);
}
function reading(node, label, value) {
  const key = document.createElement('small');
  const strong = document.createElement('strong');
  key.textContent = label;
  strong.textContent = value;
  node.replaceChildren(key, strong);
}

function svg(parent, tag, attrs, text) {
  const el = document.createElementNS('http://www.w3.org/2000/svg', tag);
  for (const [k, value] of Object.entries(attrs)) el.setAttribute(k, value);
  if (text !== undefined) el.textContent = text;
  parent.append(el);
  return el;
}

function columnMap(d, view, show) {
  const scene = $('column-map');
  scene.replaceChildren();
  const spacing = 53;
  const levels = view.levels;
  const left = 54;
  const xpos = j => left + j*spacing;
  $('columns').setAttribute('aria-label', 'Active atoms in columns 0 to 7, respectively, ' +
    levels.map(l => 1+2**l).join(', ') + '. Column 0 supplies the force. ' +
    (show ? 'The view is on column '+view.column+'.' : 'No refinement requested for this view.'));
  if (show) {
    const x = xpos(view.column);
    svg(scene, 'rect', {x:x-21, y:8, width:42, height:180, fill:'#f5f2ea', opacity:.075});
    for (const [y, s] of [[9,1],[187,-1]]) {
      for (const k of [-1,1])
        svg(scene, 'path', {d:'M'+(x+k*21)+' '+(y+11*s)+'v'+(-11*s)+'h'+(-10*k),
          stroke:'#fcfaf1', 'stroke-width':1.7, fill:'none'});
    }
  }
  levels.forEach((level, col) => {
    const x = xpos(col);
    const stride = (d.atoms_per_column-1)/2**level;
    const signal = col === 0;
    const color = signal ? '#ff9a8f' : '#eff0ec';
    svg(scene, 'line', {x1:x,x2:x,y1:22,y2:174,stroke:color,opacity:level === 3 ? .84 : .35});
    for (let k=0; k<d.atoms_per_column; k++) {
      const active = k%stride === 0;
      // Atom zero is bonded to the platen at the bottom of the diagram.
      const y = 162 - 16*k;
      const isInitial = signal && k === 1;
      if (isInitial) svg(scene, 'circle', {cx:x,cy:y,r:8.6,fill:'none',stroke:color,opacity:.82});
      svg(scene, 'circle', {cx:x, cy:y, r:active ? 5.4 : 3.6,
        fill:active ? (signal ? 'url(#signal)' : 'url(#silver)') : '#16191c',
        stroke:color,'stroke-width':active ? .45 : 1,opacity:active || isInitial ? 1 : .55});
    }
    svg(scene,'text',{x,y:210,fill:signal ? color : show && col===view.column ? '#fffef8' : '#bec0c1'},two(col));
  });
  for (const y of [16,172]) {
    svg(scene,'rect',{x:22,y,width:436,height:8,fill:'url(#plate)'});
    svg(scene,'rect',{x:22,y,width:436,height:1,fill:'#fffefa',opacity:.82});
  }
}

function limit(series) {
  const n = Math.max(...series.flat().map(Math.abs));
  if (!n) return 1;
  const pow = 10**Math.floor(Math.log10(n));
  return pow * [1,1.25,1.5,2,2.5,3,4,5,6,8,10].find(r => r*pow >= n);
}

// Ring markers are the reference. Solid dots are recorded samples. The
// vertical guide always lands on a saved sample, including the view change.
function plot(el, values, reference, cursor, top, title, chain, error, split=chain?12:0) {
  const w = Math.max(el.clientWidth,250);
  const h = Math.max(el.clientHeight,165);
  el.setAttribute('viewBox', '0 0 '+w+' '+h);
  el.setAttribute('aria-label', title);
  el.replaceChildren();
  const l = 53, r = w-13, b = h-26, t = 14;
  const low = chain || error ? -top : 0;
  const X = i => l+i*(r-l)/(values.length-1);
  const Y = v => b-(v-low)*(b-t)/(top-low);
  const line = (x1,y1,x2,y2,kind,attr={}) => svg(el,'line',{x1,y1,x2,y2,class:kind,...attr});
  const label = (x,y,str,anchor='middle') => svg(el,'text',{x,y,'text-anchor':anchor},str);
  for (const v of [low,(low+top)/2,top]) {
    line(l,Y(v),r,Y(v),'rule');
    label(l-8,Y(v)+4,fmt(v,3),'end');
  }
  for (const n of (chain ? [1,6,12,18,24] : [1,10,20,30,40,50])) {
    if (n > values.length) continue;
    line(X(n-1),b,X(n-1),b+4,'rule');
    label(X(n-1),h-5,String(n));
  }
  if (split) line(X(split-.5),t,X(split-.5),b,'ink',{'stroke-dasharray':'3 4',opacity:.48});
  line(X(cursor),t,X(cursor),b,'marker',{'stroke-width':1.1,opacity:.7});
  const radius = Math.min(4,(X(1)-X(0))*.42);
  for (let i=0; i<values.length; i++) {
    const on = i === cursor;
    svg(el,'circle',{cx:X(i),cy:Y(error ? 0 : reference[i]),r:on ? radius+2 : radius,
      class:'ink paper','stroke-width':on ? 1.7 : 1.1});
  }
  // With this drawing order an exactly coincident pair remains visible.
  values.forEach((v,i) => svg(el,'circle',{cx:X(i),cy:Y(v),class:'red',
    r:i===cursor ? radius+0.1 : Math.max(1.2,radius*.63)}));
}

const plans = {
  camera:'Only the viewed column gets full detail.',
  task:'Column 0 takes priority. The viewed column stays coarse.',
  mixed:'Column 0 is fully resolved. The view gets five active atoms.',
  coarse:'Only the two ends of each chain advance.',
  full:'All nine atoms advance in every column.',
  adaptive:'Resolve narrow gaps first, then sample the strip with spare slots.',
  narrow:'Only gaps below three molecular path scales get a kinetic solve.',
  jump:'Use the temperature-jump approximation across every gap.'
};

function chain(d) {
  const ref = d.history.full.contact_mean_force_N.map(n => n*1e12);
  table('chain-table', d, ['camera','task','mixed','coarse','full'],
    r => [integer(r.bond_evaluations),fmt(r.max_contact_mean_force_error_N*1e12),
          fmt(r.max_platen_position_error_m*1e15)]);
  const mode = group('chain-mode',draw);
  const field = group('force-field',draw);
  const step = linkSlider('step',draw);
  $('switch-view').addEventListener('click', () => {
    $('step').value = step()<d.switch_after_step ? d.switch_after_step+1 : d.switch_after_step;
    draw();
  });

  function draw() {
    const i = step();
    const key = mode();
    const run = d.summary[key];
    const view = run.views[Number(i >= d.switch_after_step)];
    const force = d.history[key].contact_mean_force_N.map(n => n*1e12);
    const delta = force.map((v,j) => v-ref[j]);
    const error = field()==='error';
    const values = error ? delta : force;
    const time = fmt(d.time_s[i]*1e15,5)+' fs';
    const request = key==='coarse' ? 'No request' : view.unmet.length ? 'Target missed' : 'Target met';
    const pitch = d.spacing_m*(d.atoms_per_column-1)/2**view.levels[view.column];
    columnMap(d,view,key!=='coarse');
    put('chain-hint',plans[key]);
    put('view-state',request);
    put('view-label','View '+two(view.column));
    put('step-no',i+1);
    put('step-time',time);
    put('bonds',view.work+' / '+run.budget_per_step);
    put('active',view.active_atoms+' / '+d.columns*d.atoms_per_column);
    put('pitch',fmt(pitch*1e12)+' pm');
    put('platen',fmt(d.history[key].platen_displacement_m[i]*1e15)+' fm');
    reading($('force-read'),names[key],fmt(force[i],5)+' pN');
    reading($('force-ref'),'Full',fmt(ref[i],5)+' pN');
    reading($('force-error'),'Error',signed(delta[i])+' pN');
    mark('chain-table',key);
    $('step').setAttribute('aria-valuetext','Step '+(i+1)+', '+time+', view on column '+view.column);
    $('switch-view').setAttribute('aria-label',i<d.switch_after_step ? 'First step in view 6' : 'Last step in view 1');
    const label = names[key]+' at step '+(i+1)+'. Force '+fmt(force[i])+' pN, full reference '+
      fmt(ref[i])+' pN, error '+signed(delta[i])+' pN. ';
    plot($('force-plot'),values,ref,i,error ? limit([values]) : limit([values,ref]),
      (error ? 'Signed error' : 'Mean force')+' in pN by step. '+label,true,error);
    put('chain-live',label+view.active_atoms+' active atoms. '+request+'.');
  }
  draw();
}

function gap(d) {
  const full = d.history.full;
  table('gap-table', d, ['adaptive','narrow','jump','full'],
    r => [integer(r.updates),fmt(r.pad.mae_J*1e6),fmt(r.strip.mae_J*1e6)]);
  const worlds = d.target_m.map(target => {
    const panel = $('gap-world').content.firstElementChild.cloneNode(true);
    $('worlds').append(panel);
    panel.querySelector('h3').textContent = fmt(target*1e6)+' µm target';
    return selector => panel.querySelector(selector);
  });
  const mode = group('gap-mode',draw);
  const area = group('gap-area',draw);
  const field = group('gap-field',draw);
  const exchange = linkSlider('exchange',draw);
  function draw() {
    const i = exchange();
    const key = mode();
    const run = d.history[key];
    const row = run[i];
    const error = field()==='error';
    const metric = area()+'_J';
    const scope = area()==='pad' ? 'pad' : 'strip';
    const series = worlds.map((_,j) => {
      const raw = run.map(s => s[metric][j]*1e6);
      const ref = full.map(s => s[metric][j]*1e6);
      const delta = raw.map((v,k) => v-ref[k]);
      return {raw,ref,delta};
    });
    const top = limit(series.flatMap(t => error ? [t.delta] : [t.raw,t.ref]));
    const clock = fmt(row.time_s*1000)+' ms';
    const live = [names[key]+', '+scope+', '+clock+'.'];
    for (const [j,find] of worlds.entries()) {
      const {raw,ref,delta} = series[j];
      const title = find('h3').textContent+'. '+scope+' heat '+fmt(raw[i],6)+' µJ, signed error '+signed(delta[i])+' µJ.';
      const label = error ? 'Signed error' : 'Cumulative heat';
      find('.unit').textContent = label+' · µJ';
      plot(find('svg'),error ? delta : raw,ref,i,top,label+' in µJ by exchange. '+title,false,error);
      reading(find('.chosen'),names[key],fmt(raw[i],6)+' µJ');
      reading(find('.reference'),'Full',fmt(ref[i],6)+' µJ');
      reading(find('.delta'),'Error',signed(delta[i])+' µJ');
      find('.counter i').style.width = row.selected[j]*100/64+'%';
      find('.counter b').style.left = row.required[j]*100/64+'%';
      const counts = find('.counts');
      counts.replaceChildren();
      for (const s of [row.selected[j]+' kinetic',row.required[j]+' narrow',row.unmet[j]+' strip misses']) {
        const span = document.createElement('span');
        span.textContent = s;
        counts.append(span);
      }
      live.push(title);
    }
    put('gap-hint',key==='full' ? 'All 128 gas columns get a kinetic solve.' : plans[key]);
    put('exchange-no',i+1);
    put('exchange-time',clock);
    put('selected',total(row.selected)+' / '+(key==='adaptive' ? d.slots+' slots' : '128'));
    put('missed',total(row.unmet)+' / 32');
    put('updates',integer(row.updates));
    put('updates-full',integer(full[i].updates));
    $('exchange').setAttribute('aria-valuetext','Exchange '+(i+1)+', '+clock);
    mark('gap-table',key);
    put('gap-live',live.join(' '));
  }
  draw();
}

// Nine disjoint collision regions at the recorded 40 mm opening. Values in
// millimetres are low and high corners in the closed tray's coordinate frame.
const drawerParts = [
  ['guide/floor',     'Guide floor',   [-80,-15,-9], [120,105,-3]],
  ['guide/rail_neg_y','Rail −Y',       [-80,-15,-3], [120,-5,60]],
  ['guide/rail_pos_y','Rail +Y',       [-80,95,-3],  [120,105,60]],
  ['tray/floor',      'Tray floor',    [-40,0,0],    [70,90,5]],
  ['tray/wall_neg_y', 'Wall −Y',       [-40,0,5],    [70,5,50]],
  ['tray/wall_pos_y', 'Wall +Y',       [-40,85,5],   [70,90,50]],
  ['tray/front',      'Tray front',    [-40,5,5],    [-35,85,50]],
  ['tray/back',       'Tray back',     [65,5,5],     [70,85,50]],
  ['tray/pull',       'Pull',          [-66,27,19],  [-40,63,31]]
].map(([id,label,lo,hi]) => {
  const [w,h,t] = hi.map((n,i)=>n-lo[i]);
  return {key:'drawer/'+id, label, x:lo[0]+80, y:105-hi[1], w,h, thickness:Math.min(w,h,t)};
});
const pull = drawerParts[8];
const cells = (r,p) => 2**r.levels[p.key];
const pitch = (r,p) => p.thickness*1000/cells(r,p);

function drawerPlan(row, view, inspected) {
  const root = $('drawer-map');
  root.replaceChildren();
  const plan = svg(root,'g',{transform:'translate(6 13) scale(1.64)'});
  const patch = (p,attrs) => svg(plan,'rect',{x:p.x,y:p.y,width:p.w,height:p.h,...attrs});
  for (const part of drawerParts) {
    const n = cells(row,part);
    const base = part === pull ? 'url(#copper)' : 'url(#birch)';
    patch(part,{fill:base,stroke:'#181714','stroke-width':.6});
    if (part !== pull) {
      patch(part,{fill:'url(#timber)'});
      patch(part,{fill:'#181619',opacity:.62-.095*row.levels[part.key]});
    }
    const title = part.label+' · '+n+(n===1?' cell':' cells');
    svg(plan.lastElementChild,'title',{},title);
  }
  // The footprint is exactly 24 pixels wide at 120 µm/pixel. The reticle
  // extends beyond that physical footprint for visibility at phone sizes.
  patch(inspected,{stroke:'#fff9e8','stroke-width':1.3,fill:'none'});
  const cross = svg(plan,'g',{transform:'translate('+(view.x+view.w/2)+' '+(view.y+view.h/2)+')'});
  for (const [stroke,width] of [['#19100e',2.2],['#ffaba0',1.]]) {
    svg(cross,'path',{d:'M-10 0h6M4 0h6M0 -10v6M0 4v6',stroke,'stroke-width':width});
    svg(cross,'circle',{cx:0,cy:0,r:6,stroke,fill:'none','stroke-width':width});
  }
  svg(cross,'rect',{x:-1.44,y:-1.44,width:2.88,height:2.88,fill:'#e04a3e',stroke:'#fffbea','stroke-width':.55});
  const n = cells(row,inspected);
  const cuts = svg(root,'g',{transform:'translate(366 32)'});
  svg(cuts,'rect',{x:0,y:0,width:86,height:152,fill:'url(#birch)',stroke:'#fff9e8'});
  svg(cuts,'rect',{x:0,y:0,width:86,height:152,fill:'url(#timber)'});
  if (inspected === pull) {
    svg(cuts,'rect',{x:0,y:-152/12,width:86,height:152/12,fill:'url(#copper)'});
  }
  for (let i=1; i<n; i++) {
    svg(cuts,'line',{x1:0,x2:86,y1:152*i/n,y2:152*i/n,stroke:'#271c10','stroke-width':.9});
  }
  svg(cuts,'text',{x:43,y:178,'text-anchor':'middle',fill:'#f6f2ea','font-size':16},inspected.thickness+' mm');
  $('drawer-plan').setAttribute('aria-label','Drawer plan. Observation on '+view.label+
    '. Section through '+inspected.label+', '+inspected.thickness+' mm, '+n+' active cells.');
  put('drawer-cells',n+(n===1?' cell':' cells')+' · '+fmt(pitch(row,inspected),6)+' µm');
  put('drawer-view','View · '+view.label);
}

function drawer(data) {
  const modes = ['camera','adaptive','full'];
  const runs = Object.fromEntries(data.map(run => [run.mode,run]));
  const inspect = $('drawer-inspect');
  for (const run of data) {
    if (run.history.length!==40 || run.opening_m!==.04 || run.requested_pitch_m!==.00012 ||
        run.history.some(r => drawerParts.some(p => !Number.isInteger(r.levels[p.key])))) {
      throw Error('Unexpected drawer geometry or grid');
    }
  }
  table('drawer-table',{summary:runs},modes,r=>[
    integer(r.total_work),fmt(r.heat_to_pull_J,5),r.history[39].contact_cell_K.toFixed(3)
  ]);
  for (const p of drawerParts) inspect.add(new Option(p.label,p.key));
  const mode = group('drawer-mode',draw);
  const field = group('drawer-field',draw);
  const step = linkSlider('drawer-step',draw);
  const change = runs.full.history.findIndex(r => r.observed!==runs.full.history[0].observed);
  const hints = {
    camera:'The microscope alone chooses detail. The pull gets one cell.',
    adaptive:'A 200 µm requirement keeps all 64 pull cells active.',
    full:'All nine sections keep 64 cells each.'
  };
  inspect.addEventListener('change',draw);
  $('drawer-switch').addEventListener('click',() => {
    $('drawer-step').value = step()<change ? change+1 : change;
    draw();
  });
  function draw() {
    const key = mode(), i = step(), heat = field()==='heat';
    const row = runs[key].history[i];
    const view = drawerParts.find(p=>p.key===row.observed);
    const chosen = drawerParts.find(p=>p.key===inspect.value) || view;
    const samples = run => run.history.map(r => heat ?
      run.finger_capacity_J_K*(315-r.plate_K) : r.contact_cell_K-295);
    const ys = samples(runs[key]), ref = samples(runs.full);
    const unit = heat?' J':' K';
    const time = row.time_s.toFixed(2)+' s';
    const label = names[key]+', '+time+'. '+(heat?'Cumulative heat':'Contact cell rise')+
      ' '+fmt(ys[i],5)+unit+', Full '+fmt(ref[i],5)+unit+'.';
    const status = row.unsupported.includes(view.key) ? 'The finest rail grid cannot meet 120 µm.' :
      row.unmet.includes(view.key) ? 'The tray floor misses the requested 120 µm spacing.' :
      'The tray floor meets the requested 120 µm spacing.';
    put('drawer-target',view.label+' · '+fmt(pitch(row,view),6)+' µm. '+status);
    put('drawer-hint',hints[key]);
    put('drawer-no',i+1);
    put('drawer-time',time);
    put('drawer-unit','·'+unit);
    put('pull-count',cells(row,pull)+' / 64');
    put('pull-pitch',fmt(pitch(row,pull),6)+' µm');
    put('plate-temp',row.plate_K.toFixed(3)+' K');
    put('drawer-work',integer(row.work));
    $('drawer-step').setAttribute('aria-valuetext','Step '+(i+1)+', '+time+', view on '+view.label);
    $('drawer-switch').setAttribute('aria-label',i<change?'First step viewing the tray floor':'Last step viewing the rail');
    reading($('drawer-read'),names[key],fmt(ys[i],5)+unit);
    reading($('drawer-ref'),'Full',fmt(ref[i],5)+unit);
    reading($('drawer-delta'),'Error',signed(ys[i]-ref[i])+unit);
    mark('drawer-table',key);
    drawerPlan(row,view,chosen);
    plot($('drawer-plot'),ys,ref,i,limit([ys,ref]),label,false,false,change);
    put('drawer-live',label+' '+status+' '+chosen.label+' has '+cells(row,chosen)+' cells.');
  }
  draw();
}

async function report(name) {
  const response = await fetch(new URL(name+'.json',import.meta.url));
  if (!response.ok) throw Error('Could not open '+name);
  return response.json();
}
async function load(name, initialize) {
  try {
    const data = name==='drawer' ?
      await Promise.all(['drawer/camera','drawer/adaptive','drawer/full'].map(report)) : await report(name);
    $(name+'-panel').hidden = false;
    initialize(data);
    $(name+'-status').hidden = true;
  } catch (error) {
    console.error(error);
    $(name+'-panel').hidden = true;
    put(name+'-status','The interactive chart could not load. See the report under “Reproduce the comparison”.');
  }
}
load('chain',chain);
load('gap',gap);
load('drawer',drawer);

// The tactile strip has a separate trace and only loads near chapter 04.
const padPath = 'gripper/pad/box0';
const policies = {
  adaptive:['Adaptive','The camera moves to the pad for ticks 33–80. The sensor controls lift.'],
  full:['Full','All three strips use 32 bins. The sensor controls lift.'],
  offscreen:['Offscreen','The view stays on the guides. Four pad bins still control lift.'],
  scripted:['Scripted','The strip logs a trip, but only the schedule controls lift.']
};

function strip(row) {
  const el = $('contact-bars');
  el.replaceChildren();
  const bins = row.pad_bins_N;
  const width = 408/bins.length;
  for (const [i,f] of bins.entries()) {
    const x = 46+i*width;
    const height = 100*f/2.5;
    svg(el,'rect',{x:x+1,y:10,width:width-2,height:100,fill:'url(#bin-wall)',
      stroke:'#747474','stroke-width':.65});
    svg(el,'rect',{x:x+1,y:110-height,width:width-2,height,fill:'url(#bin-signal)'});
  }
  const text = (x,y,s,anchor='middle') => svg(el,'text',
    {x,y,'text-anchor':anchor,fill:'#e7e6de','font-size':16},s);
  text(38,21,'2.5','end');
  text(38,109,'0','end');
  text(46,133,'−x','start');
  text(250,133,'Centre');
  text(454,133,'+x','end');
  svg(el,'line',{x1:250,x2:250,y1:6,y2:113,stroke:'#eee8db','stroke-dasharray':'2 3'});
  const peak = Math.max(...bins);
  $('contact-strip').setAttribute('aria-label',bins.length+' bins from left to right. '+
    (peak ? 'Largest filtered load '+fmt(peak)+' N in bin '+(bins.indexOf(peak)+1)+'.' : 'All bins empty.'));
  put('bin-caption','Filtered force per bin · N');
  put('camera-view',row.camera_paths.includes(padPath) ? 'View · Pad':'View · Guides');
}

// A rolling 21-tick window keeps single-sample decisions legible on phones.
function detailPlot(values, reference, at, moment, threshold, label) {
  const el = $('contact-plot');
  const w = Math.max(el.clientWidth,250), h = Math.max(el.clientHeight,170);
  el.setAttribute('viewBox','0 0 '+w+' '+h);
  el.setAttribute('aria-label',label);
  el.replaceChildren();
  const left = 37, right = w-15, bottom = h-26, top = 13;
  const start = Math.max(0,Math.min(at-10,values.length-21));
  const low = moment?0:-1, high = moment?5:60;
  const x = i => left+(i-start)*(right-left)/20;
  const y = v => bottom-(v-low)*(bottom-top)/(high-low);
  const text = (a,b,v,anchor='middle') => svg(el,'text',{x:a,y:b,'text-anchor':anchor},v);
  for (const v of (moment?[0,threshold,5]:[0,30,60])) {
    const trip = moment && v===threshold;
    svg(el,'line',{x1:left,x2:right,y1:y(v),y2:y(v),class:trip?'marker':'rule',
      'stroke-dasharray':trip?'4 4':'none'});
    text(left-7,y(v)+4,fmt(v),'end');
  }
  for (let i=start; i<=start+20; i+=5) text(x(i),h-5,i+1);
  svg(el,'line',{x1:x(at),x2:x(at),y1:top,y2:bottom,class:'marker',opacity:.65});
  for (let i=start; i<=start+20; i++) {
    const r=i===at?5.4:3.65;
    svg(el,'circle',{cx:x(i),cy:y(reference[i]),r,class:'ink paper','stroke-width':1.2});
    svg(el,'circle',{cx:x(i),cy:y(values[i]),r:r*.63,class:'red'});
  }
}

function feedback(report) {
  const runs = report.cases;
  const threshold = report.threshold_Nm*1000;
  const mode = group('contact-mode',draw);
  const field = group('contact-field',draw);
  const tick = linkSlider('contact-tick',draw);
  const slider = $('contact-tick');
  $('contact-next').addEventListener('click',()=>{ slider.stepUp(); draw(); });
  const command = r => r ? (r.command==='press' ? 'Press':'Lift') : 'End';
  for (const [key,[title]] of Object.entries(policies)) {
    const {summary:s,history} = runs[key];
    if (history.length!==160 || history.some((r,i)=>r.tick!==i+1 ||
         r.bins[padPath]!==r.pad_bins_N.length) || history[s.first_lift_tick-1].command!=='lift')
      throw Error('Unexpected gripper record');
    const tr = $('contact-table').insertRow();
    tr.dataset.mode=key;
    const th=document.createElement('th');
    th.scope='row';
    th.textContent=title;
    tr.append(th);
    for (const [name,t] of [['sensor trip',s.trip_tick],['first lift',s.first_lift_tick]]) {
      const button = document.createElement('button');
      button.type='button';
      button.textContent=t;
      button.setAttribute('aria-label',title+' '+name+' at tick '+t);
      button.addEventListener('click',()=>{
        slider.value=t;
        $('contact-mode').querySelector('[data-mode="'+key+'"]').click();
        draw();
        slider.focus({preventScroll:true});
        $('contact').scrollIntoView({block:'start'});
      });
      tr.insertCell().append(button);
    }
    tr.insertCell().textContent=(1000*s.normal_impulse_Ns).toFixed(2);
    tr.insertCell().textContent=integer(s.total_sensor_updates);
  }

  function draw() {
    const key=mode(), i=tick(), moment=field()==='moment';
    const [title,hint]=policies[key];
    const {history,summary:s}=runs[key];
    const r=history[i], next=history[i+1];
    const trip=r.tick===s.trip_tick, lifting=r.tick>=s.first_lift_tick;
    const scheduled=s.lift_reason==='schedule';
    let decision = 'Monitoring the pad';
    if (trip) decision = scheduled ? 'Trip logged · schedule unchanged' : 'Threshold reached · lift requested';
    else if (lifting) decision = scheduled ? 'Scheduled lift' : 'Sensor requested lift';
    else if (next?.command==='lift') decision = 'Scheduled lift next tick';
    else if (r.tick>s.trip_tick) decision = 'Trip logged · waiting for schedule';
    put('contact-hint',hint);
    put('cmd-at','Tick '+r.tick);
    put('cmd-after',next?'Tick '+next.tick:'No next tick');
    put('cmd-now',command(r));
    put('cmd-next',command(next));
    put('trip-state',decision);
    put('contact-no',r.tick);
    put('contact-time',fmt(r.end_s*1000)+' ms');
    put('contact-bins',r.bins[padPath]);
    put('contact-load',fmt(r.plate_load_N[padPath])+' N');
    put('contact-filter',fmt(total(r.pad_bins_N))+' N');
    put('contact-work',r.sensor_updates);
    $('contact-next').disabled=!next;
    strip(r);
    mark('contact-table',key);
    const values=history.map(row=>moment?1000*Math.abs(row.pad_moment_Nm):1e6*row.z_m);
    const ref=moment?history.map(row=>1000*Math.abs(row.shadow_moment_Nm)):
                     runs.full.history.map(row=>1e6*row.z_m);
    const unit=moment?'mN·m':'µm', other=moment?'32 bins':'Full';
    put('contact-axis',(moment?'Pad':'Slide')+' · '+unit);
    reading($('contact-read'),title,fmt(values[i],5));
    reading($('contact-ref'),other,fmt(ref[i],5));
    reading($('contact-difference'),'Difference',signed(values[i]-ref[i]));
    const label = (moment?'Moment magnitude':'Slide height')+' at tick '+r.tick+'. '+
      title+' '+fmt(values[i])+' '+unit+', '+other+' '+fmt(ref[i])+' '+unit+'.';
    detailPlot(values,ref,i,moment,threshold,label);
    put('contact-note',moment ?
      'Over 21 ticks, dots show the magnitude of the filtered moment. The dashed line is the 2.4 mN·m threshold. Rings show a separate 32-bin reading of this same motion. A trip also needs a positive current pad load.' :
      'Dots show slide height at the end of each tick. Rings follow the separate Full run. After commands diverge, the two runs can have different positions and loads.');
    put('gap-impulse',title+' includes '+fmt(1000*s.positive_gap_impulse_Ns)+' mN·s of its '+
      fmt(1000*s.normal_impulse_Ns)+' mN·s total normal impulse from rows with a positive initial gap.');
    slider.setAttribute('aria-valuetext','Tick '+r.tick+', '+command(r)+'. '+decision+'.');
    put('contact-live',label+' '+decision+'. '+(next?'Next command '+command(next)+'.':'End of record.'));
  }
  draw();
}

function openFeedback() {
  let observer, started=false;
  const section=$('contact');
  async function show() {
    if (started) return;
    started=true;
    observer?.disconnect();
    window.removeEventListener('hashchange',anchor);
    try {
      const d = await report('press');
      $('contact-panel').hidden=false;
      feedback(d);
      $('contact-status').hidden=true;
    } catch (error) {
      console.error(error);
      $('contact-panel').hidden=true;
      put('contact-status','The chart could not load. See the feedback report under “Reproduce the comparison”.');
    }
  }
  function anchor() { if (location.hash==='#contact') show(); }
  if (location.hash==='#contact' || !('IntersectionObserver' in window)) return show();
  observer=new IntersectionObserver(entries=>{
    if (entries.some(e=>e.isIntersecting)) show();
  },{rootMargin:'400px'});
  observer.observe(section);
  window.addEventListener('hashchange',anchor);
}
openFeedback();

// Static spring cases. Each choice selects a recorded result, never a new solve.
const sections = [
  ['cable/west/gauge','West gauge'], ['cable/west/span','West span'],
  ['cable/east/span','East span'], ['cable/east/gauge','East gauge']
];

function stackArt(run, selected) {
  const scene = $('stack-art');
  scene.replaceChildren();
  const bounds = [16,88,240,392,464];
  const text = (x,y,label,fill='#f4eee3') => svg(scene,'text',
    {x,y,fill,'text-anchor':'middle','font-size':16},label);
  for (let s=0;s<sections.length;s++) {
    const [path] = sections[s];
    const left=bounds[s], right=bounds[s+1], middle=(left+right)/2;
    const end=s===0 || s===3;
    const color=path===selected?'#ffa094':'#d1d0c9';
    if (selected===path) {
      svg(scene,'rect',{x:left+2,y:29,width:right-left-4,height:145,
        fill:'#ff9389','fill-opacity':.08,stroke:color,'stroke-width':1.2});
    }
    const section=run.layers[path];
    text(middle,194,integer(section.records),color);
    // Sampled symbols show eight parallel paths. Only the centre spans
    // have inserts. The east motif is host, host, insert, host.
    const count=end?6:8;
    const dx=(right-left)/count;
    for (let row=0;row<8;row++) {
      const y=47+row*15.5;
      let hard='',soft='';
      for(let j=0;j<count;j++) {
        const x=left+dx*j;
        const shape='M'+x+' '+y+'h'+dx*.16+'l'+dx*.17+' -3.1 '+dx*.17+' 6.2 '+
          dx*.17+' -6.2 '+dx*.17+' 3.1h'+dx*.16;
        if (run.insert && s===2 && j%4===2) soft+=shape;
        else hard+=shape;
        if (j>0 && (end || section.explicit_bonds))
          svg(scene,'circle',{cx:x,cy:y,r:end?2.9:2.45,fill:'url(#stack-atom)'});
      }
      svg(scene,'path',{d:hard,fill:'none',stroke:'#d2d2cc','stroke-width':end ? .92 : 1.2});
      if (soft) svg(scene,'path',{d:soft,fill:'none',stroke:'#ff948a','stroke-width':2.5});
    }
  }
  for (const x of bounds) svg(scene,'rect',{x:x-2.5,y:36,width:5,height:130,fill:'url(#stack-metal)'});
  // A lens over the west gauge, a measurement bracket over the east.
  svg(scene,'circle',{cx:53,cy:13,r:9,stroke:'#dadbd9',fill:'none','stroke-width':2});
  svg(scene,'path',{d:'M60 6L65 1M408 7V18H448V7M428 3V23',
    stroke:'#ffa094','stroke-width':1.7,fill:'none'});
  svg(scene,'path',{d:'M99 14H225M255 14H381M164 7l-7 14M171 7l-7 14M324 7l-7 14M331 7l-7 14',
    stroke:'#a3a9ad','stroke-width':1.2,fill:'none'});
  $('stack-map').setAttribute('aria-label','Eight parallel strands from the west microscope to the east task gauge. '+
    sections.map(([p,label])=>label+' '+integer(run.layers[p].records)+' records').join(', ')+'.');
}

function stack(runs) {
  const length = group('stack-span',draw);
  const short = group('stack-compact',draw);
  const long = group('stack-long',draw);
  let selected=sections[3][0];
  const rows=sections.map(([path,label]) => {
    const row=$('stack-table').insertRow();
    row.dataset.mode=path;
    const th=document.createElement('th');
    th.scope='row';
    const b=document.createElement('button');
    b.type='button';
    b.textContent=label;
    b.setAttribute('aria-controls','stack-detail');
    b.addEventListener('click',()=>{ selected=path; draw(); });
    th.append(b);
    row.append(th);
    return {button:b, count:row.insertCell(), extension:row.insertCell()};
  });
  function draw() {
    const compact=length()==='compact';
    $('stack-long').hidden=compact;
    $('stack-compact').hidden=!compact;
    const r=runs[compact?short():long()];
    const dx=m=>m>=.001?fmt(m*1000,5)+' mm':fmt(m*1e12,5)+' pm';
    for(const [j,[key]] of sections.entries()) {
      const record=r.layers[key];
      rows[j].button.setAttribute('aria-pressed',String(key===selected));
      rows[j].count.textContent=integer(record.records);
      rows[j].extension.textContent=dx(record.extension_m);
    }
    mark('stack-table',selected);
    const picked=r.layers[selected];
    const local=picked.explicit_bonds?
      'Each record holds one spring. The first stretches '+fmt(picked.first_bond_extension_m*1e15,5)+' fm.' :
      'One record covers '+integer(picked.bonds_per_record)+' springs. Only the span extension is stored.';
    const name=sections.find(([key])=>key===selected)[1];
    put('stack-detail',name+' · '+local);
    put('stack-force',(r.force_N*1e12).toFixed(3)+' pN');
    put('stack-bond',fmt(r.layers['cable/east/gauge'].first_bond_extension_m*1e15,5)+' fm');
    put('stack-records',integer(r.records));
    put('stack-bytes',integer(r.field_bytes));
    put('stack-key',r.insert?'Insert · 20 N/m':'Host springs only');
    put('stack-summary','Total stretch '+dx(r.extension_m)+' across '+integer(r.represented_bonds)+
      ' springs. The numbers beneath the stack count stored records in each section.');
    stackArt(r,selected);
  }
  draw();
}

async function openStack() {
  try {
    const results=await Promise.all(['reduced','explicit','insert','plain'].map(async key=>
      [key,await report('stack/'+key)]));
    stack(Object.fromEntries(results));
    $('stack-panel').hidden=false;
    $('stack-status').hidden=true;
  } catch(error) {
    console.error(error);
    put('stack-status','The illustration could not load. See the four stack reports under “Reproduce the comparison”.');
  }
}
openStack();
