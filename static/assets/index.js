// LeanSim asset browser. The URL holds the selection, filters and result page.
import {drawRobot} from './visual.js?v=atlas2';
const linksReady=import('./material-links.js?v=appliances1').catch(()=>null);
const devicesReady=import('./appliances.js?v=appliances1').catch(()=>null);
let atlas,devices;

const $ = id => document.getElementById(id);
const root='static/assets/', reader=$('reader'), size=28;
const types = {all:'All',robot:'Robots',object:'Objects',model:'Models',template:'Builders',collection:'Collections',import:'Import'};
const status = {all:'All entries',working:'Working examples',catalogued:'Catalogue only'};
const sources = ['all','bundled','local','study'];
const suites = {libero:'LIBERO',robodojo:'RoboDojo',robolab:'RoboLab'};
const support = {articulated:'Articulated arm',manual:'Standalone drives',pneumatic:'Vacuum model',
  parked:'Parked arm',card:'Actuator card',card_fk:'Articulation and card'};
const first = ['panda','drawer_birch','containers','g1','apple_ct','controls','textiles','mechanisms',
  'cube','banana_nendran','vessel','libero','stacking','fasteners','fixtures','hardwood','contents','surfaces',
  'solids','slide','droid','x5','robot_sheets','libero_pro','robodojo','robolab','robot_import','object_import'];
const defaults = {kind:'all',view:'all',source:'all',group:'all',q:'',page:1};
const records=new Map(), groups=new Map(), meshes=new Map(), taskNames=new Set();
const label = s => s.replaceAll('_',' ').replace(/^./,c=>c.toUpperCase());
const plain = s => s.normalize('NFKD').toLowerCase().replace(/[\u0300-\u036f]/g,'').replace(/[^a-z0-9]+/g,' ').trim();
const list = a => Array.isArray(a)?a:[];
const text = a => typeof a==='string'?a:'';
const valid = id => typeof id==='string' && /^[a-z0-9_][a-z0-9_-]*$/i.test(id);
const el = (tag,cls,copy) => {
  const node=document.createElement(tag);
  if(cls) node.className=cls;
  if(copy!=null) node.textContent=copy;
  return node;
};
const link = (name,url,cls) => {
  const l=el('a',cls,name);
  try {
    const u=new URL(url,document.baseURI);
    if(url && ['https:','http:'].includes(u.protocol) && !u.username && !u.password) l.setAttribute('href',url);
  } catch { /* Keep the credit visible if the link is invalid. */ }
  return l;
};
function more(name,href) {
  const a=link(name+' ',href);
  const arrow=el('i','','↗'); arrow.setAttribute('aria-hidden','true'); a.append(arrow);
  return a;
}
function imagePath(s) {
  return typeof s==='string' && /^static\/[a-z0-9_.\/-]+\.(?:webp|jpe?g|png|svg|avif)$/i.test(s) &&
    !s.includes('..') ? s : '';
}
function section(title) {
  const d=el('details','a-note');
  d.append(el('summary','',title));
  return d;
}
async function get(file) {
  const r=await fetch(root+file+'?v=modules1',{credentials:'same-origin'});
  if(!r.ok) throw Error('Missing catalogue resource');
  return r.json();
}
let data=[], profiles=null, plates={}, matches=[], filters={...defaults}, current=null,
  trigger=null, shown='', gridObserver=null, dialogCleanup=null, disposers=[];
function route(row=null,state=filters) {
  const q=new URLSearchParams();
  if(row?.model) q.set('model',row.model);
  for(const k of Object.keys(defaults)) if(state[k]!==defaults[k]) q.set(k,state[k]);
  return '#asset'+(row?'/'+row.path:'')+(q.size?'?'+q:'');
}
const jump = state => route(null,{...defaults,...state});
const variant = patch => route(null,{...filters,page:1,...patch});
function register(r) {
  if(!valid(r.id)||!text(r.name)||!Object.hasOwn(types,r.kind)||records.has(r.key)) throw Error('Invalid entry');
  r.hiddenText=plain([r.id,r.model,r.name,r.key,r.summary,r.kind,r.availability,r.tag,r.family,
    r.collection,r.subgroup,r.attribution,...list(r.aliases),...list(r.roles),...list(r.materials),
    ...list(r.tasks),...list(r.capabilities),r.parent?.name,...(atlas?.terms('assets',r.key)||[])].filter(Boolean).join(' '));
  r.tight=r.hiddenText.replaceAll(' ','');
  records.set(r.key,r); data.push(r);
}
function group(id,title,bucket) {
  if(!groups.has(id)) groups.set(id,{title,bucket});
  return id;
}
function baseRows(catalog,recipes,models) {
  const children=[];
  for(const entry of [...catalog].sort((a,b)=>first.indexOf(a.id)-first.indexOf(b.id))) {
    const id=entry.id, study=entry.availability==='Study preview'||id==='g1';
    const included=entry.availability==='Included';
    const working=entry.kind==='template'||['panda','x5','slide','cube','drawer_birch'].includes(id);
    const row={...entry,key:id,path:id,rec:recipes[id],origin:'feature',working,
      sourceType:study?'study':included?'bundled':'local',
      tag:study?'Study preview':working?(['panda','x5'].includes(id)?'Arm calculation':'Included example'):
        entry.kind==='import'?'Custom files':id==='robot_sheets'?'Sheet index':entry.kind==='collection'?'Task index':'Local files'};
    register(row);
    for(const name of list(entry.templates)) {
      if(!valid(name)||!Object.hasOwn(models,name)) throw Error('Missing model');
      const key='model/'+name;
      children.push({...row,key,id:name,path:id,model:name,kind:'model',name:label(name),origin:'model',parent:row,
        tag:'Geometry example',rec:models[name],templates:undefined,
        group:group('models_'+id,entry.name,'Model families'),media:root+'models/'+name+'.webp'});
    }
  }
  for(const row of children) register(row);
}
function robotRows(bundle) {
  if(bundle.schema!=='leansim.robots/1'||bundle.counts?.entries!==Object.keys(bundle.robots).length)
    throw Error('Invalid robot index');
  const rows=[];
  for(const [id,item] of Object.entries(bundle.robots)) {
    if(item.id!==id||!valid(id)||!Object.hasOwn(support,item.support)||!text(item.example)) throw Error('Invalid robot');
    const key='robot/'+id;
    rows.push({...item,key,path:key,origin:'profile',working:true,sourceType:'bundled',tag:support[item.support],
      group:group('robots_'+item.family,label(item.family),'Robot profiles'),rec:{
        action:item.entry==='card'?'Load the actuator profile':'Try the standalone model',
        code:item.example,requires:'LeanSim on CPU. This example runs outside a task scene.',
        result:item.entry==='card'?'Inspect the rotary drive batch shape.':'Inspect the sheet’s source counts and construct the selected model.'}});
  }
  for(const item of list(bundle.imports)) {
    const key='import/'+item.id;
    rows.push({...item,key,path:key,origin:'route',working:false,sourceType:'local',tag:'Bring your own files',
      roles:['Robot import'],summary:item.availability,attribution:'LeanSim loader. Check the original description and mesh licences.',
      rec:{code:item.example,action:'Load your description',requires:item.availability,
           result:'Check the required files and joint conventions before creating a rollout.'}});
  }
  for(const row of rows) register(row);
  profiles=bundle;
}
function objectRows(rows) {
  if(!Array.isArray(rows)) throw Error('Missing scene index');
  for(const item of rows) {
    const collection=suites[item.collection];
    if(!collection||item.kind!=='object'||!valid(item.id)||!Array.isArray(item.tasks)) throw Error('Invalid object');
    const tag=item.availability, working=item.working===true;
    const rec=item.recipe|| (text(item.example)?{code:item.example,action:'Inspect this entry',
      requires:item.requires||'Requires the matching source files.',result:item.result||''}:null);
    register({...item,key:item.id,path:item.id,origin:'scene',sourceType:'local',media:imagePath(item.media),
      group:group(item.collection,collection,'Task collections'),subgroup:collection,working,tag,rec});
  }
}
function resetSection(load,warning) {
  const start=data.length, keys=[...groups.keys()];
  try {load();}
  catch {
    for(const row of data.splice(start)) records.delete(row.key);
    for(const k of groups.keys()) if(!keys.includes(k)) groups.delete(k);
    $('notice').hidden=false;
    $('notice').append(warning+' ');
  }
}
function overview() {
  const choices=[
    ['profile','Robot profiles',{kind:'robot'},'Kinematics, drives and cards'],
    ['model','Individual models',{kind:'model'},'Dimensions and Python examples'],
    ['scene','Scene records',{kind:'object'},'Objects indexed by source task'],
    ['appliance','Appliance previews',{kind:'appliance'},'Controls and energy use']
  ];
  const box=$('overview');
  for(const [origin,title,state,caption] of choices) {
    const n=data.filter(r=>r.origin===origin).length;
    if(!n) continue;
    const a=link('',jump({...state,group:origin==='profile'?'profiles':origin==='scene'?'scenes':'all'}));
    const main=el('span');
    main.append(el('b','',title),el('small','',caption));
    a.append(el('strong','',n),main);
    box.append(a);
  }
  box.hidden=!box.children.length;
  const byName=new Map();
  for(const [id,g] of groups) {
    if(!byName.has(g.bucket)) {
      const opt=el('optgroup');
      opt.label=g.bucket;
      if(['Robot profiles','Task collections'].includes(g.bucket)) opt.append(new Option('All '+g.bucket.toLowerCase(),g.bucket==='Robot profiles'?'profiles':'scenes'));
      byName.set(g.bucket,opt);
      $('group').append(opt);
    }
    byName.get(g.bucket).append(new Option(g.title,id));
  }
}

function geometry(row) {
  if(!row.geometry) return Promise.resolve(null);
  if(row.geometry!=='geometry/'+row.id+'.json') return Promise.reject(Error('Incorrect diagram reference'));
  if(!meshes.has(row.id)) {
    meshes.set(row.id,get('bundle/'+row.geometry).catch(err=>{meshes.delete(row.id);throw err;}));
  }
  return meshes.get(row.id);
}
function diagram(box,row,small=false) {
  let retired=false, remove;
  function draw() {
    box.setAttribute('aria-busy','true');
    box.replaceChildren(el('span','a-loading','Loading diagram…'));
    geometry(row).then(g=>{
      if(retired) return;
      box.replaceChildren();
      // The dialog uses the same copyable example layout for all asset types.
      remove=drawRobot(box,small?row:{...row,example:null},g,{compact:small});
    }).catch(()=>{
      if(retired) return;
      const note=el('span','a-unavailable','Diagram unavailable');
      if(!small) {
        const retry=el('button','','Retry');
        retry.type='button'; retry.onclick=draw;
        note.append(' ',retry);
      }
      box.replaceChildren(note);
    }).finally(()=>{if(!retired) box.removeAttribute('aria-busy');});
  }
  draw();
  return ()=>{retired=true;remove?.();};
}
function picture(row,small) {
  const im=el('img'), plate=plates[row.id];
  im.alt=small?'':row.model?row.name+' · model geometry':text(row.alt)||plate?.alt||row.name;
  im.loading=small?'lazy':'eager';
  im.decoding='async';
  im.addEventListener('error',()=>im.replaceWith(el('span','a-unavailable','Preview unavailable')),{once:true});
  im.src=imagePath(row.media);
  return im;
}
function badge(row) {
  if(row.origin==='appliance') return 'Preview';
  return row.working?'Working':'Catalogued';
}
function card(row) {
  const li=el('li'), a=link('',route(row),'a-link');
  a.dataset.id=row.key;
  if(row.model) a.dataset.model=row.model;
  a.setAttribute('aria-haspopup','dialog');
  const art=Boolean(imagePath(row.media))||row.origin==='profile';
  const title=el('span','a-caption'), arrow=el('i','','↗');
  arrow.setAttribute('aria-hidden','true');
  title.append(el('strong','',row.name),arrow);
  const top=el('span','a-status'), state=el('b','',badge(row));
  state.className=row.working?'a-active':'';
  top.append(state,el('span','',row.tag));
  if(art) {
    const frame=el('span','a-picture');
    if(row.origin==='profile') {
      frame.classList.add('a-diagram');
      frame.dataset.key=row.key;
      if(gridObserver) gridObserver.observe(frame);
      else disposers.push(diagram(frame,row,true));
    } else frame.append(picture(row,true));
    a.append(frame);
  } else {
    li.className='a-register';
    a.append(el('span','a-collection',row.subgroup||'Robot import'));
  }
  let sub;
  if(row.origin==='appliance') {
    li.classList.add('ap-record');
    sub=row.device.scope==='manual'?row.summary:row.device.controls.slice(0,2).join(' · ');
  } else if(row.origin==='model') sub=row.rec.dimensions||row.parent.name;
  else if(row.origin==='profile') sub=label(row.family)+' · '+(row.axes?row.axes+' axes':'Suction tool');
  else if(row.origin==='scene') {
    const n=row.tasks.length;
    sub=[art?row.subgroup:'',list(row.roles)[0],n?n+(n===1?' task':' tasks'):'No linked task'].filter(Boolean).join(' · ');
  } else if(row.origin==='route') sub='Custom files · '+row.id;
  else sub=row.templates?row.templates.length+' models':list(row.roles).slice(0,2).join(' · ');
  a.append(title,el('span','a-sub',sub),top);
  li.append(a);
  return li;
}
function inGroup(r,g) {
  if(g==='profiles') return r.origin==='profile';
  if(g==='scenes') return r.origin==='scene';
  return g==='all'||r.group===g;
}
function byStatus(r,v) {
  return v==='all'||(v==='working'?r.working:!r.working);
}
function search() {
  const {q,kind,view,group:g,source}=filters;
  const query=plain(q), terms=query.split(' '), tight=query.replaceAll(' ','');
  const task=q.trim(), exactTask=taskNames.has(task);
  const candidates=data.filter(r=>(source==='all'||source===r.sourceType)&&
    (exactTask?list(r.tasks).includes(task):
      terms.every(t=>r.hiddenText.includes(t))||(tight.length>=3&&r.tight.includes(tight))));
  const narrowed=candidates.filter(r=>inGroup(r,g)&&(kind==='all'||r.kind===kind));
  const results=narrowed.filter(r=>byStatus(r,view));
  if(query) {
    const score=r=>[r.name,r.id,...list(r.aliases)].some(k=>plain(k)===query)?0:
      plain(r.name).startsWith(query)?1:plain(r.name).includes(query)?2:3;
    results.sort((a,b)=>score(a)-score(b));
  }
  return {candidates,narrowed,results};
}
function pages() {
  const b=$('pages'), page=filters.page, count=Math.ceil(matches.length/size);
  b.replaceChildren();
  b.hidden=count<2;
  if(b.hidden) return;
  function pageLink(number,copy,alt) {
    const a=link(copy,route(null,{...filters,page:number}));
    a.setAttribute('aria-label',alt||'Page '+number);
    a.dataset.page=number;
    if(number===page) a.setAttribute('aria-current','page');
    b.append(a);
  }
  if(page>1) pageLink(page-1,'←','Previous page');
  let last=0;
  for(let n=1;n<=count;n++) {
    if(n!==1&&n!==count&&Math.abs(page-n)>1) continue;
    if(n>last+1) b.append(el('span','','…'));
    pageLink(n,n);
    last=n;
  }
  if(page<count) pageLink(page+1,'→','Next page');
}
function draw({candidates,narrowed}) {
  const {kind,source,q,group:g,page,view}=filters;
  $('find').value=q; $('family').value=source; $('group').value=g;
  const kinds=$('kinds'), modes=$('support');
  kinds.replaceChildren(); modes.replaceChildren();
  for(const [k,title] of Object.entries(types)) {
    const scope=k===kind?g:'all';
    const n=candidates.filter(r=>inGroup(r,scope)&&byStatus(r,view)&&(k==='all'||r.kind===k)).length;
    const a=link(title,variant({kind:k,group:scope}));
    a.dataset.kind=k;
    if(k===kind) a.setAttribute('aria-current','true');
    a.append(el('span','',n)); kinds.append(a);
  }
  for(const [v,name] of Object.entries(status)) {
    const a=link(name,variant({view:v}));
    a.dataset.view=v;
    if(v===view) a.setAttribute('aria-current','true');
    a.append(el('span','',narrowed.filter(r=>byStatus(r,v)).length)); modes.append(a);
  }
  const start=(page-1)*size, end=Math.min(start+size,matches.length);
  $('found').textContent=(matches.length?start+1+'–'+end+' of ':'')+matches.length+' entries';
  $('reset').hidden=!Object.keys(defaults).some(k=>k!=='page'&&filters[k]!==defaults[k]);
  const scope=view==='working'?
    'Each entry has a working example for the stated model or calculation. Task scenes may need separate files.':
    view==='catalogued'?'Source records, studies and import paths. Check the listed files and limits before use.':
    'Working marks an example you can run. Catalogued entries describe source records, previews or files you supply.';
  $('items').classList.toggle('ap-list',kind==='appliance');
  $('scope').textContent=kind==='appliance'?
    'Simulation previews. Product manuals describe selected controls. Family examples illustrate a controller design without identifying a specific product.':
    taskNames.has(q.trim())?
    'Showing records linked to this task ID. A match identifies a source association, without a rollout or success claim.':scope;
  gridObserver?.disconnect(); disposers.forEach(dispose=>dispose()); disposers=[];
  if('IntersectionObserver' in window) {
    gridObserver=new IntersectionObserver((items,watch)=>{
      for(const {target,isIntersecting} of items) {
        if(!isIntersecting||!target.isConnected||watch!==gridObserver) continue;
        watch.unobserve(target);
        disposers.push(diagram(target,records.get(target.dataset.key),true));
      }
    },{rootMargin:'180px 0px'});
  }
  const entries=matches.slice(start,end);
  $('items').replaceChildren(...entries.map(card));
  const note=$('message');
  note.hidden=Boolean(matches.length); note.replaceChildren();
  if(!matches.length) note.append('No assets match. ',link('Clear filters','#asset'));
  pages();
}

function attrs() {
  const dl=el('dl','a-attributes');
  function field(name,value) {
    if(value==null||value==='') return;
    const wrap=el('div'), dd=el('dd');
    dd.append(value);
    wrap.append(el('dt','',name),dd); dl.append(wrap);
  }
  return {dl,field};
}
function example(rec) {
  const part=el('div','a-recipe');
  if(!text(rec?.code)) return part;
  const bar=el('div','a-command'), pre=el('pre','a-code'), content=el('code','',rec.code);
  const copy=el('button','','Copy');
  copy.type='button';
  copy.setAttribute('aria-label','Copy Python example');
  copy.setAttribute('aria-live','polite');
  copy.onclick=async()=>{
    try {
      await navigator.clipboard.writeText(rec.code);
      copy.textContent='Copied';
    } catch {
      if(!content.isConnected) return;
      const selection=window.getSelection(), range=document.createRange();
      range.selectNodeContents(content);
      selection.removeAllRanges(); selection.addRange(range);
      copy.textContent='Selected for copy';
    }
    setTimeout(()=>{copy.textContent='Copy';},1900);
  };
  bar.append(el('h3','',rec.action||'Python example'),copy);
  pre.append(content);
  part.append(bar,pre);
  if(rec.result) part.append(el('p','a-outcome',rec.result));
  if(rec.requires) part.append(el('p','a-usage',rec.requires));
  return part;
}
function materials(items) {
  const refs={'Water':'water','Copper':'copper','Apple tissue':'apple','Green banana':'banana'};
  const wrap=el('span');
  items.forEach((t,i)=>{
    if(i) wrap.append(', ');
    wrap.append(Object.hasOwn(refs,t)?link(t,'materials.html#card/'+refs[t]):t);
  });
  return wrap;
}
function sourcesFor(r) {
  const d=section('Sources and credits');
  const p=el('p','',r.attribution);
  if(r.source) p.append(' ',link(r.source.includes('/WeichenFan/LeanSim/')?
    'Source code (repository access required)':'Source',r.source));
  if(r.license) p.append(' · ',link('Licence',r.license));
  if(r.conditions) p.append(' · ',link('Model conditions',r.conditions));
  d.append(p);
  if(r.origin==='feature'&&plates[r.id]) {
    const refs=el('p','a-files','Drawing references · ');
    list(plates[r.id].sources).forEach((path,i)=>{
      if(i) refs.append(' · ');
      const name=path.split('/').at(-1);
      const url=profiles&&/^[\w./-]+$/.test(path)&&!path.includes('..')?
        'https://github.com/WeichenFan/LeanSim/blob/'+profiles.revision+'/'+path:'';
      refs.append(url?link(name,url):name);
    });
    d.append(refs);
  }
  if(r.sources?.length) {
    const refs=el('ul','a-refs');
    for(const s of r.sources) {
      const li=el('li');
      li.append(link(label(s.id),s.url),' · '+s.page,el('small','',s.version));
      refs.append(li);
    }
    d.append(refs);
  }
  return d;
}
function robotInfo(r,left,right) {
  const display=el('div','a-profile');
  left.append(display);
  dialogCleanup=diagram(display,r);
  const {dl,field}=attrs();
  field('ID',el('code','',r.id));
  if(r.aliases.length) field('Also accepts',r.aliases.join(', '));
  field('Family',label(r.family));
  field('Axes',r.axes===0?'Pneumatic':r.axes===r.drive_axes?String(r.axes):r.axes+' coordinates · '+r.drive_axes+' rotary drives');
  field('Model',r.capabilities.join(' · '));
  if(r.level) field('Sheet '+r.level,profiles.levels[r.level]);
  const counts=Object.entries(r.source_counts).map(([k,n])=>n+' '+k).join(' · ');
  field(r.entry==='sheet'?'Sheet values':'Profile ranges',counts);
  field('Limits',r.limits);
  left.append(dl);
  if(r.entry==='sheet') left.append(el('p','a-usage','Counts include repeated values. Bounds count the endpoints of assumption ranges. Sheet levels describe documentation.'));
  if(r.notes) left.append(el('p','a-usage',r.notes));
  const specs=Object.entries(r.specs||{}).filter(([,q])=>Number.isFinite(q.value));
  if(specs.length) {
    const block=section('Parameters and units');
    const table=attrs();
    for(const [name,q] of specs) {
      const out=el('span','',q.value+' '+q.unit);
      const s=r.sources.find(source=>source.id===q.source);
      if(q.kind) out.append(' · '+q.kind);
      if(q.range?.length===2) out.append(' ('+q.range.join(' to ')+')');
      if(s) out.append(' · ',link(label(s.id),s.url));
      table.field(label(name),out);
    }
    block.append(table.dl);
    if(r.curves.length) block.append(el('p','','Sheet curves include '+r.curves.map(label).join(', ')+'.'));
    block.append(el('p','','Check the cited conditions before combining ratings.'));
    right.append(block);
  }
  if(r.subset) {
    const d=section('Two-axis drive example');
    d.append(example({code:r.subset.example,action:'Load the pitch pair',requires:r.subset.limits}));
    right.append(d);
  }
}
function taskList(r) {
  const wrap=el('div','a-tasks'), n=r.tasks.length;
  wrap.append(el('h3','',n?'Linked tasks · '+n:'Task links'));
  if(!n) {
    wrap.append(el('p','a-usage','This record has no matched task link.'));
    return wrap;
  }
  wrap.append(el('p','a-usage','Select a task to see related entries. A link records an association. It gives no success rate or physical measurement.'));
  const ul=el('ul');
  for(const name of r.tasks) {
    const li=el('li');
    li.append(link(name,jump({kind:'object',group:r.collection,q:name})));
    ul.append(li);
  }
  wrap.append(ul);
  return wrap;
}
function figures(r,left) {
  if(!imagePath(r.media)) return;
  const fig=el('figure','a-plate'), cap=el('figcaption');
  cap.textContent=text(r.caption)||(r.origin==='feature'?plates[r.id]?.limits:'')||
    (r.origin==='scene'?'Source illustration. Consult the scene record for the applicable conditions.':
     r.kind==='model'||r.kind==='template'||['slide','cube','drawer_birch'].includes(r.id)?
       'Model geometry with an illustrative finish.':
     r.kind==='robot'?'Frame from the recorded example.':'Image from the material study.');
  if(r.id==='libero') cap.append(' ',link('Image credits',root+'plates/LIBERO-credits.md'));
  fig.append(picture(r,false),cap); left.append(fig);
}
function modelControls(r,left) {
  const parent=r.parent||r;
  if(!parent.templates?.length) return;
  const selector=el('div','a-options');
  selector.setAttribute('role','group');
  selector.setAttribute('aria-label','Model');
  for(const key of [null,...parent.templates]) {
    const b=el('button','',key?label(key):'Overview');
    b.type='button';
    b.setAttribute('aria-pressed',String(key===(r.model||null)));
    b.onclick=()=>{
      const row=key?records.get('model/'+key):parent;
      if(row===current) return;
      selectRow(row);
      $('sheet').querySelector('.a-options [aria-pressed=true]')?.focus({preventScroll:true});
    };
    selector.append(b);
  }
  left.append(selector);
}
function info(r,left,right) {
  figures(r,left);
  modelControls(r,left);
  const {dl,field}=attrs();
  if(r.origin==='route') {
    field('Loader',el('code','',r.id));
    if(r.aliases?.length) field('Also accepts',r.aliases.join(', '));
    field('Files',r.availability);
  }
  if(r.origin==='scene') {
    field('Collection',r.subgroup);
    field('Record',r.availability);
    field('Scope',r.collection==='robodojo'?
      'One assembly. The number distinguishes variants within a family.':
      'A label across scene layouts. Geometry, pose and physical properties can vary.');
  }
  if(r.rec?.dimensions) field('Geometry',r.rec.dimensions);
  if(r.roles?.length) field('Use',r.roles.join(' · '));
  if(!atlas?.available&&r.materials?.length) field('Materials',materials(r.materials));
  field('Limits',r.limits);
  left.append(dl);
  if(r.origin==='scene') right.append(taskList(r));
}
function linksFor(r) {
  const nav=el('div','a-links');
  if(r.setup) nav.append(more(r.setup.startsWith('materials.')?'Material study':r.setup.startsWith('https:')?'Project':'Setup',r.setup));
  if(r.preview&&r.preview!==r.setup) nav.append(more('Watch example',r.preview));
  if(!atlas&&r.materials?.length&&!r.setup?.startsWith('materials.')) nav.append(more('Materials','materials.html'));
  if(r.origin==='feature') {
    if(r.templates) nav.append(more('All models in this family',jump({kind:'model',group:'models_'+r.id})));
    if(r.id==='robot_sheets'&&profiles) nav.append(more('Individual profiles',jump({kind:'robot',group:'profiles'})));
    if(groups.has(r.id)) nav.append(more('Collection records',jump({kind:'object',group:r.id})));
    for(const other of data.filter(a=>a.asset===r.id&&r.id!=='robot_sheets'&&r.id!=='robot_import')) {
      nav.append(more(other.origin==='route'?other.name:'Joint profile',route(other,defaults)));
    }
    if(r.id==='robot_import') nav.append(more('Import routes',jump({kind:'import'})));
  }
  if(r.origin==='route'||r.origin==='profile') {
    const parent=records.get(r.asset);
    if(parent) nav.append(more(parent.name,route(parent,defaults)));
    for(const id of list(r.related)) {
      const other=records.get('robot/'+id);
      if(other) nav.append(more(other.name,route(other,defaults)));
    }
    if(r.origin==='profile') for(const other of data) {
      if(other.origin==='route'&&other.related?.includes(r.id)) nav.append(more(other.name,route(other,defaults)));
    }
  }
  if(r.origin==='scene') {
    const collection=records.get(r.collection);
    if(collection) nav.append(more(collection.name,route(collection,defaults)));
    nav.append(more('All '+r.subgroup+' objects',jump({kind:'object',group:r.collection})));
  }
  if(r.origin==='appliance') {
    nav.append(more('All appliance previews',jump({kind:'appliance'})));
    const other=data.filter(a=>a.origin==='appliance'&&a.family===r.family&&a.key!==r.key);
    for(const a of other) nav.append(more(a.name,route(a,defaults)));
  }
  return nav;
}
function show(row) {
  const pos=matches.indexOf(row), changing=Boolean(current)&&current!==row;
  dialogCleanup?.(); dialogCleanup=null;
  const left=el('div','a-left'), body=el('div','a-body'), head=el('div','a-record-head');
  const mast=el('div','a-mast'), title=el('h2','',row.origin==='appliance'?row.name.split(' · ')[0]:row.name);
  mast.append(el('b','',badge(row)),' · ',row.subgroup||row.tag);
  if(row.availability!==row.tag&&row.origin!=='route') mast.append(' · ',row.availability);
  title.id='record-title';
  head.append(mast,title,el('p','a-summary',row.summary));
  const appliance=row.origin==='appliance';
  if(appliance) dialogCleanup=devices.detail(row,left,body);
  if(row.rec?.code) body.append(example(row.rec));
  if(atlas) atlas.assetMaterials(body,row);
  else body.append(el('p','a-usage','Material links could not load. '),more('Browse materials','materials.html'));
  if(row.origin==='profile') robotInfo(row,left,body);
  else if(!appliance) info(row,left,body);
  if(appliance) body.append(devices.documentation(row),linksFor(row));
  else body.append(linksFor(row),sourcesFor(row));
  $('where').textContent=(pos+1)+' / '+matches.length;
  $('previous').disabled=$('next').disabled=matches.length<2;
  $('sheet').replaceChildren(head,left,body);
  if(!reader.open) reader.showModal();
  if(changing&&document.activeElement===document.body) $('dismiss').focus({preventScroll:true});
  reader.scrollTop=0;
  current=row;
}

function parseLocation() {
  const raw=location.hash, cut=raw.indexOf('?');
  const path=cut<0?raw:raw.slice(0,cut), params=new URLSearchParams(cut<0?'':raw.slice(cut+1));
  const state={...defaults}, kind=params.get('kind'), source=params.get('source');
  if(Object.hasOwn(types,kind)) state.kind=kind;
  if(Object.hasOwn(status,params.get('view'))) state.view=params.get('view');
  if(sources.includes(source)) state.source=source;
  const group=params.get('group');
  if(groups.has(group)||group==='profiles'||group==='scenes') state.group=group;
  state.q=(params.get('q')||'').slice(0,160);
  const page=Number(params.get('page'));
  if(Number.isSafeInteger(page)&&page>0) state.page=page;
  let row=null;
  const requested=path.startsWith('#asset/');
  if(requested) {
    const id=path.slice(7);
    row=records.get(id);
    if(!row&&id.startsWith('robot/')&&Object.hasOwn(profiles?.aliases||{},id.slice(6)))
      row=records.get('robot/'+profiles.aliases[id.slice(6)]);
    const model=params.get('model');
    if(model) row=row?.templates?.includes(model)?records.get('model/'+model):null;
  }
  return {state,row,unknown:requested&&!row};
}
function restore() {
  const prior=current;
  dialogCleanup?.(); dialogCleanup=null;
  reader.close(); current=null;
  const cards=[...$('items').querySelectorAll('.a-link')];
  const focus=trigger?.isConnected?trigger:
    cards.find(a=>a.dataset.id===trigger?.dataset.id)||cards.find(a=>a.dataset.id===prior?.key);
  trigger=null;
  (focus||$('find')).focus({preventScroll:true});
  if(focus&&(focus.getBoundingClientRect().bottom<0||focus.getBoundingClientRect().top>innerHeight))
    focus.scrollIntoView({block:'center'});
}
function navigate() {
  const {row,state,unknown}=parseLocation();
  filters=state;
  let found=search();
  if(row&&!found.results.includes(row)) {
    filters={...defaults}; found=search();
  }
  matches=found.results;
  filters.page=row?1+Math.floor(matches.indexOf(row)/size):Math.min(filters.page,Math.max(1,Math.ceil(matches.length/size)));
  const key=route();
  if(shown!==key||unknown) {draw(found);shown=key;}
  if(row) {show(row);return;}
  if(reader.open) restore();
  if(unknown) {
    shown='';
    $('message').hidden=false;
    $('message').replaceChildren('Unknown asset or model. ',link('Browse all','#asset'));
    $('message').scrollIntoView({block:'nearest'});
  }
}
function selectRow(row) {
  const reset=!matches.includes(row);
  const state=reset?defaults:filters;
  history.replaceState(history.state,'',route(row,state));
  navigate();
}
function step(n) {
  if(!current||matches.length<2) return;
  selectRow(matches[(matches.indexOf(current)+n+matches.length)%matches.length]);
}
function close() {
  if(history.state?.assetDialog) history.back();
  else {history.replaceState(null,'',route());navigate();}
}
function click(e) {
  const a=e.target.closest('a[href^="#asset"]');
  if(!a||e.defaultPrevented||e.button||e.metaKey||e.ctrlKey||e.shiftKey||e.altKey) return;
  e.preventDefault();
  const modal=a.hash.startsWith('#asset/');
  if(modal&&!reader.open) trigger=a;
  if(a.hash!==location.hash) {
    if(modal&&reader.open) history.replaceState(history.state,'',a.href);
    else history.pushState(modal?{assetDialog:true}:null,'',a.href);
  }
  const inReader=reader.open, heading=a.closest('#overview');
  navigate();
  if(modal&&reader.open) {
    if(inReader) $('dismiss').focus({preventScroll:true});
    return;
  }
  const target=a.dataset.kind?$('kinds').querySelector('[aria-current]'):
    a.dataset.view?$('support').querySelector('[aria-current]'):
    a.dataset.page?$('items').querySelector('.a-link'):$('find');
  target?.focus({preventScroll:true});
  if(inReader||heading||a.dataset.page||a.id==='reset') {
    (a.dataset.page?$('views'):$('collection')).scrollIntoView({block:'start'});
  }
}
function change() {
  const state={...filters,page:1,q:$('find').value,source:$('family').value,group:$('group').value};
  if(state.group!==filters.group&&state.group!=='all') {
    state.kind=state.group==='profiles'?'robot':state.group==='scenes'?'object':
      ({'Model families':'model','Robot profiles':'robot','Task collections':'object','Appliance previews':'appliance'})[groups.get(state.group).bucket];
  }
  history.replaceState(null,'',route(null,state));
  navigate();
}
async function start() {
  const [catalog,examples,models,refs,bundle,objects,appliances]=await Promise.all([
    ...['catalog.json','recipes.json','models.json','plates/plates.json'].map(get),
    get('bundle/robots.json').catch(()=>null),get('objects.json').catch(()=>null),
    get('appliances.json').catch(()=>null)
  ]);
  atlas=await linksReady;
  devices=await devicesReady;
  plates=refs;
  baseRows(catalog,examples,models);
  resetSection(()=>robotRows(bundle),'Robot profiles could not load.');
  resetSection(()=>{
    const rows=devices.entries(appliances);
    types.appliance='Appliances';
    for(const row of rows) register({...row,
      group:group('appliance_'+row.device.scope,row.tag,'Appliance previews')});
  },'Appliance previews could not load.');
  resetSection(()=>objectRows(objects),'Scene records could not load.');
  for(const row of data) for(const task of list(row.tasks)) taskNames.add(task);
  overview();
  $('find').oninput=e=>{if(!e.isComposing) change();};
  $('find').oncompositionend=change;
  $('family').onchange=change;
  $('group').onchange=change;
  $('dismiss').onclick=close;
  $('previous').onclick=()=>step(-1);
  $('next').onclick=()=>step(1);
  reader.oncancel=e=>{e.preventDefault();close();};
  reader.onclick=e=>{if(e.target===reader) close();};
  reader.onkeydown=e=>{
    if(e.altKey||e.ctrlKey||e.metaKey||e.shiftKey||e.defaultPrevented||
      e.target.closest('input,textarea,select,[contenteditable],.a-profile,pre')) return;
    if(e.key==='ArrowLeft'||e.key==='ArrowRight') {e.preventDefault();step(e.key==='ArrowLeft'?-1:1);}
  };
  document.addEventListener('click',click);
  window.addEventListener('hashchange',navigate);
  document.querySelector('.m-filters').hidden=false;
  $('views').hidden=false;
  navigate();
  if(location.hash.startsWith('#asset?')||location.hash==='#collection') $('collection').scrollIntoView();
}
start().catch(()=>{
  $('message').hidden=false;
  $('message').replaceChildren('The catalogue could not load. ',link('Read the tabletop guide','guide.html#tabletop'));
});
