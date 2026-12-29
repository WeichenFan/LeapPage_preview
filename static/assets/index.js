// Asset links include the current filters so a shared example opens in context.
const $ = id => document.getElementById(id);
const root = 'static/assets/';
const titles = {all:'All', robot:'Robots', object:'Objects', template:'Builders', collection:'Collections', import:'Import'};
const noun = {robot:'Robot', object:'Object', template:'Builder', collection:'Collection', import:'Import'};
const first = ['panda','drawer_birch','containers','g1','apple_ct','controls','textiles','mechanisms',
  'cube','banana_nendran','vessel','libero','stacking','fasteners','fixtures','hardwood','contents','surfaces',
  'solids','slide','droid','x5','robot_sheets','libero_pro','robodojo','robolab','robot_import','object_import'];
const bundled = r => r.availability === 'Included' ? 'bundled' :
  (r.availability === 'Study preview' || r.id==='g1') ? 'study' : 'local';
const label = s => s.replaceAll('_',' ').replace(/^./, c => c.toUpperCase());
const plain = s => s.toLowerCase().replace(/[-_]/g,' ').trim();
const dialog = $('reader');
const el = (tag, cls, text) => {
  const e = document.createElement(tag);
  if (cls) e.className = cls;
  if (text != null) e.textContent = text;
  return e;
};
function link(name, href, cls) {
  const a = el('a',cls,name);
  a.href = href;
  return a;
}
function more(name, href) {
  const l = link(name+' ', href);
  const mark = el('i','', '↗');
  mark.setAttribute('aria-hidden','true');
  l.append(mark);
  return l;
}
let index, recipes, models, plates, matches = [], current, trigger, previousFilters;
let options = {kind:'all', source:'all', q:''};
function route(id, model, filters = options) {
  const query = new URLSearchParams();
  if (model) query.set('model',model);
  if (filters.kind !== 'all') query.set('kind',filters.kind);
  if (filters.source !== 'all') query.set('source',filters.source);
  if (filters.q) query.set('q',filters.q);
  const params = query.toString();
  return '#asset' + (id ? '/'+id : '') + (params ? '?' + params : '');
}
function poster(row, model, small) {
  const i = el('img');
  const plate = plates[row.id];
  const img = model ? root+'models/'+model+'.webp' :
    plate ? root+'plates/'+plate.file : row.media;
  i.alt = small ? '' : model ? label(model)+' · model geometry' : plate?.alt || row.name;
  i.loading = small ? 'lazy' : 'eager';
  i.decoding = 'async';
  i.addEventListener('error', () => {
    i.replaceWith(el('span','a-unavailable','Preview unavailable'));
  }, {once:true});
  i.src = img;
  return i;
}
function draw() {
  const {kind, q, source} = options;
  $('find').value = q; $('family').value = source;
  const terms = plain(q).split(/\s+/);
  const possible = index.filter(r =>
    (source==='all' || bundled(r)===source) && terms.every(t=>r.words.includes(t)));
  const group = k => k==='all' ? possible : possible.filter(r=>r.kind===k);
  const kinds = $('kinds');
  kinds.replaceChildren();
  for (const [k,name] of Object.entries(titles)) {
    const a = link(name,route(null,null,{...options,kind:k}));
    a.dataset.kind = k;
    a.append(el('span','',group(k).length));
    if (kind===k) a.setAttribute('aria-current','true');
    kinds.append(a);
  }
  matches = group(kind);
  const count = matches.reduce((n,r)=>n+(r.templates?.length||0),0);
  $('found').textContent = matches.length+' of '+index.length;
  $('scope').textContent = count ?
    'Open a builder to inspect its parts. '+count+' individual models in this selection.' :
    'Open an entry for its setup, limits and an example.';
  const items = $('items');
  items.replaceChildren();
  for (const r of matches) {
    const item = el('li');
    const a = link('',route(r.id),'a-link');
    a.setAttribute('aria-haspopup','dialog');
    a.dataset.id = r.id;
    const picture = el('span','a-picture');
    picture.append(poster(r, null, true));
    const caption = el('span','a-caption');
    const arrow=el('i','','↗');
    arrow.setAttribute('aria-hidden','true');
    caption.append(el('strong','',r.name),arrow);
    const suffix = r.templates ? r.templates.length+' models' : r.roles.slice(0,2).join(' · ');
    a.append(picture, caption, el('span','a-sub',suffix));
    item.append(a);
    items.append(item);
  }
  const note = $('message');
  note.hidden = !!matches.length;
  note.replaceChildren();
  if (!matches.length) note.append('No assets match. ',link('Clear filters','#asset'));
}
function show(row, model) {
  const pos = matches.indexOf(row);
  const plate = plates[row.id], rec = model ? models[model] : recipes[row.id];
  const left = el('div'), right = el('div'), fig = el('figure','a-plate');
  const cap = el('figcaption');
  cap.textContent = plate?.limits ||
    (row.kind==='template' || ['slide','cube','drawer_birch'].includes(row.id)
      ? 'Model geometry with an illustrative finish.' :
    row.kind==='robot' ? 'Frame from the recorded example.' : 'Image from the material study.');
  if (row.id==='libero') cap.append(' ',link('Image credits',root+'plates/LIBERO-credits.md'));
  fig.append(poster(row,model,false),cap);
  left.append(fig);
  if (row.templates) {
    const group = el('div','a-options');
    group.setAttribute('role','group');
    group.setAttribute('aria-label','Model');
    for (const key of [null,...row.templates]) {
      const b = el('button','',key ? label(key) : 'Overview');
      b.type='button';
      b.setAttribute('aria-pressed', String(key===model));
      b.onclick = () => {
        if (key===model) return;
        history.replaceState(history.state,'',route(row.id,key));
        show(row,key);
        $('sheet').querySelector('[aria-pressed=true]').focus({preventScroll:true});
      };
      group.append(b);
    }
    left.append(group);
  }
  const attrs = el('dl','a-attributes');
  const attr = (name, value) => {
    const div = el('div'), dd = el('dd');
    dd.append(value);
    div.append(el('dt','',name),dd); attrs.append(div);
  };
  if (rec.dimensions) attr('Geometry',rec.dimensions);
  attr('Use',row.roles.join(' · '));
  if (row.materials.length) {
    const ref = {'Water':'materials.html#card/water','Copper':'materials.html#card/copper','Apple tissue':'materials.html#card/apple','Green banana':'materials.html#card/banana'};
    const names=el('span');
    row.materials.forEach((name,i)=>{
      if (i) names.append(', ');
      const tag=ref[name];
      if (tag) {
        const jump=link(name,tag);
        jump.style.textDecoration='underline';
        jump.style.textUnderlineOffset='.2em';
        names.append(jump);
      } else names.append(name);
    });
    attr('Materials',names);
  }
  attr('Limits',row.limits);
  left.append(attrs);
  const mast = el('div','a-mast');
  mast.append(el('b','',noun[row.kind]),' · ',row.availability);
  const title = el('h2','',model ? label(model) : row.name);
  title.id = 'record-title';
  const head = el('div','a-command'), code = el('pre','a-code');
  const content = el('code','',rec.code);
  code.append(content);
  const copy = el('button','','Copy');
  copy.type='button';
  copy.setAttribute('aria-label','Copy Python example');
  copy.setAttribute('aria-live','polite');
  copy.onclick = async () => {
    try {
      await navigator.clipboard.writeText(rec.code);
      copy.textContent='Copied';
    } catch {
      const selection=window.getSelection();
      selection.removeAllRanges();
      const range = document.createRange();
      range.selectNodeContents(content); selection.addRange(range);
      copy.textContent='Selected for copy';
    }
    window.setTimeout(()=> {copy.textContent='Copy';},2000);
  };
  head.append(el('h3','',rec.action),copy);
  const links = el('div','a-links');
  links.append(more(row.setup.startsWith('materials.') ? 'Material study' :
    row.setup.startsWith('https:') ? 'Project' : 'Setup',row.setup));
  if (row.preview && row.preview!==row.setup) links.append(more('Watch example',row.preview));
  if (row.materials.length && !row.setup.startsWith('materials.')) links.append(more('Materials','materials.html'));
  const provenance = el('details','a-note');
  const attribution=el('p','',row.attribution);
  attribution.append(' ',link(row.source.includes('/WeichenFan/LeanSim/')?'Source code (repository access required)':'Source',row.source));
  if (row.license) attribution.append(' · ',link('License',row.license));
  provenance.append(el('summary','','Sources and credits'),attribution);
  if (plate) provenance.append(el('p','',plate.sources.join(' · ')));
  right.append(mast,title,el('p','a-summary',row.summary),head,code,
    el('p','a-outcome',rec.result),el('p','a-usage',rec.requires),links,provenance);
  $('where').textContent=(pos+1)+' / '+matches.length;
  $('previous').disabled=$('next').disabled=matches.length<=1;
  $('sheet').replaceChildren(left,right);
  if (!dialog.open) dialog.showModal();
  if (current!==row) dialog.scrollTop = 0;
  current=row;
}
function close() {
  if (history.state?.assetDialog) history.back();
  else {history.replaceState(null,'',route()); navigate();}
}
function step(n) {
  if (!current || matches.length<2) return;
  const r=matches[(matches.indexOf(current)+n+matches.length)%matches.length];
  history.replaceState(history.state,'',route(r.id));
  show(r,null);
}
function navigate() {
  const [path,search] = location.hash.split('?');
  const params = new URLSearchParams(search);
  options = {kind: Object.hasOwn(titles,params.get('kind')) ? params.get('kind') : 'all',
    source:['local','bundled','study'].includes(params.get('source')) ? params.get('source') : 'all',
    q:(params.get('q')||'').slice(0,100)};
  const row = path.startsWith('#asset/') && index.find(r=>path==='#asset/'+r.id);
  if(previousFilters !== route() || ($('message').textContent.startsWith('Unknown asset'))) {
    draw();previousFilters=route();
  }
  if (row) {
    if (!matches.includes(row)) {
      options = {kind:'all',source:'all',q:''}; draw();previousFilters=route();
    }
    const model = row.templates?.includes(params.get('model')) ? params.get('model') : null;
    if (route(row.id,model)!==location.hash) history.replaceState(history.state,'',route(row.id,model));
    show(row,model);
    return;
  }
  if (dialog.open) {
    dialog.close();
    const restore = trigger?.isConnected ? trigger : $('items').querySelector('[data-id="'+current.id+'"]');
    current=null;trigger=null;
    restore?.focus({preventScroll:true});
    if (restore && (restore.getBoundingClientRect().bottom<0 || restore.getBoundingClientRect().top>innerHeight))
      restore.scrollIntoView({block:'center'});
  }
  if (path.startsWith('#asset/')) {
    $('message').hidden=false;
    $('message').replaceChildren('Unknown asset. ',link('Browse all','#asset'));
  }
}
async function start() {
  const get = async file => {
    const response=await fetch(root+file);
    if (!response.ok) throw Error('Missing catalogue file');
    return response.json();
  };
  const [rows,examples,parts,drawings]=await Promise.all(
    ['catalog.json','recipes.json','models.json','plates/plates.json'].map(get));
  recipes=examples; models=parts; plates=drawings;
  index=rows.map(r=>({...r, words:plain([r.id,r.name,r.summary,r.kind,...r.roles,...r.materials,
    ...(r.templates||[]), r.attribution,r.availability].join(' '))})).sort((a,b)=>first.indexOf(a.id)-first.indexOf(b.id));
  function change() {
    history.replaceState(null,'',route(null,null,{...options,q:$('find').value,source:$('family').value}));
    navigate();
  }
  $('find').oninput=change;
  $('family').onchange=change;
  $('dismiss').onclick=close;
  $('previous').onclick=()=>step(-1);
  $('next').onclick=()=>step(1);
  dialog.oncancel=e=> {e.preventDefault();close();};
  dialog.onclick=e=> {if(e.target===dialog) close();};
  dialog.onkeydown=e=> {
    if(e.altKey||e.ctrlKey||e.metaKey||e.shiftKey) return;
    if(e.key==='ArrowLeft'||e.key==='ArrowRight'){e.preventDefault();step(e.key==='ArrowLeft'?-1:1);}
  };
  document.addEventListener('click',e=>{
    const a=e.target.closest('a[href^="#asset"]');
    if (!a || e.defaultPrevented || e.button || e.metaKey || e.ctrlKey || e.shiftKey || e.altKey) return;
    e.preventDefault();
    const card=a.hash.startsWith('#asset/');
    if (card) trigger=a;
    if (a.hash!==location.hash) history.pushState(card ? {assetDialog:true} : null,'',a.href);
    navigate();
    if (!card) {
      if (a.dataset.kind) $('kinds').querySelector('[aria-current]').focus({preventScroll:true});
      else $('find').focus({preventScroll:true});
    }
  });
  window.addEventListener('hashchange',navigate);
  document.querySelector('.m-filters').hidden=false;
  navigate();
  if(location.hash.startsWith('#asset?')) $('collection').scrollIntoView();
}
start().catch(()=>{
  $('message').hidden=false;
  $('message').replaceChildren('The catalogue could not load. ',link('Read the tabletop guide','guide.html#tabletop'));
});
