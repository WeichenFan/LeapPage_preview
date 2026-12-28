const $ = id => document.getElementById(id);
const reader = $('reader'), list = $('items'), search = $('find'), family = $('family');
const names = {card:'Cards', model:'Models', curve:'Curves', study:'Studies', finish:'Finishes'};
const descriptions = {
  card:'Card values apply under the cited conditions. Asset links identify nominal mass inputs only.',
  model:'Each model needs its own inputs. The three object-specific entries describe mass assumptions.',
  curve:'Check each series for its usable range. Held branches remain visible for source review.',
  study:'These specimens belong to individual experiments. Their measurements stay specific to each test.',
  finish:'These rendering fallbacks describe appearance only. They supply no physical properties.'
};
const fields = {
  rho_kg_m3:'Density', E_Pa:'Young’s modulus', nu:'Poisson’s ratio', yield_Pa:'Yield stress',
  strength_Pa:'Strength', KIC_Pa_sqrt_m:'Fracture toughness', Gc_J_m2:'Fracture energy',
  mu:'Friction coefficient', k_W_mK:'Thermal conductivity', cp_J_kgK:'Specific heat',
  melt_K:'Melting point', soften_K:'Softening point', alpha_1_K:'Thermal expansion',
  emissivity:'Emissivity', water_fraction:'Water fraction', sheet_kg_m2:'Mass per area',
  compression_modulus_Pa:'Compression modulus', hardness_MPa:'Hardness',
  reduced_modulus_GPa:'Reduced modulus', n_D:'Refractive index nᴅ', Abbe_number:'Abbe number',
  min_C:'Minimum temperature', max_C:'Maximum temperature', mass_fraction:'Glycerol mass fraction',
  unit:'Viscosity unit', wavelength_min_nm:'Minimum wavelength', wavelength_max_nm:'Maximum wavelength',
  transfer_targets:'Transfer targets', trials:'Trials', frequencies:'Frequency points'
};
const extras = {
  hardness_MPa:'MPa', reduced_modulus_GPa:'GPa', wavelength_min_nm:'nm', wavelength_max_nm:'nm',
  min_C:'°C', max_C:'°C'
};
const uses = {
  bind:'Scene binding', solid_beads:'Solid beads', cloth_request:'Cloth mass', liquid_request:'Liquid mass'
};
const pages = {
  abrasion:'Brick wear', acoustic:'Sound absorption', argon:'Argon pressure', bendingmodes:'Resonance under heat',
  ceramics:'Ceramic strength', chrysoberyl:'Crystal heat capacity', dielectric:'Dielectric response',
  elastomer:'Stress relaxation', erasure:'Erasing a mark', fragments:'Graphite fragments',
  freezing:'Ice growth', glass:'Glass dispersion', granite:'Waves in granite', graphite:'Pencil wear',
  impact:'Ball impact', lead:'Pencil lead fracture', liquid:'Liquid argon', memory:'Relaxation forecasts',
  monel:'Rod expansion', pushing:'Pushing on four surfaces', retention:'Soil water retention',
  rheology:'Shear stress', rocking:'Rocking blocks', sapphire:'Heat storage', spectra:'Polymer spectra',
  steel:'Steel indentation', stiffness:'Steel stiffness', thermal:'Heat across a temperature range',
  transfer:'Expansion on a second rod', viscosity:'Mixture viscosity', wetting:'Water on filter paper',
  wires:'Wire resistance', writing:'Ink and graphite'
};
const formats = new Intl.NumberFormat('en', {maximumSignificantDigits:6});
const number = value => typeof value === 'number' ? formats.format(value) : String(value);
const clean = s => s.normalize('NFKD').toLowerCase().replace(/[\u0300-\u036f]/g,'').replace(/[^a-z0-9]+/g,' ').trim();
const human = s => s.replaceAll('_',' ').replace(/^./, ch => ch.toUpperCase());
const field = key => fields[key] || human(key);
const route = row => '#' + row.id.replaceAll(':','/');
const familyRoute = (kind, value) => value ? '#family/' + (kind === 'card' ? '' : kind + '/') + value : '#' + kind;
const has = (obj,key) => Object.prototype.hasOwnProperty.call(obj,key);
const baseTitle = document.title;
const byRoute = new Map(), index = new Map(), families = new Map();
let source, shown = [], current = 'card', selected = null;

function el(tag, value, cls) {
  const node = document.createElement(tag);
  if (value !== undefined) node.textContent = value;
  if (cls) node.className = cls;
  return node;
}
function link(text, href, cls) {
  const a = el('a', text, cls);
  a.href = href;
  return a;
}
function external(href) {
  try {
    const url = new URL(href);
    if (['https:','http:'].includes(url.protocol) && !url.username && !url.password) return url;
  } catch { /* Skip malformed references. */ }
  return null;
}
function specimen(row, detail = false) {
  const view = el('span', undefined, 'm-specimen');
  const image = el('img');
  image.alt = detail ? 'Rendered illustration of ' + row.name : '';
  image.loading = detail ? 'eager' : 'lazy';
  image.decoding = 'async';
  image.addEventListener('error', () => {
    view.replaceChildren(el('span','Illustration unavailable','m-missing'));
  }, {once:true});
  image.src = 'static/matter/specimens/' + row.key + '.webp';
  view.append(image);
  return view;
}
function paint(row) {
  const swatch = el('span', undefined, 'm-paint');
  swatch.setAttribute('aria-hidden','true');
  if (/^#[a-f0-9]{6}$/i.test(row.color)) swatch.style.backgroundColor = row.color;
  else swatch.classList.add('empty');
  return swatch;
}
function tile(row) {
  const item = el('li'), a = link('', route(row), 'm-tile');
  const physical = row.kind === 'card';
  if (physical) a.append(specimen(row));
  if (row.kind === 'finish') a.append(paint(row));
  const label = el('span', human(row.family), 'm-meta');
  const marker = el('i', physical ? String(index.get(row).position).padStart(3,'0') : '↗');
  marker.setAttribute('aria-hidden','true');
  label.append(marker);
  a.append(label, el('h3',row.name));
  if (physical) {
    const density = el('p',number(row.properties.rho_kg_m3) + ' kg/m³');
    density.prepend(el('span','Density ','unseen'));
    a.append(density);
  } else {
    a.append(el('p',row.summary));
  }
  item.append(a);
  return item;
}

function filter() {
  const tokens = clean(search.value).split(' ');
  shown = source.items.filter(row => row.kind === current && (!family.value || row.family === family.value)
    && tokens.every(t => index.get(row).text.includes(t)));
  list.classList.toggle('m-list',current !== 'card');
  list.replaceChildren(...shown.map(tile));
  $('found').textContent = shown.length + ' of ' + source.counts[current];
  $('message').hidden = !!shown.length;
  if (!shown.length) {
    const clear = el('button','Clear filters');
    clear.type = 'button';
    clear.onclick = () => { family.value = search.value = ''; updateFilter(); search.focus(); };
    $('message').replaceChildren(el('p','No matches in this collection.'),clear);
  }
}
function filterRoute() {
  return familyRoute(current, family.value) + (search.value ? '?q=' + encodeURIComponent(search.value) : '');
}
function updateFilter() {
  history.replaceState(null,'', filterRoute());
  filter();
}
function collection(kind, group = '', query = '') {
  current = kind;
  const familyNames = families.get(kind);
  const all = new Option('All families','');
  family.replaceChildren(all,...familyNames.map(f => new Option(human(f),f)));
  family.value = familyNames.includes(group) ? group : '';
  family.disabled = familyNames.length < 2;
  search.value = query.slice(0,100);
  $('scope').textContent = descriptions[kind];
  for (const a of $('kinds').children) {
    if (a.hash === '#' + kind) a.setAttribute('aria-current','page');
    else a.removeAttribute('aria-current');
  }
  document.title = baseTitle;
  filter();
}

function section(parent, name) {
  const box = el('section',undefined,'m-detail');
  box.append(el('h3',name));
  parent.append(box);
  return box;
}
function pair(dl, label, value, unit, held = false) {
  const line = el('div'), dt = el('dt',label), dd = el('dd',number(value));
  if (typeof value === 'number') dd.title = String(value);
  if (unit && unit !== '1') dd.append(el('span',' ' + unit,'m-unit'));
  if (held) dd.className = 'm-held';
  line.append(dt,dd);
  dl.append(line);
}
function properties(parent,row) {
  const keys = Object.keys(row.properties);
  if (!keys.length) return;
  const box = section(parent, row.kind === 'card' ? 'Physical properties' : 'Record details');
  const dl = el('dl');
  for (const k of keys) {
    let value = row.properties[k], title = field(k);
    if (k === 'enabled' && row.id.startsWith('curve:glass:')) {
      title = 'Dispersion fit';
      value = value ? 'Available' : 'Lookup only';
    }
    if (k === 'enabled' && row.id.startsWith('curve:graphite:')) title = 'Usable wear paths';
    pair(dl, title, value, source.units[k] || extras[k]);
  }
  box.append(dl);
  if (row.kind === 'card') {
    box.append(el('p','Values are shown to six significant digits at most. Check grade, temperature and test conditions in the sources.','m-legend'));
  }
}
function series(parent,row) {
  if (!row.series?.length) return;
  const box = section(parent, row.kind === 'card' ? 'Temperature data' : 'Series');
  const dl = el('dl');
  for (const s of row.series) {
    if (s.range_K) {
      const [lo,hi] = s.range_K, [left,right] = s.closed || [true,true];
      const interval = (left ? '[' : '(') + lo + ', ' + hi + (right ? ']' : ')') + ' K';
      const title = row.kind === 'card' ? field(s.id) : s.id;
      pair(dl,title, s.enabled ? interval : 'Held', '', !s.enabled);
      const detail = s.points ? s.points + ' data points' :
        [human(s.property),s.unit,human(s.status)].join(' · ');
      dl.lastChild.firstChild.append(el('br'),el('small',detail));
    } else {
      pair(dl,human(s.id),s.enabled ? 'From ' + human(s.from) : 'Reference');
      dl.lastChild.firstChild.append(el('br'),el('small',human(s.property) + (s.unit === '1' ? '' : ' · ' + s.unit)));
    }
  }
  box.append(dl);
  if (row.series.some(s => s.range_K)) box.append(el('p','Brackets include a limit. Parentheses exclude it.','m-legend'));
}
function connections(parent,row) {
  if (row.uses?.length) {
    const box = section(parent,'Use in a scene');
    for (const use of row.uses) {
      const text = el('p',undefined,'m-explain');
      text.append(el('strong',uses[use]),source.uses[use]);
      box.append(text);
    }
  }
  if (row.assets.length) {
    const box = section(parent,'Sample assets');
    box.append(el('p',row.assets.map(human).join(' · '),'m-explain'),
               el('p','These assignments supply nominal mass inputs.','m-legend'));
  }
  const related = row.pages.filter(p => /^[a-z0-9_-]+\.html$/.test(p));
  if (row.kind === 'card') related.push('guide.html#materials');
  if (related.length) {
    const box = section(parent,'Explore'), links = el('ul',undefined,'m-links');
    for (const page of related) {
      const key = page.split('.')[0];
      const name = key === 'guide' ? 'Materials guide' : pages[key] || human(key);
      const item = el('li'), a = link(name,page);
      a.append(el('span','↗'));
      item.append(a); links.append(item);
    }
    box.append(links);
  }
}
function references(parent,row) {
  const links = el('ol',undefined,'m-links');
  for (const [i,href] of (row.references || []).entries()) {
    const url = external(href);
    if (!url) continue;
    const label = url.hostname === 'doi.org' ? 'DOI ' + url.pathname.slice(1) : url.hostname.replace(/^www\./,'');
    const a = link(String(i+1).padStart(2,'0') + '  ' + label,url.href);
    a.target = '_blank';
    a.rel = 'noopener noreferrer';
    a.append(el('span','↗'));
    const item = el('li');
    item.append(a);
    if (row.citations?.[i]) item.append(el('small',row.citations[i].map(field).join(' · ')));
    links.append(item);
  }
  if (links.childElementCount) section(parent,'Sources').append(links);
  const info = el('p',undefined,'m-source');
  info.append(el('span',row.kind === 'card' ? 'Card revision ' + row.revision + ' · ' : 'Source · '),el('code',row.source));
  parent.append(info);
}

function openRecord(row) {
  if (!shown.includes(row)) collection(row.kind);
  selected = row;
  const position = shown.indexOf(row);
  const overview = el('div'), details = el('div');
  const title = el('h2',row.name);
  title.id = 'record-title';
  const category = link(human(row.family) + ' ↗',familyRoute(row.kind,row.family),'m-tag');
  category.setAttribute('aria-label','Browse ' + human(row.family) + ' ' + names[row.kind].toLowerCase());
  overview.append(category,title,el('p',row.key,'m-key'),el('p',row.summary,'m-abstract'));
  if (row.kind === 'card') {
    const view = el('figure',undefined,'m-display');
    view.append(specimen(row,true),el('figcaption','Illustrative render. Refer to the card for physical inputs and test conditions.','m-legend'));
    overview.append(view);
  } else if (row.kind === 'finish') {
    overview.append(paint(row));
  }
  if (row.note) overview.append(el('p',row.note,'m-abstract'));
  properties(details,row);
  series(details,row);
  connections(details,row);
  references(details,row);
  $('sheet').replaceChildren(overview,details);
  $('where').textContent = (position + 1) + ' of ' + shown.length;
  $('previous').disabled = position === 0;
  $('next').disabled = position === shown.length - 1;
  document.title = row.name + ' · ' + baseTitle;
  if (!reader.open) reader.showModal();
  else if (document.activeElement?.disabled) $('dismiss').focus();
  reader.scrollTop = 0;
}
function step(amount) {
  const other = shown[shown.indexOf(selected) + amount];
  if (!other) return;
  history.replaceState(history.state,'',route(other));
  openRecord(other);
}
function closeRecord() {
  selected = null;
  if (reader.open) reader.close();
  document.title = baseTitle;
}
function dismiss() {
  if (history.state?.materialOverlay) {
    history.back();
  } else {
    const anchor = route(selected);
    closeRecord();
    history.replaceState(null,'',filterRoute());
    const target = Array.from(list.querySelectorAll('a')).find(a => a.hash === anchor);
    target?.focus();
  }
}
function navigate() {
  const [hash, query = ''] = location.hash.split('?');
  const row = byRoute.get(hash);
  if (row) {
    openRecord(row);
    return;
  }
  const leaving = reader.open;
  closeRecord();
  if (leaving && (!hash || location.hash === filterRoute() || hash === '#main' || hash === '#top')) return;
  const [head, branch, sub] = hash.slice(1).split('/');
  const kind = head === 'family' ? (sub ? branch : 'card') : head;
  const group = head === 'family' ? (sub || branch) : '';
  if (has(names,kind) && (!group || families.get(kind).includes(group)) && (head === 'family' || !branch)) {
    collection(kind,group,new URLSearchParams(query).get('q') || '');
    $('collection').scrollIntoView();
  } else if (hash && hash !== '#main' && hash !== '#top' && hash !== '#collection') {
    collection('card');
    $('message').hidden = false;
    $('message').textContent = 'This entry is unavailable. Browse the current catalogue below.';
    $('collection').scrollIntoView();
  }
}
function setup(data) {
  if (data.schema !== 'leapsim.materials/1' || !Array.isArray(data.items)) throw new Error('Unexpected catalogue');
  source = data;
  for (const [kind,name] of Object.entries(names)) {
    const rows = data.items.filter(r => r.kind === kind);
    if (!rows.length || rows.length !== data.counts[kind]) throw new Error('Incomplete catalogue');
    families.set(kind, [...new Set(rows.map(r => r.family))].sort());
    const a = link(name,'#' + kind);
    a.append(el('span',String(rows.length)));
    $('kinds').append(a);
    rows.forEach((row,i) => {
      if (!/^[a-zA-Z0-9_.:-]+$/.test(row.id) || !/^[a-z0-9_]+$/.test(row.family)
        || !row.id.startsWith(kind + ':') || byRoute.has(route(row))
        || (kind === 'card' && !/^[a-z][a-z0-9_]*$/.test(row.key))) throw new Error('Invalid record');
      byRoute.set(route(row),row);
      const values = [row.name,row.key,row.family,row.summary,...row.assets,...(row.uses || []),
        ...Object.keys(row.properties).flatMap(k => [k,field(k)]),
        ...(row.series || []).flatMap(s => [s.id,s.property,s.status]),...row.pages];
      index.set(row,{position:i+1,text:clean(values.join(' '))});
    });
  }
  $('total').textContent = data.counts.card;
  document.querySelector('.m-filters').hidden = false;
  search.addEventListener('input',updateFilter);
  family.addEventListener('change',updateFilter);
  list.addEventListener('click',event => {
    const a = event.target.closest('a');
    if (!a || event.button !== 0 || event.metaKey || event.ctrlKey || event.altKey || event.shiftKey) return;
    const row = byRoute.get(a.hash);
    if (!row) return;
    event.preventDefault();
    history.pushState({materialOverlay:true},'',a.hash);
    a.focus({preventScroll:true});
    openRecord(row);
  });
  $('dismiss').onclick = dismiss;
  reader.addEventListener('cancel',event => { event.preventDefault(); dismiss(); });
  reader.addEventListener('click',event => { if (event.target === reader) dismiss(); });
  reader.addEventListener('keydown',event => {
    if (event.altKey || event.ctrlKey || event.metaKey) return;
    if (event.key === 'ArrowRight' || event.key === 'ArrowLeft') {
      event.preventDefault();
      step(event.key === 'ArrowRight' ? 1 : -1);
    }
  });
  $('previous').onclick = () => step(-1);
  $('next').onclick = () => step(1);
  $('where').setAttribute('aria-live','polite');
  $('kinds').addEventListener('click',event => {
    const a = event.target.closest('a');
    if (a?.hash === location.hash) navigate();
  });
  document.querySelector('.m-start').addEventListener('click',() => {
    if (location.hash === '#card') $('collection').scrollIntoView();
  });
  window.addEventListener('hashchange',navigate);
  collection('card');
  navigate();
}

try {
  $('message').textContent = 'Loading the collection…';
  const response = await fetch('static/matter/materials.json');
  if (!response.ok) throw new Error('Catalogue unavailable');
  setup(await response.json());
} catch {
  document.querySelector('.m-filters').hidden = true;
  $('kinds').replaceChildren();
  $('message').hidden = false;
  $('message').replaceChildren(el('p','The catalogue could not load. Please reload the page or open the materials guide.'),link('Materials guide ↗','guide.html#materials'));
}
