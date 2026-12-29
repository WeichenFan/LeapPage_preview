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
const motionPath = 'static/matter/motion/';
const vesselPath = 'static/matter/vessels/';
const vesselKeys = new Set(["water","olive_oil","milk","glycerol","ethylene_glycol","ethanol","ester_oil","honey","yogurt"]);
const vessel = {prefix:'vessel-',label:'Bottle',film:{title:'A level surface'}};
const pour = {prefix:'pour-',label:'Pour',film:{title:'Open bottle pour'}};
const pourPath = key => 'static/matter/pours/' + key;
const pourVersion = '?v=pours1';
const pourData = new Map();

// A partial release (or a missing optional module) leaves the original films available.
const {pours} = await import('./pours.js?v=pours1').catch(() => ({}));
for (const key of vesselKeys) {
  if (!pours || !has(pours,key)) continue;
  const {remaining,change,trace} = pours[key] || {};
  if (Array.isArray(trace) && trace.length === 157 && [remaining,change,...trace].every(n => Number.isFinite(n) && n >= 0 && n <= 100)) {
    pourData.set(key,{remaining,change,trace});
  }
}
function posterFor(key,prefix) {
  if (prefix === pour.prefix) return pourPath(key) + '.webp' + pourVersion;
  return (prefix === vessel.prefix ? vesselPath : 'static/matter/specimens/') + key + '.webp';
}
function share(value) {
  if (value > 0 && value < .01) return '<0.01';
  if (value > 99.99 && value < 100) return '>99.99';
  return String(Number(value.toFixed(2)));
}
function describePour(caption,row,clip) {
  const {remaining,change,trace} = pourData.get(row.key);
  const heading = el('div',undefined,'m-film-heading');
  heading.append(el('h3',pour.film.title),el('span','Simulation · 24 fps','m-film-rate'));
  const line = el('p','Each bottle starts 54% full. The gripper tips it to 105° from upright, then lifts it away.','m-film-line');
  line.id = 'film-outcome';
  const stats = el('dl',undefined,'m-film-stats m-pour-stats');
  stats.id = 'pour-readings';
  const otherKey = row.key === 'water' ? 'honey' : 'water';
  const other = pourData.get(otherKey);
  pair(stats,'Left at 6.5 s',share(remaining) + '%');
  if (other) pair(stats,otherKey === 'honey' ? 'Honey, same tilt' : 'Water, same tilt',share(other.remaining) + '%');
  else pair(stats,'Resolution difference',share(change) + ' pp');

  const chart = el('div',undefined,'m-pour-trace');
  const read = el('span');
  const axis = el('div',undefined,'m-pour-axis');
  axis.append(el('span','Volume in bottle'),read);
  chart.append(axis);
  const svg = document.createElementNS('http://www.w3.org/2000/svg','svg');
  svg.setAttribute('viewBox','0 0 320 52');
  svg.setAttribute('preserveAspectRatio','none');
  svg.setAttribute('aria-hidden','true');
  const draw = (path,cls) => {
    const node = document.createElementNS(svg.namespaceURI,'path');
    node.setAttribute('d',path);
    node.setAttribute('class',cls);
    svg.append(node);
    return node;
  };
  draw('M4 4H316 M4 48H316','trace-guide');
  const y = value => (48 - .44 * value).toFixed(2);
  const series = data => data.map((v,i) => (i?'L':'M')+(4+2*i)+' '+y(v)).join(' ');
  if (other) draw(series(other.trace),'trace-other');
  draw(series(trace),'trace-current');
  const marker = draw('M4 4V48','trace-marker');
  chart.append(svg);
  const note = el('div',undefined,'m-pour-legend');
  note.append(el('span',row.name));
  if (other) note.append(link((otherKey === 'honey' ? 'Honey' : 'Water') + ' ↗','#card/'+otherKey+'?film=pour'));
  chart.append(note);
  const detail = el('details',undefined,'m-film-notes');
  detail.id = 'pour-scope';
  const limits = 'The liquid interacts with the glass and table through wetting and drag. The gripper follows a fixed path. The model omits airflow back into the bottle.' +
    (row.key === 'yogurt' ? ' Yogurt represents a fluidized sample.' : '');
  detail.append(el('summary','Model and resolution'),
    el('p',limits),el('p','The curves show the fraction of the initial liquid volume remaining in each bottle. Changing the particle spacing from 2.0 to 1.6 mm shifted the final reading for '+row.name+' by '+share(change)+' percentage points. This measures numerical sensitivity. Physical accuracy is still untested.'),
    link('Download both resolutions (CSV)','static/matter/pours/retention.csv'));
  caption.replaceChildren(heading,line,chart,stats,detail);
  function track() {
    const i = Math.max(0,Math.min(156,Math.floor((clip.currentTime || 0)*24+1e-5)));
    const x = 4 + 2*i;
    marker.setAttribute('d','M'+x+' 3V49');
    read.textContent = trace[i].toFixed(1)+'% · '+(i/24).toFixed(2)+' s';
  }
  track();
  return track;
}

function describeBottle(caption,row,figure) {
  const heading = el('div',undefined,'m-film-heading');
  heading.append(el('h3',vessel.film.title),el('span','6 s · 144 frames','m-film-rate'));
  const line = el('p','As the sealed bottle tilts, the liquid surface stays level. Each equilibrium pose preserves the same volume, 54% of the bottle.','m-film-line');
  line.id = 'film-outcome';
  const limits = el('p','We set the appearance in Blender. These poses omit transient flow, viscosity and sloshing.','m-vessel-scope');
  if (row.key === 'yogurt') limits.append(' Yogurt is an idealized fluidized reference.');
  limits.id = 'vessel-scope';

  // Keep a copyable link while switching the current player in place.
  const linkToDrop = link('Open the drop experiment',route(row) + '?film=drop','m-vessel-drop');
  linkToDrop.setAttribute('aria-controls','study-video study-caption');
  const arrow = el('span','→');
  arrow.setAttribute('aria-hidden','true');
  linkToDrop.append(arrow);
  linkToDrop.onclick = event => {
    if (event.button !== 0 || event.metaKey || event.ctrlKey || event.altKey || event.shiftKey) return;
    const option = figure.querySelector('button[data-film="drop"]');
    if (!option) return;
    event.preventDefault();
    option.focus();
    option.click();
  };
  caption.replaceChildren(heading,line,limits,linkToDrop);
}
let filmIndex, releaseFilm;

async function filmFor(key) {
  // The grid is stills only. Read the shared notes on the first card open.
  if (!filmIndex) {
    filmIndex = fetch(motionPath + 'films.json?v=plate7').then(response => {
      if (!response.ok) throw new Error('Film index unavailable');
      return response.json();
    }).catch(error => {
      filmIndex = null;
      throw error;
    });
  }
  const films = await filmIndex;
  const film = films && has(films,key) && films[key];
  const text = value => typeof value === 'string' && value.trim().length > 0;
  const valid = f => f && [f.title,f.line,f.rate,f.method].every(text)
    && Array.isArray(f.metrics) && f.metrics.length === 2
    && f.metrics.every(entry => text(entry?.label) && text(entry?.value))
    && Array.isArray(f.refs) && f.refs.length
    && f.refs.every(entry => text(entry?.label) && text(entry?.url) && external(entry.url)?.protocol === 'https:');
  if (!valid(film)) throw new Error('Missing film notes');
  const variants = [{film,prefix:'',label:film.title==='From nozzle to table'?'Drop':'Fall'}];
  if (Array.isArray(film.extras)) {
    const test = film.extras.find(v => v?.variant === 'test' && valid(v));
    if (test) {
      const balance = test.title === 'A spring balance';
      if (balance) variants[0].label = 'Drops';
      variants.push({film:test,prefix:'test-',label:balance ? 'Balance' : 'Buoyancy'});
    }
    const nozzle = film.extras.find(v => v?.variant === 'nozzle' && valid(v));
    if (key === 'olive_oil' && nozzle) variants.push({film:nozzle,prefix:'nozzle-',label:'Close-up'});
  }
  return variants;
}

function describeFilm(caption,film) {
  const heading = el('div',undefined,'m-film-heading');
  const rate = el('span',film.rate,'m-film-rate');
  rate.prepend(el('span','Playback speed ','unseen'));
  heading.append(el('h3',film.title),rate);
  const line = el('p',film.line,'m-film-line');
  line.id = 'film-outcome';
  const stats = el('dl',undefined,'m-film-stats');
  stats.setAttribute('aria-label','Simulated quantities');
  for (const metric of film.metrics) pair(stats,metric.label,metric.value);

  const notes = el('details',undefined,'m-film-notes');
  notes.append(el('summary','Simulation method and sources'),el('p',film.method));
  const refs = el('ul',undefined,'m-links');
  for (const entry of film.refs) {
    const li = el('li'), a = link(entry.label,entry.url);
    a.target = '_blank';
    a.rel = 'noopener noreferrer';
    const arrow = el('span','↗');
    arrow.setAttribute('aria-hidden','true');
    a.append(arrow);
    li.append(a);
    refs.append(li);
  }
  notes.append(refs);
  caption.replaceChildren(heading,line,stats,notes);
}

function mountFilm(figure,row) {
  const stage = el('div',undefined,'m-film-stage');
  const clip = el('video');
  clip.id = 'study-video';
  const hasBottle = vesselKeys.has(row.key);
  const hasPour = pourData.has(row.key);
  clip.preload = 'none';
  clip.playsInline = clip.loop = clip.defaultMuted = clip.muted = true;
  clip.tabIndex = -1;
  clip.setAttribute('aria-label',row.name + ' motion study');
  const play = el('button','Play film','m-film-play');
  play.type = 'button';
  play.setAttribute('aria-label','Play film of ' + row.name);
  const status = el('p',undefined,'m-film-status');
  status.setAttribute('role','status');
  const caption = el('figcaption');
  caption.id = 'study-caption';
  stage.append(clip,play);
  figure.append(stage,status,caption);

  const lifetime = new AbortController();
  const {signal} = lifetime;
  const motion = matchMedia('(prefers-reduced-motion: reduce)');
  const data = matchMedia('(prefers-reduced-data: reduce)');
  const network = navigator.connection;
  const manual = () => motion.matches || data.matches || network?.saveData === true;
  let visible = false, suspended = false, waitForClick = false, attempt = 0;
  const requested = new URLSearchParams(location.hash.split('?')[1] || '').get('film');
  const defaultPrefix = hasPour ? pour.prefix : hasBottle ? vessel.prefix : '';
  let prefix = !requested || requested === 'pour' ? defaultPrefix :
    hasBottle && requested === 'vessel' ? vessel.prefix : '';
  let ready = false, needsClick = manual();
  clip.poster = posterFor(row.key,prefix);

  let scrub;
  for (const type of ['timeupdate','loadedmetadata','seeked','playing']) {
    clip.addEventListener(type,() => scrub?.(),{signal});
  }
  function describe(film) {
    scrub = null;
    const inBottle = prefix === vessel.prefix, inPour = prefix === pour.prefix;
    clip.poster = posterFor(row.key,prefix);
    if (inPour) scrub = describePour(caption,row,clip);
    else if (inBottle) describeBottle(caption,row,figure);
    else if (film.missing) {
      const note = el('p','Film notes are unavailable. See the card for material data.','m-legend');
      note.id = 'film-outcome';
      caption.replaceChildren(note);
    } else describeFilm(caption,film);
    clip.setAttribute('aria-label',row.name + ' · ' + film.title);
    clip.setAttribute('aria-describedby',inPour ? 'film-outcome pour-readings pour-scope' :
      inBottle ? 'film-outcome vessel-scope' : 'film-outcome');
    play.setAttribute('aria-label','Play ' + film.title + ' for ' + row.name);
  }

  filmFor(row.key).catch(() => [
    {film:{title:'Motion study',missing:true},prefix:'',label:hasBottle ? 'Drop' : 'Film'}
  ]).then(variants => {
    if (signal.aborted) return;
    if (hasBottle) variants.unshift(hasPour ? {...vessel,label:'Sealed'} : vessel);
    if (hasPour) variants.unshift(pour);
    const wanted = hasBottle && requested === 'drop' ? '' : requested + '-';
    const first = variants.find(v => v.prefix === wanted) || variants[0];
    prefix = first.prefix;
    describe(first.film);
    ready = true;
    sync();
    if (variants.length === 1) return;
    const choices = el('div',undefined,'m-film-choices');
    if (hasPour) choices.classList.add('m-pour-choices');
    choices.setAttribute('role','group');
    choices.setAttribute('aria-label','Choose a film for ' + row.name);
    const buttons = variants.map((option,i) => {
      const button = el('button',option.label);
      button.type = 'button';
      button.title = option.film.title;
      if (hasBottle) button.dataset.film = option.prefix ? option.prefix.slice(0,-1) : 'drop';
      button.setAttribute('aria-pressed',String(option === first));
      button.setAttribute('aria-controls','study-video study-caption');
      button.addEventListener('click',() => {
        if (option.prefix === prefix) return;
        unload();
        status.textContent = '';
        waitForClick = false;
        prefix = option.prefix;
        if (hasBottle || requested) {
          const [stem,query] = location.hash.split('?');
          const params = new URLSearchParams(query);
          if (option === variants[0]) params.delete('film');
          else params.set('film',prefix ? prefix.slice(0,-1) : 'drop');
          const suffix = params.toString();
          history.replaceState(history.state,'',stem + (suffix ? '?' + suffix : ''));
        }
        buttons.forEach(b => b.setAttribute('aria-pressed',String(b === button)));
        describe(option.film);
        sync();
      },{signal});
      return button;
    });
    choices.addEventListener('keydown',event => {
      if (event.altKey || event.metaKey || event.ctrlKey) return;
      const direction = event.key === 'ArrowLeft' ? -1 : event.key === 'ArrowRight' ? 1 : 0;
      if (!direction) return;
      event.preventDefault();
      const target = buttons[(buttons.indexOf(event.target) + direction + buttons.length) % buttons.length];
      target.focus();
      target.click();
    },{signal});
    choices.append(...buttons);
    figure.prepend(choices);
  });

  function unload() {
    if (!clip.hasAttribute('src')) return;
    // A pending play() can reject after a fast page change. Invalidate it first.
    ++attempt;
    if (clip.paused && clip.readyState && !clip.ended) waitForClick = true;
    clip.pause();
    clip.controls = false;
    clip.tabIndex = -1;
    clip.removeAttribute('src');
    clip.load();
    play.hidden = false;
  }
  function fallback(error) {
    const focused = document.activeElement === clip;
    waitForClick = true;
    unload();
    if (error?.name !== 'NotAllowedError' && error?.name !== 'AbortError') {
      status.textContent = 'The film could not load. Try again or inspect the material data.';
    }
    if (focused) play.focus({preventScroll:true});
  }
  function start(explicit) {
    if (!ready || signal.aborted || !reader.open || suspended || document.hidden || clip.hasAttribute('src')) return;
    if (!explicit && (manual() || waitForClick || !visible)) return;
    const ticket = ++attempt;
    status.textContent = '';
    waitForClick = false;
    play.hidden = true;
    clip.controls = true;
    clip.tabIndex = 0;
    clip.muted = true;
    if (prefix === pour.prefix) clip.src = pourPath(row.key) + '.mp4' + pourVersion;
    else if (prefix === vessel.prefix) clip.src = vesselPath + row.key + '.mp4';
    else clip.src = motionPath + prefix + row.key + '.mp4?v=plate7';
    clip.play().catch(error => { if (attempt === ticket) fallback(error); });
    if (explicit) clip.focus({preventScroll:true});
  }
  function sync() {
    if (signal.aborted) return;
    const fullscreen = document.fullscreenElement === clip || clip.webkitDisplayingFullscreen;
    if (!reader.open || suspended || document.hidden || (!visible && !fullscreen)) unload();
    else start(false);
  }
  function preferenceChanged() {
    if (needsClick === manual()) return;
    needsClick = manual();
    if (needsClick) unload();
    else sync();
  }
  play.addEventListener('click',() => { if (ready) start(true); },{signal});
  clip.addEventListener('error',() => {
    if (clip.error && clip.hasAttribute('src')) fallback(clip.error);
  },{signal});
  document.addEventListener('visibilitychange',sync,{signal});
  document.addEventListener('fullscreenchange',sync,{signal});
  clip.addEventListener('webkitendfullscreen',sync,{signal});
  window.addEventListener('pagehide',() => { suspended = true; sync(); },{signal});
  window.addEventListener('pageshow',() => { suspended = false; sync(); },{signal});
  for (const pref of [motion,data,network]) pref?.addEventListener?.('change',preferenceChanged,{signal});

  // The dialog scrolls independently of the document. Exclude its sticky bar.
  const bar = reader.querySelector('.m-toolbar');
  let observer;
  if ('IntersectionObserver' in window) {
    observer = new IntersectionObserver(([entry]) => {
      visible = entry.isIntersecting && entry.intersectionRatio >= .01;
      sync();
    },{root:reader,rootMargin:'-' + bar.offsetHeight + 'px 0px 0px',threshold:.01});
    observer.observe(stage);
  } else {
    const measure = () => {
      const box = stage.getBoundingClientRect();
      visible = box.bottom > bar.getBoundingClientRect().bottom && box.top < reader.getBoundingClientRect().bottom;
      sync();
    };
    reader.addEventListener('scroll',measure,{signal,passive:true});
    window.addEventListener('resize',measure,{signal});
    measure();
  }
  return () => {
    lifetime.abort();
    observer?.disconnect();
    unload();
  };
}

function stopFilm() {
  releaseFilm?.();
  releaseFilm = null;
}

function specimen(row) {
  const view = el('span', undefined, 'm-specimen');
  const image = el('img');
  image.alt = '';
  image.loading = 'lazy';
  image.decoding = 'async';
  image.addEventListener('error', () => {
    image.replaceWith(el('span','Illustration unavailable','m-missing'));
  }, {once:true});
  const hasBottle = vesselKeys.has(row.key), hasPour = pourData.has(row.key);
  if (hasBottle) image.classList.add('m-bottle');
  image.src = posterFor(row.key,hasPour ? pour.prefix : hasBottle ? vessel.prefix : '');
  const cue = el('span',hasPour ? 'Pour · 6.5 s' : '0:06','m-film-cue');
  cue.setAttribute('aria-hidden','true');
  view.append(image,cue);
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
    a.setAttribute('aria-haspopup','dialog');
    a.append(density,el('span',pourData.has(row.key)
      ? 'Open the pouring simulation and material details'
      : 'Open the six-second film and material details','unseen'));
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
  stopFilm();
  if (!shown.includes(row)) collection(row.kind);
  selected = row;
  const position = shown.indexOf(row);
  const overview = el('div'), details = el('div');
  const title = el('h2',row.name);
  title.id = 'record-title';
  const category = link(human(row.family) + ' ↗',familyRoute(row.kind,row.family),'m-tag');
  category.setAttribute('aria-label','Browse ' + human(row.family) + ' ' + names[row.kind].toLowerCase());
  overview.append(category,title,el('p',row.key,'m-key'),el('p',row.summary,'m-abstract'));
  let film;
  if (row.kind === 'card') {
    film = el('figure',undefined,'m-display m-film');
    overview.append(film);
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
  if (film) releaseFilm = mountFilm(film,row);
}
function step(amount) {
  const other = shown[shown.indexOf(selected) + amount];
  if (!other) return;
  history.replaceState(history.state,'',route(other));
  openRecord(other);
}
function closeRecord() {
  stopFilm();
  selected = null;
  if (reader.open) reader.close();
  document.title = baseTitle;
}
function dismiss() {
  stopFilm();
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
  if (hash === '#scales') {closeRecord();document.getElementById('scales').scrollIntoView();return}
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
      if (kind === 'card' && vesselKeys.has(row.key)) {
        values.push('sealed bottle tilt');
        if (pourData.has(row.key)) values.push('open bottle pour');
      }
      index.set(row,{position:i+1,text:clean(values.join(' '))});
    });
  }
  $('total').textContent = data.counts.card;
  $('film-total').textContent = 154 + pourData.size;
  $('water-pour').hidden = !pourData.has('water');
  $('all-pours').hidden = !pourData.size;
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
  reader.addEventListener('close',() => { if (!reader.open) stopFilm(); });
  reader.addEventListener('cancel',event => { event.preventDefault(); dismiss(); });
  reader.addEventListener('click',event => { if (event.target === reader) dismiss(); });
  reader.addEventListener('keydown',event => {
    // Arrow keys on the native player belong to its seek and volume controls.
    if (event.defaultPrevented || event.altKey || event.ctrlKey || event.metaKey || event.target.closest('video')) return;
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
