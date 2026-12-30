const linksReady = import('../assets/material-links.js?v=appliances1').catch(() => null);
let atlas;
const $ = id => document.getElementById(id);
const reader = $('reader'), list = $('items'), search = $('find'), family = $('family');
const names = {card:'Cards', model:'Models', curve:'Curves', study:'Studies', finish:'Finishes'};
const descriptions = {
  card:'Card values apply under the cited conditions. See each asset link for the role of the material and the evidence behind it.',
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
const [{pours},{experiments},{thermal}] = await Promise.all([
  import('./pours.js?v=pours1').catch(() => ({})),
  import('./lab/catalog.js?v=lab1').catch(() => ({})),
  import('./lab/thermal.js?v=foundry1').catch(() => ({}))
]);
for (const key of vesselKeys) {
  if (!pours || !has(pours,key)) continue;
  const {remaining,change,trace} = pours[key] || {};
  if (Array.isArray(trace) && trace.length === 157 && [remaining,change,...trace].every(n => Number.isFinite(n) && n >= 0 && n <= 100)) {
    pourData.set(key,{remaining,change,trace});
  }
}
// The tile, player and chart use the same accepted entries.
const studies = new Map();
const legacySlugs = new Set(['fall','drop','test','pour','vessel','nozzle']);
const labPath = (key,slug,ext) => 'static/matter/lab/' + key + '/' + slug + '.' + ext;
const studyFor = (key,prefix) => studies.get(key)?.find(v => v.prefix === prefix);
const meltFor = key => studies.get(key)?.find(v => v.film.thermal)?.film;
function validMelt(e) {
  // Constant absorbed power at the phase boundary, with uniform model-time samples.
  return e.slug === 'melt' && e.unit === '%' && e.quantity === 'Liquid mass' &&
    Number.isFinite(e.melt_K) && e.melt_K > 0 && Number.isFinite(e.duration_s) && e.duration_s > 0 &&
    Number.isInteger(e.poster_frame) && e.poster_frame >= 0 && e.poster_frame < 144 &&
    Array.isArray(e.time_s) && e.time_s.length === 144 &&
    e.series.every((value,i) => Number.isFinite(e.time_s[i]) && e.time_s[i] >= 0 &&
      (!i || e.time_s[i] > e.time_s[i-1]) && Math.abs(e.time_s[i]/e.duration_s - i/143) < 1e-7 &&
      value >= 0 && value <= 100 && Math.abs(value - 100*i/143) < 1e-5);
}
function registerStudies({key,family}) {
  if (key === 'apple' || vesselKeys.has(key)) return;
  const melt = family === 'metal' && !!thermal && has(thermal,key);
  const source = melt ? thermal : experiments;
  if (!source || !has(source,key)) return;
  const rows = source[key];
  if (!Array.isArray(rows) || !rows.length) return;
  const choices = [], slugs = new Set();
  const text = s => typeof s === 'string' && s.trim().length > 0;
  for (const e of rows) {
    // Reject the whole group if its primary or a comparison is incomplete.
    if (!e || ![e.slug,e.label,e.title,e.line,e.rate,e.method,e.quantity,e.unit].every(text) ||
        !/^[a-z0-9][a-z0-9_-]*$/.test(e.slug) || legacySlugs.has(e.slug) || slugs.has(e.slug) ||
        !Array.isArray(e.metrics) || e.metrics.length !== 2 ||
        !Array.from(e.metrics).every(m => text(m?.label) && text(m?.value)) ||
        !Array.isArray(e.refs) || !e.refs.length ||
        !Array.from(e.refs).every(r => Array.isArray(r) && r.length === 2 &&
          text(r[0]) && text(r[1]) && external(r[1])?.protocol === 'https:') ||
        !Array.isArray(e.series) || e.series.length !== 144 ||
        !Array.from(e.series).every(Number.isFinite) ||
        (melt ? !validMelt(e) : e.slug === 'melt')) return;
    slugs.add(e.slug);
    const refs = e.refs.map(([label,url]) => ({label,url}));
    choices.push({prefix:e.slug + '-',label:e.label,film:{...e,refs,thermal:melt}});
  }
  studies.set(key,choices);
}
// One CT specimen, shared among three prescribed section planes.
const applePath = (key, suffix) => 'static/matter/apple/' + key + '.' + suffix + '?v=ct1';
const appleCuts = [
  ['vertical','Vertical','Through the core','A vertical cut opens the central air pocket.', '34.1044'],
  ['oblique','Oblique','Across the core','Tilting the blade exposes a larger section of the same apple.', '35.9348'],
  ['recut','Recut','A second cut','After the vertical cut, the blade divides one piece again. The chart adds both cuts. The section figure counts only the second cut.', '14.5012']
].map(([key,label,title,line,area]) => ({
  prefix:key + '-',label,
  film:{key,title,line,rate:'Guided · 24 fps',metrics:[
    {label:key === 'recut' ? 'Second cut' : 'Section area',value:area + ' cm²'},
    {label:'Whole fruit tissue',value:'185.28 mL'}
  ],method:'LeanSim reconstructed the exterior and an enclosed air pocket from 28 X-ray CT sections of a single Kanzi apple. The section area counts tissue in one plane, once. The volume excludes the pocket. Reported precision describes the calculation on this mesh.',
  refs:[
    {label:'Original CT dataset · Zenodo',url:'https://doi.org/10.5281/zenodo.8167285'},
    {label:'Dataset record · CWI',url:'https://ir.cwi.nl/pub/33295'},
    {label:'Creative Commons Attribution 4.0',url:'https://creativecommons.org/licenses/by/4.0/'}
  ]}
}));
const isSection = (key,prefix) => key === 'apple' && appleCuts.some(v => v.prefix === prefix);
const filmId = prefix => prefix ? prefix.slice(0,-1) : 'fall';

const sectionArea = {"vertical":[0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,3.5e-05,0.001037,0.0062,0.018169,0.040756,0.079272,0.149603,0.281402,0.478686,0.745818,1.098158,1.56035,2.111725,2.779763,3.542056,4.401554,5.348267,6.383258,7.508705,8.712232,9.98472,11.317997,12.702797,14.12808,15.580928,16.967919,18.254976,19.493172,20.692975,21.926343,23.199705,24.523239,25.786494,26.978274,28.091229,29.119783,30.05971,30.907451,31.660269,32.318949,32.854864,33.267848,33.576946,33.8018,33.944892,34.012035,34.054333,34.079518,34.093399,34.10031,34.103224,34.104198,34.104386,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439],"oblique":[0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,2.3e-05,0.000673,0.004354,0.016526,0.044866,0.098186,0.187812,0.323539,0.514579,0.770318,1.101783,1.522232,2.040336,2.658529,3.378663,4.198874,5.119968,6.145842,7.269462,8.483898,9.780673,11.150528,12.58379,14.071188,15.601187,17.100391,18.445529,19.750232,21.02999,22.383175,23.804251,25.257053,26.645411,27.950479,29.12875,30.206122,31.186527,32.086544,32.909406,33.622722,34.218536,34.703544,35.085325,35.376195,35.586801,35.731727,35.826686,35.884645,35.915992,35.929763,35.933543,35.934593,35.934807,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816,35.934816],"recut":[0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0001,0.008485,0.049262,0.180286,0.550036,1.232731,2.318617,3.822271,5.701944,7.940868,10.485047,13.260657,16.155716,18.781827,21.227477,23.802264,26.349816,28.594582,30.489286,32.00566,33.084487,33.707106,33.985475,34.070233,34.098028,34.103943,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10439,34.10445,34.108459,34.13184,34.20474,34.36333,34.641263,35.060893,35.634375,36.363692,37.2445,38.261455,39.38683,40.584251,41.686947,42.757731,43.920674,44.983006,45.916036,46.704625,47.343742,47.837288,48.192593,48.416886,48.540723,48.591479,48.60435,48.605545,48.605546,48.605546,48.605546,48.605546,48.605546,48.605546,48.605546,48.605546,48.605546,48.605546,48.605546,48.605546,48.605546,48.605546,48.605546,48.605546,48.605546,48.605546,48.605546,48.605546,48.605546,48.605546,48.605546,48.605546,48.605546,48.605546,48.605546,48.605546]};
function traceSection(caption,film,clip) {
  const trace = sectionArea[film.key];
  const chart = el('div',undefined,'m-pour-trace m-cut-curve');
  const axis = el('div',undefined,'m-pour-axis');
  const read = el('span');
  axis.append(el('span',film.key === 'recut' ? 'Both cuts' : 'Area cut'),read);
  const svg = document.createElementNS('http://www.w3.org/2000/svg','svg');
  svg.setAttribute('viewBox','0 0 320 52');
  svg.setAttribute('preserveAspectRatio','none');
  svg.setAttribute('aria-hidden','true');
  function draw(d,kind) {
    const p=document.createElementNS(svg.namespaceURI,'path');
    p.setAttribute('class',kind);
    p.setAttribute('d',d);
    svg.append(p);
    return p;
  }
  const x=i=>(4+i*312/143).toFixed(2);
  draw('M4 4H316 M4 48H316','trace-guide');
  draw(trace.map((a,i)=>(i?'L':'M')+x(i)+' '+(48-44*a/50).toFixed(2)).join(' '),'trace-current');
  const marker=draw('M4 3V49','trace-marker');
  chart.append(axis,svg);
  caption.querySelector('.m-apple-counts').before(chart);
  const details=caption.querySelector('details');
  details.append(el('p','The curve counts the tissue crossed by the blade in each cut, excluding air. Each plot spans 0 to 50 cm². The second cut adds to the first. The reference geometry assumes a plane of zero thickness. Local compression around the blade is illustrated.'),
    link('Download the three curves (CSV)','static/matter/apple/areas.csv'));
  function track(){
    const i=Math.min(143,Math.max(0,Math.floor((clip.currentTime || 0)*24+1e-5)));
    marker.setAttribute('d','M'+x(i)+' 3V49');
    read.textContent=trace[i].toFixed(2)+' cm² · '+(i/24).toFixed(2)+' s';
  }
  track();
  return track;
}

function appleNotes(notes) {
  notes.append(el('p','We compared tissue masks on seven sections of that apple left out of the reconstruction. The mean intersection over union was 0.9496 for the reconstruction and 0.8269 for an earlier procedural model scaled to the same dimensions. A score of 1 means the masks overlap exactly.'),
    el('p','This checks shape on one specimen. The blade and pieces follow prescribed paths. The films do not predict cutting force or fracture. The skin colour, flesh texture, stalk and calyx are illustrations. The properties on the card come from a separate reference.'),
    el('p','Adapted from D. E. Schut, A. K. Trull and M. Couvée (2023), Dataset of CT scans, slice photographs, and visual browning scores of 120 ‘Kanzi’ apples, CC BY 4.0. LeanSim segmented, interpolated and smoothed the scan of specimen 1, then cut and rendered the resulting mesh.'));
}

function posterFor(key,prefix) {
  const study = studyFor(key,prefix);
  if (study) return labPath(key,study.film.slug,'webp');
  if (isSection(key,prefix)) return applePath(filmId(prefix),'webp');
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
    filmIndex = fetch(motionPath + 'films.json?v=modules1').then(response => {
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

function describeFilm(caption,film,lab = false) {
  const cut = appleCuts.some(variant => variant.film === film);
  const heading = el('div',undefined,'m-film-heading');
  const rate = el('span',film.rate,'m-film-rate');
  rate.prepend(el('span',cut || lab ? 'Film rate ' : 'Playback speed ','unseen'));
  heading.append(el('h3',film.title),rate);
  // The legacy drop notes do not identify the clock for the touchdown timestamp.
  // Keep their footprint and state the assumptions beside the result.
  const drop = film.rate === '96× slower' &&
    (film.title === 'From nozzle to table' || film.variant === 'nozzle') &&
    film.method.includes('are illustrative choices.') &&
    /^The drop touches down at 3\.63 s\. Its final footprint is (\d+\.\d+) mm across\.$/.exec(film.line);
  const outcome = drop ? 'With assumed surface tension, damping and contact angle, the model gives a final footprint ' + drop[1] + ' mm across.' : film.line;
  const line = el('p',outcome,'m-film-line');
  line.id = 'film-outcome';
  const stats = el('dl',undefined,'m-film-stats');
  stats.setAttribute('aria-label',cut ? 'Reconstructed geometry' : lab ? 'Study quantities' : 'Simulated quantities');
  if (cut) stats.classList.add('m-apple-counts');
  for (const metric of film.metrics) {
    const label = film.thermal && metric.label === 'Melting point' ? 'Model temperature' : metric.label;
    pair(stats,label,metric.value);
  }

  const notes = el('details',undefined,'m-film-notes');
  notes.append(el('summary',cut ? 'Shape check and CT source' : lab ? 'Method, limits and sources' : 'Simulation method and sources'),el('p',film.method));
  if (cut) appleNotes(notes);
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

// Media time can be rounded to microseconds in either direction.
const frameAt = t => Math.max(0,Math.min(143,Math.floor((t || 0)*24 + 1e-4)));
function studyChart(caption,key,film,seek) {
  const {series,unit,quantity,slug} = film;
  // Same film clock, same observable, fixed scale when switching tabs.
  const peers = studies.get(key).map(v => v.film).filter(
    f => f.quantity === quantity && f.unit === unit && f !== film && !film.thermal && !f.thermal);
  let lo = Math.min(...series), hi = Math.max(...series);
  for (const f of peers) {
    lo = Math.min(lo,...f.series);
    hi = Math.max(hi,...f.series);
  }
  const chart = el('div',undefined,'m-pour-trace m-lab-chart');
  const axis = el('div',undefined,'m-pour-axis');
  const read = el('span',undefined,'m-lab-value');
  const time = el('span',undefined,'m-model-time');
  const bookmark = link('Link to frame','#','m-frame-link');
  if (film.thermal) {
    chart.classList.add('m-melt-chart');
    const mass = el('div'), clock = el('div');
    mass.append(el('span','Liquid by mass'),read);
    clock.append(el('span','Model time'),time);
    axis.append(mass,clock);
    bookmark.addEventListener('click',event => {
      if (event.button || event.altKey || event.ctrlKey || event.metaKey || event.shiftKey) return;
      event.preventDefault();
      seek(Number(read.dataset.frame));
    });
  } else axis.append(el('span',quantity),read);
  const plot = el('div',undefined,'m-lab-plot');
  const svg = document.createElementNS('http://www.w3.org/2000/svg','svg');
  svg.setAttribute('viewBox','0 0 320 58');
  svg.setAttribute('preserveAspectRatio','none');
  svg.setAttribute('aria-hidden','true');
  function draw(d,cls) {
    const path = document.createElementNS(svg.namespaceURI,'path');
    path.setAttribute('d',d);
    path.setAttribute('class',cls);
    svg.append(path);
    return path;
  }
  const x = i => 3 + 314*i/143;
  const y = v => hi === lo ? 29 : 53 - 48*((v-lo)/(hi-lo));
  const curve = data => data.map((v,i) => (i?'L':'M') + x(i) + ' ' + y(v)).join(' ');
  draw('M3 5H317 M3 53H317','trace-guide');
  if (lo < 0 && hi > 0) draw('M3 '+y(0)+'H317','trace-guide');
  if (peers.length) draw(curve(peers[0].series),'trace-other');
  draw(curve(series),'trace-current');
  const marker = draw('M3 1V57','trace-marker');
  const slider = el('input');
  slider.type = 'range';
  slider.min = '0';
  slider.max = '143';
  slider.step = '1';
  slider.setAttribute('aria-label',film.thermal ? 'Seek melting by frame. Use left and right arrows.' : 'Seek by frame · ' + quantity);
  slider.setAttribute('aria-controls','study-video');
  slider.addEventListener('input',() => seek(slider.valueAsNumber));
  plot.append(svg,slider);
  const footer = el('div',undefined,'m-lab-footer');
  const dl = link('CSV ↓',labPath(key,slug,'csv'));
  dl.download = key + '-' + slug + '.csv';
  dl.setAttribute('aria-label','Download ' + quantity + ' by frame (CSV)');
  const extent = (hi === lo ? number(lo) : number(lo) + ' to ' + number(hi)) + ' ' + unit;
  if (film.thermal) {
    footer.append(el('span','0–' + number(film.duration_s) + ' s'),bookmark,dl);
    bookmark.title = 'Pause here and put this frame in the address bar';
    plot.title = 'Drag or use the left and right arrows to inspect each frame';
  } else footer.append(el('span',extent),el('span','Drag to seek'),dl);
  chart.append(axis,plot,footer);
  if (peers.length) {
    const legend = el('div',undefined,'m-pour-legend m-lab-legend');
    const compare = el('button',peers[0].label);
    compare.type = 'button';
    compare.setAttribute('aria-label','Switch to ' + peers[0].title);
    compare.addEventListener('click',() => {
      const button = document.getElementById('lab-tab-' + peers[0].slug);
      button?.focus();
      button?.click();
    });
    legend.append(el('span',film.label),compare);
    chart.append(legend);
  }
  caption.querySelector('.m-film-stats').before(chart);
  let previous = -1;
  return i => {
    if (i === previous) return;
    previous = i;
    const value = number(series[i]) + ' ' + unit;
    const stamp = (i/24).toFixed(2) + ' s';
    marker.setAttribute('d','M' + x(i) + ' 1V57');
    slider.value = String(i);
    read.dataset.frame = String(i);
    const frame = 'Frame ' + (i+1) + ' of 144, ' + stamp + ' of film, ';
    if (film.thermal) {
      time.textContent = number(film.time_s[i]) + ' s';
      read.textContent = share(series[i]) + '%';
      slider.setAttribute('aria-valuetext',frame + time.textContent + ' model time, ' + read.textContent + ' liquid by mass');
      bookmark.href = '#card/' + key + '?film=' + slug + '&frame=' + i;
    } else {
      slider.setAttribute('aria-valuetext',frame + value);
      read.textContent = value + ' · ' + stamp;
    }
  };
}

function mountFilm(figure,row) {
  const stage = el('div',undefined,'m-film-stage');
  const clip = el('video');
  clip.id = 'study-video';
  const hasBottle = vesselKeys.has(row.key);
  const apple = row.id === 'card:apple';
  const hasPour = pourData.has(row.key);
  const lab = studies.get(row.key), tabs = apple || !!lab;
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
  if (tabs) {
    figure.classList.add(apple ? 'm-apple-film' : 'm-lab-film');
    stage.id = apple ? 'apple-playback' : 'lab-playback';
    stage.setAttribute('role','tabpanel');
    stage.setAttribute('aria-describedby','film-outcome');
  }

  const lifetime = new AbortController();
  const {signal} = lifetime;
  const motion = matchMedia('(prefers-reduced-motion: reduce)');
  const data = matchMedia('(prefers-reduced-data: reduce)');
  const network = navigator.connection;
  const manual = () => motion.matches || data.matches || network?.saveData === true;
  let visible = false, suspended = false, waitForClick = false, attempt = 0;
  const params = new URLSearchParams(location.hash.split('?')[1] || '');
  const requested = params.get('film');
  const defaultPrefix = hasPour ? pour.prefix : hasBottle ? vessel.prefix : '';
  let prefix = !requested || requested === 'pour' ? defaultPrefix :
    hasBottle && requested === 'vessel' ? vessel.prefix : '';
  if (apple) prefix = appleCuts.find(v => v.prefix === requested + '-')?.prefix ??
    (['drop','fall','test'].includes(requested) ? '' : appleCuts[0].prefix);
  if (lab) prefix = lab.find(v => v.film.slug === requested)?.prefix ??
    (['drop','fall','test'].includes(requested) ? '' : lab[0].prefix);
  let ready = false, needsClick = manual();
  clip.poster = posterFor(row.key,prefix);

  let scrub, readFrame, clock = null, pendingFrame = null;
  let pinnedFrame = null, posterFrame = 0;
  function pin(i) {
    if (i === pinnedFrame) return;
    pinnedFrame = i;
    const [stem,query] = location.hash.split('?');
    const state = new URLSearchParams(query);
    if (i === null) state.delete('frame');
    else {
      state.set('film',filmId(prefix));
      state.set('frame',String(i));
    }
    history.replaceState(history.state,'',stem + (state.size ? '?' + state : ''));
  }
  const frameEvents = typeof clip.requestVideoFrameCallback === 'function';
  function stopClock() {
    if (clock === null) return;
    if (frameEvents) clip.cancelVideoFrameCallback(clock);
    else cancelAnimationFrame(clock);
    clock = null;
  }
  function tick() {
    if (clock !== null || !readFrame || clip.paused || signal.aborted) return;
    const advance = (_,metadata) => {
      clock = null;
      if (!readFrame || clip.paused || signal.aborted) return;
      readFrame(frameAt(metadata?.mediaTime ?? clip.currentTime));
      tick();
    };
    clock = frameEvents ? clip.requestVideoFrameCallback(advance) : requestAnimationFrame(advance);
  }
  function seekStudy(i) {
    if (!readFrame || signal.aborted) return;
    // Seeking is explicit even for a reader who disabled autoplay.
    if (studyFor(row.key,prefix)?.film.thermal) pin(i);
    ++attempt;
    stopClock();
    clip.pause();
    readFrame(i);
    if (!clip.hasAttribute('src')) start(true,true);
    if (clip.readyState) {
      pendingFrame = null;
      clip.currentTime = i/24;
    }
    else pendingFrame = i;
  }
  clip.addEventListener('loadedmetadata',() => {
    if (readFrame && pendingFrame !== null) {
      clip.currentTime = pendingFrame/24;
      pendingFrame = null;
    }
  },{signal});
  clip.addEventListener('playing',() => { pin(null); tick(); },{signal});
  clip.addEventListener('pause',stopClock,{signal});
  for (const type of ['timeupdate','loadeddata','seeked','playing']) {
    clip.addEventListener(type,() => {
      scrub?.();
      if (readFrame && clip.hasAttribute('src') && clip.readyState >= 2 &&
          pendingFrame === null && !clip.seeking && (clip.paused || !frameEvents || type !== 'timeupdate')) {
        const i = frameAt(clip.currentTime);
        readFrame(i);
        if (type === 'seeked' && clip.paused && pinnedFrame !== null) pin(i);
      }
    },{signal});
  }
  function describe(film) {
    scrub = readFrame = null;
    posterFrame = film.thermal ? film.poster_frame : 0;
    const inBottle = prefix === vessel.prefix, inPour = prefix === pour.prefix;
    clip.poster = posterFor(row.key,prefix);
    if (inPour) scrub = describePour(caption,row,clip);
    else if (inBottle) describeBottle(caption,row,figure);
    else if (studyFor(row.key,prefix)) {
      describeFilm(caption,film,true);
      readFrame = studyChart(caption,row.key,film,seekStudy);
      readFrame(posterFrame);
    } else if (film.missing) {
      const note = el('p','Film notes are unavailable. See the card for material data.','m-legend');
      note.id = 'film-outcome';
      caption.replaceChildren(note);
    } else {
      describeFilm(caption,film);
      if (apple && isSection(row.key,prefix)) scrub=traceSection(caption,film,clip);
    }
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
    if (apple) variants.unshift(...appleCuts);
    if (lab) {
      if (variants[0].film.title.includes('crosswind')) variants[0].label = 'Beads';
      variants.unshift(...lab);
    }
    const wanted = (tabs && ['drop','fall'].includes(requested)) ||
      (hasBottle && requested === 'drop') ? '' : requested + '-';
    const first = variants.find(v => v.prefix === wanted) || variants[0];
    prefix = first.prefix;
    describe(first.film);
    const frame = params.get('frame');
    if (first.film.thermal && /^(0|[1-9][0-9]{0,2})$/.test(frame) && Number(frame) < 144) {
      pinnedFrame = Number(frame);
    }
    ready = true;
    sync();
    if (variants.length === 1) return;
    const choices = el('div',undefined,'m-film-choices');
    if (hasPour) choices.classList.add('m-pour-choices');
    if (apple) choices.classList.add('m-apple-tabs');
    if (lab) choices.classList.add('m-lab-tabs');
    choices.setAttribute('role',tabs ? 'tablist' : 'group');
    choices.setAttribute('aria-label','Choose a film for ' + row.name);
    const buttons = variants.map((option,i) => {
      const button = el('button',option.label);
      button.type = 'button';
      button.title = option.film.title;
      if (hasBottle) button.dataset.film = option.prefix ? option.prefix.slice(0,-1) : 'drop';
      if (tabs) {
        button.dataset.film = filmId(option.prefix);
        button.id = (apple ? 'apple-tab-' : 'lab-tab-') + button.dataset.film;
        button.setAttribute('role','tab');
        button.setAttribute('aria-controls',stage.id);
        button.setAttribute('aria-selected',String(option === first));
        button.tabIndex = option === first ? 0 : -1;
        if (option === first) stage.setAttribute('aria-labelledby',button.id);
      } else {
        button.setAttribute('aria-pressed',String(option === first));
        button.setAttribute('aria-controls','study-video study-caption');
      }
      button.addEventListener('click',() => {
        if (option.prefix === prefix) return;
        unload();
        status.textContent = '';
        waitForClick = false;
        pinnedFrame = null;
        prefix = option.prefix;
        if (tabs || hasBottle || requested) {
          const [stem,query] = location.hash.split('?');
          const params = new URLSearchParams(query);
          params.delete('frame');
          if (tabs) params.set('film',filmId(prefix));
          else if (option === variants[0]) params.delete('film');
          else params.set('film',prefix ? prefix.slice(0,-1) : 'drop');
          const suffix = params.toString();
          history.replaceState(history.state,'',stem + (suffix ? '?' + suffix : ''));
        }
        if (tabs) {
          stage.setAttribute('aria-labelledby',button.id);
          buttons.forEach(b => {
            b.setAttribute('aria-selected',String(b === button));
            b.tabIndex = b === button ? 0 : -1;
          });
        } else buttons.forEach(b => b.setAttribute('aria-pressed',String(b === button)));
        describe(option.film);
        sync();
      },{signal});
      return button;
    });
    choices.addEventListener('keydown',event => {
      if (event.altKey || event.metaKey || event.ctrlKey) return;
      const direction = event.key === 'ArrowLeft' ? -1 : event.key === 'ArrowRight' ? 1 : 0;
      const jump = tabs && ['Home','End'].includes(event.key);
      if (!direction && !jump) return;
      event.preventDefault();
      const target = jump ? buttons[event.key === 'Home' ? 0 : buttons.length - 1] :
        buttons[(buttons.indexOf(event.target) + direction + buttons.length) % buttons.length];
      target.focus();
      target.click();
    },{signal});
    choices.append(...buttons);
    figure.prepend(choices);
  });

  function unload() {
    stopClock();
    pendingFrame = null;
    if (!clip.hasAttribute('src')) return;
    // A pending play() can reject after a fast page change. Invalidate it first.
    ++attempt;
    if (clip.paused && clip.readyState && !clip.ended) waitForClick = true;
    clip.pause();
    clip.controls = false;
    clip.tabIndex = -1;
    clip.removeAttribute('src');
    clip.preload = 'none';
    clip.load();
    readFrame?.(posterFrame);
    play.hidden = false;
  }
  function fallback(error) {
    const focused = document.activeElement === clip;
    waitForClick = true;
    pin(null);
    unload();
    if (error?.name !== 'NotAllowedError' && error?.name !== 'AbortError') {
      status.textContent = 'The film could not load. Try again or inspect the material data.';
    }
    if (focused) play.focus({preventScroll:true});
  }
  function start(explicit,still = false) {
    if (!ready || signal.aborted || !reader.open || suspended || document.hidden || clip.hasAttribute('src')) return;
    if (!explicit && (manual() || waitForClick || !visible)) return;
    const ticket = ++attempt;
    status.textContent = '';
    waitForClick = false;
    play.hidden = true;
    clip.controls = true;
    clip.tabIndex = 0;
    clip.muted = true;
    const active = studyFor(row.key,prefix);
    if (still) clip.preload = active?.film.thermal ? 'auto' : 'metadata';
    if (active) clip.src = labPath(row.key,active.film.slug,'mp4');
    else if (isSection(row.key,prefix)) clip.src = applePath(filmId(prefix),'mp4');
    else if (prefix === pour.prefix) clip.src = pourPath(row.key) + '.mp4' + pourVersion;
    else if (prefix === vessel.prefix) clip.src = vesselPath + row.key + '.mp4';
    else clip.src = motionPath + prefix + row.key + '.mp4?v=plate7';
    if (still) return;
    clip.play().catch(error => { if (attempt === ticket) fallback(error); });
    if (explicit) clip.focus({preventScroll:true});
  }
  function sync() {
    if (signal.aborted) return;
    const fullscreen = document.fullscreenElement === clip || clip.webkitDisplayingFullscreen;
    if (!reader.open || suspended || document.hidden || (!visible && !fullscreen)) unload();
    else if (ready && pinnedFrame !== null && !clip.hasAttribute('src')) seekStudy(pinnedFrame);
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
  const apple = row.id === 'card:apple';
  const lab = studies.get(row.key);
  image.src = posterFor(row.key,lab ? lab[0].prefix : apple ? appleCuts[0].prefix : hasPour ? pour.prefix : hasBottle ? vessel.prefix : '');
  const cue = el('span',meltFor(row.key) ? 'Melt' : lab?.length > 1 ? lab.length + ' studies' : apple ? '3 cuts' : hasPour ? 'Pour · 6.5 s' : '0:06','m-film-cue');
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
    a.append(density,el('span',row.id === 'card:apple'
      ? 'Explore three guided cuts, two material films and the apple card'
      : studies.has(row.key)
      ? 'Explore ' + studies.get(row.key)[0].film.title + ' and material details'
      : pourData.has(row.key)
      ? 'Open the pouring simulation and material details'
      : 'Open the six-second film and material details','unseen'));
  } else {
    a.append(el('p',row.summary));
  }
  item.append(a);
  return item;
}

function filter() {
  const query = clean(search.value), tokens = query.split(' ');
  // A melting-point property alone does not imply a melting film.
  const melts = current === 'card' && query === 'metal melting';
  shown = source.items.filter(row => row.kind === current && (!family.value || row.family === family.value)
    && (melts ? meltFor(row.key) : tokens.every(t => index.get(row).text.includes(t))));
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
    if (k === 'melt_K' && row.kind === 'card' && meltFor(row.key)) title = 'Card melting point';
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
  if (atlas) atlas.materialAssets(parent,row);
  else if (row.kind === 'card') section(parent,'Related assets').append(
    el('p','Asset links could not load.','m-explain'),link('All assets ↗','assets.html'));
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
  const intro = row.id === 'card:apple'
    ? 'Explore three cuts through one apple reconstructed from CT scans. The blade and pieces follow guided paths. LeanSim does not calculate cutting force here.'
    : row.summary;
  overview.append(category,title);
  if (row.key !== 'apple') overview.append(el('p',row.key,'m-key'));
  overview.append(el('p',intro,'m-abstract'));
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
      if (row.id === 'card:apple') values.push('apple cutting slice CT X-ray tomography fruit Kanzi vertical oblique recut');
      if (kind === 'card') {
        registerStudies(row);
        if (studies.has(row.key)) {
          values.push(meltFor(row.key) ? 'metal melting latent heat liquid fraction' : 'object study');
          for (const {film} of studies.get(row.key)) values.push(film.label,film.title,film.quantity,film.slug);
        }
      }
      values.push(...(atlas?.terms('materials',row.id) || []));
      index.set(row,{position:i+1,text:clean(values.join(' '))});
    });
  }
  $('total').textContent = data.counts.card;
  const additionalFilms = Array.from(studies.values()).reduce((n,rows) => n + rows.length,0);
  $('film-total').textContent = 154 + pourData.size + appleCuts.length + additionalFilms;
  const melts = [...studies.keys()].filter(meltFor).length;
  if ($('all-labs')) $('all-labs').hidden = additionalFilms === melts;
  $('all-melts').hidden = $('melt-intro').hidden = !melts;
  $('tin-study').hidden = !meltFor('tin');
  if ($('banana-study')) $('banana-study').hidden = !studies.has('banana');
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
    if (event.defaultPrevented || event.altKey || event.ctrlKey || event.metaKey || event.target.closest('video,input[type=range]')) return;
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
  atlas = await linksReady;
  setup(await response.json());
} catch {
  document.querySelector('.m-filters').hidden = true;
  $('kinds').replaceChildren();
  $('message').hidden = false;
  $('message').replaceChildren(el('p','The catalogue could not load. Please reload the page or open the materials guide.'),link('Materials guide ↗','guide.html#materials'));
}
