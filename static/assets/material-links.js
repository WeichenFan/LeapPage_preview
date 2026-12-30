// A relationship is recorded once. Both readers show its scope and limitations.
const labels = {
  input:'Model input', option:'Builder option', study:'Study', reference:'Comparison only',
  appearance:'Appearance only', missing:'Unspecified'
};
const el = (tag, cls, value) => {
  const node = document.createElement(tag);
  if (cls) node.className = cls;
  if (value) node.textContent = value;
  return node;
};
function anchor(label, href, cls) {
  const a = el('a', cls, label);
  a.href = href;
  a.append(el('span', '', ' ↗'));
  a.lastElementChild.setAttribute('aria-hidden', 'true');
  return a;
}
function add(index, key, item) {
  if (!index.has(key)) index.set(key, []);
  index.get(key).push(item);
}

async function read() {
  const response = await fetch(new URL('./material-links.json?v=appliances1', import.meta.url));
  if (!response.ok) throw Error('Missing relationships');
  const data = await response.json();
  if (data.schema !== 'leansim.asset-material/1' || !Array.isArray(data.links)) throw Error('Unknown format');
  const assets = new Map(), materials = new Map();
  for (const link of data.links) {
    const {asset,material,stage,part,note,mechanics,href} = link;
    const entry = data.assets[asset], name = data.materials[material];
    if (!Object.hasOwn(labels,stage) || !entry?.name ||
        !/^[\w/-]+(?:\?model=[\w-]+)?$/.test(entry.route) ||
        (material !== null && (!name || !/^[\w.-]+:[\w.:-]+$/.test(material))) ||
        ![part,note,mechanics].every(s => typeof s === 'string' && s.trim()) ||
        (href && new URL(href).protocol !== 'https:')) throw Error('Incomplete relationship');
    add(assets,asset,{...link,title:name,route:material && 'materials.html#' + material.replaceAll(':','/')});
    if (material) add(materials,material,{...link,title:entry.name,route:'assets.html#asset/' + entry.route});
  }
  return {assets,materials};
}
const atlas = await read().catch(() => null);
export const available = Boolean(atlas);
export function terms(side, id) {
  return (atlas?.[side].get(id) || []).flatMap(r => [r.title,r.part]).filter(Boolean);
}

function panel(reverse) {
  const root = el('section','m-detail am-panel');
  const heading = el('h3');
  heading.append(el('span','',reverse ? 'Related assets' : 'Materials'),
    anchor(reverse ? 'All assets' : 'All materials', reverse ? 'assets.html' : 'materials.html','am-all'));
  root.append(heading);
  return root;
}
function source(row) {
  const name = row.primary ? 'Primary source' : row.cardSource ? 'Card reference' : 'Reference';
  const a = anchor(name,row.href,'am-source');
  a.target = '_blank';
  a.rel = 'noopener noreferrer';
  a.setAttribute('aria-label',name + ' for ' + (row.title || row.part) + ' (new tab)');
  return a;
}
function groups(root, rows) {
  // Identical notes need appear only once, e.g. the alternative bottle fills.
  const grouped = new Map();
  for (const r of rows) add(grouped,JSON.stringify([r.part,r.stage,r.note,r.mechanics,r.primary]),r);
  for (const members of grouped.values()) {
    const r = members[0], item = el('article','am-item');
    const head = el('div','am-head');
    head.append(el('strong','',r.part),el('span','am-stage',labels[r.stage]));
    item.append(head);
    const names = el('div','am-names');
    for (const m of members) if (m.route) names.append(anchor(m.title,m.route,'am-target'));
    if (names.childElementCount) item.append(names);
    item.append(el('p','am-copy',r.note));
    const provenance = el('p','am-origin',r.primary ? 'Measured · ' + r.primary : 'No primary measurement linked for this part.');
    if (members.length === 1 && r.href) provenance.append(' ',source(r));
    item.append(provenance);
    if (members.length > 1 && members.some(m=>m.href)) {
      const details = el('details','am-refs');
      details.append(el('summary','','References'));
      for (const m of members) if (m.href) {
        const line = el('p','',m.title + ' · ');
        line.append(source(m));
        details.append(line);
      }
      item.append(details);
    }
    const mechanics = el('p','am-copy');
    mechanics.append(el('strong','','Mechanics · '),r.mechanics);
    item.append(mechanics);
    root.append(item);
  }
}
export function assetMaterials(parent,row) {
  const root = panel(false), links = atlas?.assets.get(row.key);
  if (links) groups(root,links);
  else {
    if (atlas && row.materials?.length) root.append(el('p','am-list',
      (row.origin === 'model' ? 'Family labels · ' : 'Catalogue labels · ') + row.materials.join(' · ')));
    const message = !atlas ? 'Material links could not load. Open the catalogue or reload this page.'
      : row.kind === 'import' ? 'Supply material records with the imported geometry. Check each part against its source.'
      : row.kind === 'collection' ? 'Material evidence belongs to individual parts and can vary by scene.'
      : row.kind === 'robot' ? 'No primary source links this profile to material properties for individual links or pads.'
      : 'No primary source links a material card to this entry.';
    root.append(el('p','am-copy',message),
      el('p','am-origin','Mechanics · Contact properties remain unverified here.'));
  }
  parent.append(root);
}
export function materialAssets(parent,row) {
  const links = atlas?.materials.get(row.id);
  const root = panel(true);
  if (links) groups(root,links);
  else root.append(el('p','am-copy',atlas ?
    'No asset detail links to this ' + row.kind + ' yet.' : 'Asset links could not load. Open the catalogue or reload this page.'));
  parent.append(root);
}
