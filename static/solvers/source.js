// A catalogue of source references. File details are loaded only on demand.
const prefix = '#source/';
const repository = 'https://github.com/WeichenFan/LeanSim/blob/';
const mounted = new WeakMap();
const count = n => Number.isSafeInteger(n) && n >= 0;
const digest = s => typeof s === 'string' && /^[a-f0-9]{64}$/i.test(s);
const text = s => typeof s === 'string' && s.trim().length > 0;
const pathOK = s => text(s) && !/[\\\u0000-\u001f]/.test(s) &&
  s.split('/').every(part => part && part !== '.' && part !== '..');
const encodePath = s => s.split('/').map(encodeURIComponent).join('/');
const plural = (n, name) => n + ' ' + name + (n === 1 ? '' : 's');
const title = s => ({kernelir:'KernelIR', cuda:'CUDA', ptx:'PTX', gpu:'GPU', cpu:'CPU'}[s] ||
  s.replace(/[_-]/g, ' ').replace(/^./, x => x.toUpperCase()));

function node(tag, cls, ...children) {
  const el = document.createElement(tag);
  if (cls) el.className = 'ksrc-' + cls;
  el.append(...children);
  return el;
}

async function read(path, signal) {
  const url = new URL('static/solvers/' + encodePath(path), document.baseURI);
  const response = await fetch(url, {signal});
  if (!response.ok) throw Error('The server returned HTTP ' + response.status + '.');
  return response.json();
}

function checkIndex(index) {
  if (!index || !/^[a-f0-9]{40}$/i.test(index.revision) ||
      !Array.isArray(index.files) || !index.files.length) throw Error('Missing file list or commit.');
  const files = new Map();
  for (const f of index.files) {
    if (!f || !pathOK(f.path) || files.has(f.path) || !digest(f.sha256) ||
        !pathOK(f.detail) || !f.detail.startsWith('files/') || !f.detail.endsWith('.json') ||
        !text(f.group) || !text(f.language) || !count(f.lines) || !count(f.symbols) ||
        !count(f.tests) || !Array.isArray(f.tags) || !f.tags.every(text))
      throw Error('A file record is incomplete or repeated.');
    files.set(f.path, f);
  }
  return files;
}

function checkDetail(d, f) {
  if (!d || d.path !== f.path || d.sha256 !== f.sha256 ||
      !Array.isArray(d.tests) || d.tests.length !== f.tests || !d.tests.every(pathOK) ||
      !Array.isArray(d.symbols) || d.symbols.length !== f.symbols ||
      !d.symbols.every(s => s && text(s.name) && text(s.kind) && count(s.line) &&
        s.line >= 1 && count(s.end) && s.end >= s.line && s.end <= f.lines))
    throw Error('File identity, counts or line numbers disagree with the index. Reload the page.');
}

function fail(container, message, error, retry) {
  const reason = error instanceof SyntaxError ? 'Invalid JSON.' :
    error instanceof TypeError ? 'Check your connection.' : error.message;
  const button = node('button', 'retry', 'Try again');
  button.type = 'button';
  button.onclick = retry;
  const box = node('div', 'error', message + ' ' + reason, button);
  box.setAttribute('role', 'alert');
  container.replaceChildren(box);
}

function link(revision, path, line, ...label) {
  const a = node('a', 'link', ...label);
  a.href = repository + revision + '/' + encodePath(path) + line;
  a.target = '_blank';
  a.rel = 'noopener noreferrer';
  return a;
}

function contents(rev, f, d) {
  const body = document.createDocumentFragment();
  const file = link(rev, f.path, '', f.path, node('span', 'arrow', ' ↗'));
  const meta = [title(f.group), f.language, plural(f.lines, 'line'), ...f.tags.map(title)];
  body.append(node('div', 'path', file), node('div', 'meta', meta.join(' · ')));

  const tests = node('div', 'tests');
  for (const p of d.tests) tests.append(link(rev, p, '', p));
  const testTitle = plural(f.tests, 'test reference');
  if (f.tests) body.append(node('details', 'refs', node('summary', '', testTitle), tests));
  else body.append(node('div', 'empty', 'No test references indexed.'));

  const symbols = node('div', 'symbols');
  const head = node('div', 'bar', plural(f.symbols, 'symbol'));
  if (d.symbols.some(s => text(s.signature))) {
    const show = node('input');
    show.type = 'checkbox';
    show.onchange = () => symbols.classList.toggle('ksrc-expanded', show.checked);
    head.append(node('label', '', show, ' Signatures'));
  }
  for (const s of d.symbols) {
    const range = 'L' + s.line + (s.end > s.line ? '-L' + s.end : '');
    const row = link(rev, f.path, '#' + range, node('span', 'name', s.name),
      node('span', 'kind', s.kind + (s.trivial_stub ? ' · stub' : '')),
      node('span', 'line', range));
    if (text(s.signature)) row.append(node('code', 'signature', s.signature));
    symbols.append(row);
  }
  if (f.symbols) body.append(head, symbols);
  else body.append(node('div', 'empty', 'No symbols indexed for this file.'));
  return body;
}

function filter(label, cls, values) {
  const select = node('select', cls, new Option('All ' + label, ''));
  select.setAttribute('aria-label', 'Filter by ' + label.slice(0, -1));
  for (const v of [...new Set(values)].sort()) select.add(new Option(title(v), v));
  return select;
}

export async function mountSources(root) {
  mounted.get(root)?.abort();
  const session = new AbortController();
  mounted.set(root, session);
  const {signal} = session;
  root.classList.add('ksrc');
  const note = node('span', 'count', 'Loading index…');
  const toggle = node('summary', 'toggle', node('span', '', 'Browse source'), note);
  const browser = node('details', 'browser', toggle);
  root.replaceChildren(browser);
  let index, files;
  try {
    index = await read('index.json', signal);
    files = checkIndex(index);
  } catch (error) {
    if (!signal.aborted) fail(root, 'Could not load the source index.', error, () => mountSources(root));
    return;
  }
  if (signal.aborted) return;
  const {revision, files: rows} = index;
  note.textContent = plural(rows.length, 'file') + ' · ' + revision.slice(0, 8);
  note.title = revision;
  const search = node('input', 'search');
  search.type = 'search';
  search.autocomplete = 'off';
  search.placeholder = 'File path or module';
  search.setAttribute('aria-label', 'Find a file or module');
  const group = filter('groups', 'group', rows.map(f => f.group));
  const tag = filter('tags', 'tag', rows.flatMap(f => f.tags));
  const clear = node('button', 'clear', 'Clear');
  clear.type = 'button';
  const total = node('span', 'matches');
  total.setAttribute('role', 'status');
  const list = node('nav', 'files');
  list.setAttribute('aria-label', 'Solver source files');
  const detail = node('div', 'detail');
  detail.setAttribute('role', 'region');
  detail.setAttribute('aria-label', 'Selected source');
  detail.tabIndex = -1;
  const status = node('div', 'status');
  status.setAttribute('role', 'status');
  const jump = node('button', 'jump', 'Skip to selected file');
  jump.type = 'button';
  jump.onclick = () => detail.focus();
  const left = node('div', 'left', node('div', 'bar', total, clear), jump, list);
  const right = node('div', 'right', status, detail);
  browser.append(node('div', 'scope', 'GitHub links require repository access and open in a new tab. ' +
    'The index shows where names occur. Solver support, test outcomes and proofs need separate evidence.'),
    node('div', 'filters', search, group, tag), node('div', 'grid', left, right));

  let selected, active, request;
  const links = rows.map(f => {
    const a = node('a', 'file', f.path);
    a.href = prefix + encodePath(f.path);
    return {a, f, key: [f.path, f.module, f.group, f.language, ...f.tags].join(' ').toLowerCase()};
  });
  function matches() {
    const words = search.value.toLowerCase().trim().split(/\s+/);
    const hits = links.filter(({f, key}) => (!group.value || f.group === group.value) &&
      (!tag.value || f.tags.includes(tag.value)) && words.every(w => key.includes(w)));
    total.textContent = hits.length + ' of ' + rows.length + ' files';
    clear.disabled = !search.value && !group.value && !tag.value;
    list.replaceChildren(...hits.map(h => h.a));
    list.scrollTop = 0;
    if (!hits.length) list.append(node('div', 'empty', 'No matches. Try a shorter name or clear the filters.'));
  }
  function reset() {
    search.value = group.value = tag.value = '';
    matches();
  }
  search.oninput = group.onchange = tag.onchange = matches;
  search.onkeydown = event => {
    if (event.isComposing || !['Enter', 'ArrowDown'].includes(event.key)) return;
    const first = list.querySelector('a');
    if (!first) return;
    event.preventDefault();
    first.focus();
    if (event.key === 'Enter') first.click();
  };
  clear.onclick = () => { reset(); search.focus(); };
  matches();

  function reveal() {
    if (!browser.open || !location.hash.startsWith(prefix)) return;
    detail.focus({preventScroll:true});
    const top = right.getBoundingClientRect().top;
    if (top < 0 || top > innerHeight * .72) right.scrollIntoView({block:'start'});
  }
  list.onclick = event => {
    const a = event.target.closest('a');
    if (a && a.hash === location.hash && !event.ctrlKey && !event.metaKey && !event.shiftKey) {
      event.preventDefault();
      reveal();
    }
  };
  async function select(path, navigate) {
    request?.abort();
    active?.removeAttribute('aria-current');
    selected = path;
    const f = files.get(path);
    const controller = new AbortController();
    request = controller;
    detail.removeAttribute('aria-busy');
    detail.inert = false;
    if (!f) {
      status.textContent = 'This source link is absent from the index. Choose a file.';
      detail.replaceChildren();
      if (navigate) reveal();
      return;
    }
    active = links.find(item => item.f === f).a;
    if (!list.contains(active)) reset();
    active.setAttribute('aria-current', 'page');
    const dy = active.getBoundingClientRect().top - list.getBoundingClientRect().top;
    if (dy < 0 || dy + active.offsetHeight > list.clientHeight) list.scrollTop += dy;
    detail.setAttribute('aria-busy', 'true');
    detail.inert = true;
    status.textContent = 'Loading ' + path + '…';
    try {
      const data = await read(f.detail, controller.signal);
      if (controller.signal.aborted) return;
      checkDetail(data, f);
      detail.replaceChildren(contents(revision, f, data));
      status.textContent = '';
    } catch (error) {
      if (controller.signal.aborted) return;
      status.textContent = '';
      fail(detail, 'Could not load ' + path + '.', error, () => select(path, false));
    } finally {
      if (!controller.signal.aborted) {
        detail.inert = false;
        detail.removeAttribute('aria-busy');
        if (navigate && document.activeElement !== search) reveal();
      }
    }
  }
  function route() {
    if (!location.hash.startsWith(prefix)) return;
    let path;
    try { path = decodeURIComponent(location.hash.slice(prefix.length)); }
    catch { path = ''; }
    browser.open = true;
    return select(path, true);
  }
  signal.addEventListener('abort', () => request?.abort());
  window.addEventListener('hashchange', route, {signal});
  browser.ontoggle = () => {
    if (browser.open && selected === undefined) select(rows[0].path, false);
  };
  if (location.hash.startsWith(prefix)) await route();
  else if (browser.open) await select(rows[0].path, false);
}
