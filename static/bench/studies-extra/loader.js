// One live study at a time. A closed study holds no video or WebGL context.
const studies = [["writing","Writing on paper","Compare pencil and ink under load."],["missions","Six missions","Replay a decision under uncertainty."],["crystal","Crystal vibrations","Follow motion through a solid."],["learning","Humanoid control","Track a speed command and inspect training checkpoints."],["servo","Servo braking","Compare policies as the load changes."],["policy-speed","Training time","Change the success threshold and compare time to reach it."]];
const nested = {"gt-history":"learning","limits":"missions"};
const root = document.getElementById('studies-extra');
const site = new URL('../../../', import.meta.url);
if (root && !root.dataset.replays) install();

function install() {
  root.dataset.replays = '1';
  const page = document.documentElement;
  const panels = new Map();
  const mode = () => page.dataset.theme === 'light' ? 'light' : 'dark';
  const attribute = s => s.replaceAll('&', '&amp;').replaceAll('"', '&quot;').replaceAll('<', '&lt;');
  const home = () => location.href.split('#')[0];
  function make(tag, cls, label) {
    const node = document.createElement(tag);
    node.className = cls;
    if (label) node.textContent = label;
    return node;
  }
  const title = make('h2', 'sx-title', 'Interactive studies');
  title.id = 'study-list-title';
  if (!root.hasAttribute('aria-label')) root.setAttribute('aria-labelledby', title.id);
  root.append(title);
  let active = null;

  // Preserve a user's place when the six-mission player opens a modal dialog.
  // Never detach and reparent the live frame, which would restart its playback.
  function project(view, open) {
    if (view.expanded === open) return;
    view.expanded = open;
    const {frame, slot} = view;
    if (open) {
      slot.style.minHeight = Math.ceil(slot.getBoundingClientRect().height) + 'px';
      view.blocked = [];
      for (let node = frame; node && node !== document.body; node = node.parentElement) {
        for (const peer of node.parentElement.children) {
          if (peer === node || peer.inert || !(peer instanceof HTMLElement) ||
              peer.matches('script,link,style,template')) continue;
          peer.inert = true;
          view.blocked.push(peer);
        }
      }
    } else {
      for (const peer of view.blocked) peer.inert = false;
      view.blocked = [];
      slot.style.minHeight = '';
    }
    page.classList.toggle('sx-locked', open);
    frame.classList.toggle('sx-full', open);
    if (!open) view.resize?.();
  }

  function close() {
    if (!active) return;
    const old = active;
    active = null;
    old.request.abort();
    old.size?.disconnect();
    old.modal?.disconnect();
    if (old.expanded) project(old, false);
    old.button.setAttribute('aria-expanded', 'false');
    old.slot.hidden = true;
    old.slot.replaceChildren();
  }

  function show(view) {
    if (view !== active) return;
    const {doc, frame, topic} = view;
    if (nested[topic] && doc) {
      const target = doc.getElementById(topic);
      if (!target) return;
      const detail = target.querySelector('details');
      if (topic === 'limits' && detail) detail.open = true;
      view.resize();
      requestAnimationFrame(() => {
        if (view !== active || view.topic !== topic) return;
        doc.documentElement.scrollTop = 0;
        target.tabIndex = -1;
        target.focus({preventScroll:true});
        const y = frame.getBoundingClientRect().top + target.getBoundingClientRect().top;
        scrollBy({top:y - 32, behavior:'instant'});
      });
    } else {
      view.button.scrollIntoView({block:'start', behavior:'instant'});
    }
  }

  function connect(view) {
    if (view !== active || view.doc) return;
    const {frame} = view;
    const doc = frame.contentDocument;
    if (doc?.documentElement.dataset.study !== view.key) return;
    const body = doc.getElementById('study-body');
    if (!body) return;
    view.doc = doc;
    doc.documentElement.dataset.theme = mode();
    view.resize = () => {
      if (view !== active || view.expanded) return;
      const height = Math.ceil(body.getBoundingClientRect().height) + 2;
      if (height > 2 && height !== view.height) {
        view.height = height;
        frame.style.height = height + 'px';
      }
    };
    view.size = new ResizeObserver(view.resize);
    view.size.observe(body);
    if (view.key === 'missions') {
      const sync = () => {
        if (view === active) project(view, doc.documentElement.classList.contains('in-terminal'));
      };
      view.modal = new MutationObserver(sync);
      view.modal.observe(doc.documentElement, {attributes:true, attributeFilter:['class']});
      sync();
    }
    doc.addEventListener('click', event => {
      const a = event.target.closest?.('a[href]');
      if (!a || event.defaultPrevented || event.button !== 0 || event.metaKey ||
          event.ctrlKey || event.shiftKey || event.altKey || view !== active) return;
      if (typeof a.href !== 'string' || !a.href.startsWith(home() + '#study/')) return;
      event.preventDefault();
      location.hash = a.hash;
      panels.get(nested[a.hash.slice(7)] || a.hash.slice(7))?.button.focus({preventScroll:true});
    });
    view.status.remove();
    frame.style.visibility = 'visible';
    view.resize();
    if (nested[view.topic]) show(view);
  }

  async function load(view) {
    const {key, request, slot, status} = view;
    try {
      const url = new URL(key + '.json', import.meta.url);
      if (key === 'missions') url.searchParams.set('v', 'jupiter2');
      if (url.origin !== location.origin) throw Error('origin');
      const response = await fetch(url, {signal:request.signal, redirect:'error', mode:'same-origin'});
      if (!response.ok) throw Error('unavailable');
      const panel = await response.json();
      if (view !== active) return;
      if (panel.key !== key || typeof panel.document !== 'string' ||
          !panel.document.includes('id="study-body"')) throw Error('wrong panel');
      const frame = make('iframe', 'sx-frame');
      view.frame = frame;
      frame.title = view.label;
      frame.style.visibility = 'hidden';
      frame.addEventListener('load', () => connect(view));
      frame.srcdoc = panel.document
        .replaceAll('@@MODE@@', mode())
        .replaceAll('@@SITE@@', () => attribute(site.href))
        .replaceAll('@@HOME@@', () => attribute(home()));
      slot.append(frame);
    } catch (error) {
      if (view !== active || request.signal.aborted) return;
      status.textContent = 'This study could not load. ';
      const retry = make('button', 'sx-retry', 'Try again');
      retry.type = 'button';
      retry.addEventListener('click', () => {
        view.button.focus({preventScroll:true});
        status.textContent = 'Loading study…';
        load(view);
      }, {once:true});
      status.append(retry);
    }
  }

  function route() {
    const match = /^#study\/([a-z-]+)$/.exec(location.hash);
    const topic = match?.[1];
    const key = nested[topic] || topic;
    const row = panels.get(key);
    if (!row) { close(); return; }
    if (active?.key === key) {
      active.topic = topic;
      show(active);
      return;
    }
    close();
    const status = make('p', 'sx-status', 'Loading study…');
    status.setAttribute('role', 'status');
    active = {...row, key, topic, status, request:new AbortController(), expanded:false};
    row.button.setAttribute('aria-expanded', 'true');
    row.slot.hidden = false;
    row.slot.append(status);
    show(active);
    load(active);
  }

  studies.forEach(([key, label, summary], i) => {
    const button = make('button', 'sx-choice');
    const slot = make('div', 'sx-slot');
    button.id = 'study-choice-' + key;
    button.type = 'button';
    slot.id = 'study-panel-' + key;
    button.setAttribute('aria-controls', slot.id);
    button.setAttribute('aria-expanded', 'false');
    const index = make('span', 'sx-index', String(i+1).padStart(2,'0'));
    index.setAttribute('aria-hidden', 'true');
    button.append(index, make('span', 'sx-label', label), make('span', 'sx-summary', summary));
    slot.setAttribute('role', 'region');
    slot.setAttribute('aria-labelledby', button.id);
    slot.hidden = true;
    panels.set(key, {button, slot, label});
    button.addEventListener('click', () => {
      if (active?.key === key) {
        close();
        history.replaceState(history.state, '', '#studies-extra');
        button.focus({preventScroll:true});
      } else {
        location.hash = 'study/' + key;
      }
    });
    const line = make('h3', 'sx-heading');
    line.append(button);
    root.append(line, slot);
  });
  new MutationObserver(() => {
    if (active?.doc) active.doc.documentElement.dataset.theme = mode();
  }).observe(page, {attributes:true, attributeFilter:['data-theme']});
  addEventListener('hashchange', route);
  route();
}
