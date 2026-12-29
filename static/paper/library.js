// The archive: one example for every law of the library. Drawings live in art.js, results in data/laws/.
(() => {
  const canvas = $("exhibit"), wall = $("wall"), pick = $("groups"); if (!canvas || !window.ARCHIVE) return;
  const list = ARCHIVE, cache = {}; let now = 0, data = null, group = "All", c = 0, was = 0, tour = false, paused = still, pending = 0; const LOOP = 11;
  const load = (id) => cache[id] ||= fetch(`static/data/laws/${id}.json?v=1227n`).then((r) => {
    if (!r.ok) throw new Error("Unavailable recording");
    return r.json();
  }).catch((err) => { delete cache[id]; throw err; });
  const cycle = $("cycle");
  $("archive-count").textContent = (list.length - 1) + " tasks, plus the Voyager flyby.";
  function controls() {
    cycle.textContent = paused ? "Play replay" : tour ? "Pause tour" : "Pause replay";
    cycle.hidden = still;
  }
  controls();
  cycle.addEventListener("click", () => { paused = !paused; tour = false; controls(); wake(); });

  // Each recorded world has a full time series. Interpolate only along that row.
  function poseAt(d, j, u) {
    const x = clamp01(u) * (d.t.length - 1), a = Math.floor(x), b = Math.min(d.t.length - 1, a + 1);
    const P = {};
    for (const k in d.poses) {
      const row = d.poses[k][j];
      P[k] = mix(row[a], row[b], x - a);
    }
    P.u = clamp01(u);
    P.v = d.knob.table[d.knob.chosen][0];
    P.lo = k => d.span[k][0];
    P.hi = k => d.span[k][1];
    P.f = k => (P[k] - P.lo(k)) / ((P.hi(k) - P.lo(k)) || 1);
    return P;
  }
  const guides = d => [d.goal, d.goal.upper].filter(g => g?.line != null);
  function ready(d) {
    if (d.span) return d;
    const span = {};
    for (const k in d.poses) {
      const rows = d.poses[k];
      if (rows.length !== d.shown.length || rows.some(row => !Array.isArray(row) || row.length !== d.t.length || !row.every(Number.isFinite))) {
        throw new Error("Incomplete trajectory recording");
      }
      let a = Infinity, b = -Infinity;
      for (const row of rows) for (const v of row) { a = Math.min(a, v); b = Math.max(b, v); }
      span[k] = [a, b];
    }
    d.span = span;
    const levels = guides(d).map(g => g.line).concat(d.paths.flat());
    d.low = Math.min(...d.lo, ...(d.lazy || []), ...levels);
    d.top = Math.max(...d.hi, ...(d.lazy || []), ...levels);
    return d;
  }
  async function open(i, keep, focus = false) {
    const it = list[i];
    if (!it) return;
    const request = ++pending;
    if (it.href) {
      const section = document.querySelector(it.href); if(!section){location.href="project-voyager.html"+it.href;return;}
      section.focus({preventScroll:true});
      section.scrollIntoView({behavior: still ? "instant" : "smooth"});
      return;
    }
    if (keep) { tour = false; paused = still; controls(); }
    let d;
    try { d = ready(await load(it.id)); }
    catch {
      if (request !== pending) return;
      paused = true; controls();
      $("archive-status").textContent = "Recording unavailable. Select this task again to retry.";
      $("archive-status").classList.remove("unseen");
      return;
    }
    if (request !== pending) return;
    $("archive-status").classList.add("unseen"); if(wall.children[i].hidden){ group="All"; [...pick.children].forEach((x,j)=>x.setAttribute("aria-pressed",j===0)); [...wall.children].forEach(x=>x.hidden=false); }
    now = i; data = d; c = 0;
    $("example").dataset.law = it.id;
    document.dispatchEvent(new CustomEvent("law-change", {detail: it.id}));
    [...wall.children].forEach((b,k) => { if (!list[k].href) b.setAttribute("aria-pressed", k === i); });
    const [choice] = d.knob.table[d.knob.chosen];
    const result = d.title + ". " + d.knob.name + " " + choice + " " + d.knob.unit + ". " + d.passed + " of " + d.rows + " trials reached the goal. " + d.inside + " curves stayed in the band.";
    canvas.setAttribute("aria-label", result + " " + d.label + " in " + d.unit + ". " + d.knob.table.map(([v,n]) => v + " " + d.knob.unit + ", " + n + " successes").join(". "));
    if (keep) $("archive-status").textContent = result;
    $("x-title").textContent = d.title; $("x-task").textContent = d.task; $("x-say").textContent = d.say; $("x-law").textContent = it.law; $("x-test").textContent = `${d.passed.toLocaleString("en")} of ${d.rows.toLocaleString("en")}`; $("x-set").textContent = `${d.inside.toLocaleString("en")} of ${d.rows.toLocaleString("en")}`; $("x-vary").textContent = `We vary ${d.varies}. ${d.source.replace(/^\w/, (x) => x.toUpperCase()).replace(/\.?$/, ".")}`;
    if (d.refused) $("x-vary").textContent += " The model refused a step in " + d.refused + " trials.";
    view.paint(); wake();
    if (focus) { $("example").focus({preventScroll:true}); $("example").scrollIntoView({block:"start"}); }
  }
  // unit pen: x from -1.6 to 1.6, y from -1 to 1 upwards
  const unit = (g, cx, cy, s, dim, ghost) => { const X = (x) => cx + x * s, Y = (y) => cy - y * s, p = (l) => l.map((q) => q && [X(q[0]), Y(q[1])]), f = (b) => (b ?? 1) * dim, put = ghost ? "thin" : "line"; return {
    ghost, s, A: AMBER, W: WHITE, B: BLUE, G: GOLD, D: DIM, line: (l, k = WHITE, b, w) => g[put](p(l), ghost ? BLUE : k, f(b), w), shape: (l, k = WHITE, b = .12) => ghost || g.shape(p(l), k, f(b)), dot: (x, y, r = .025, k = WHITE, b) => ghost || g.dot(X(x), Y(y), r * s, k, f(b)),
    ring: (x, y, r, k = WHITE, b, w) => ghost ? g.thin(Array.from({ length: 33 }, (_, i) => [X(x + r * Math.cos(i / 5.093)), Y(y + r * Math.sin(i / 5.093))]), BLUE, f(b)) : g.ring(X(x), Y(y), r * s, k, f(b), w),
    text: (t, x, y, k = DIM, at = "center", z = .085) => ghost || s < 45 || g.text(t, X(x), Y(y), Math.max(11, z * s), k, dim, at),
    arrow(x, y, dx, dy, k = AMBER, b) { const n = Math.hypot(dx, dy); if (n < .02) return; const e = [x + dx, y + dy], q = Math.min(.09, n * .5) / n, m = [-dy, dx]; this.line([[x, y], e], k, b); this.line([[e[0] - dx * q * 1 + m[0] * q * .55, e[1] - dy * q + m[1] * q * .55], e, [e[0] - dx * q - m[0] * q * .55, e[1] - dy * q - m[1] * q * .55]], k, b); },
    box(x, y, a, b, r = 0, k = WHITE, l) { const C = Math.cos(r), S = Math.sin(r); const o = [[-a, -b], [a, -b], [a, b], [-a, b], [-a, -b]].map(([u, v]) => [x + u * C - v * S, y + u * S + v * C]); this.shape(o, k, .07); this.line(o, k, l); },
    spring(x0, y0, x1, y1, n = 8, r = .07, k = WHITE, b) { const dx = x1 - x0, dy = y1 - y0, L = Math.hypot(dx, dy) || 1, o = [[x0, y0]]; for (let i = 0; i < n * 2; i++) { const u = (i + .5) / (n * 2), q = (i % 2 ? 1 : -1) * r; o.push([x0 + dx * u - dy / L * q, y0 + dy * u + dx / L * q]); } o.push([x1, y1]); this.line(o, k, b); },
    ground(y = -.8, a = -1.5, b = 1.5) { this.ghost || this.line([[a, y], [b, y]], DIM, .5, 1); }, wheel(x, y, r, a, k = WHITE, n = 3) { this.ring(x, y, r, k); for (let i = 0; i < n; i++) { const q = a + i * Math.PI * 2 / n; this.line([[x, y], [x + r * Math.cos(q), y + r * Math.sin(q)]], k, .6, 1); } this.dot(x, y, .02, k); } }; };
  window.unitPen = unit;
  // Keep the main and alternate drawings inside the panel with a single
  // transform per scene. Entries give the scale and canvas offsets in pen units.
  const artworkFrames = {
    pavement_rolling_drag: [0.92, -0.1, 0],
    cable_drag_bend_set: [0.83, -0.24, 0],
    piezo_stack: [0.99, 0, 0.12],
    zipper_slider_closure: [0.9, 0, -0.03],
    carpet_pile_wheel_drag: [0.93, -0.09, 0],
    dusty_fingertip_grip_loss: [1, 0, -0.36],
    psa_gel_adhesion: [0.89, 0, -0.17],
    drawer_offcenter_wedging_jam: [1, 0, -0.22],
    bistable_snap_latch: [1, 0.11, 0],
    heave_buoy: [0.74, 0, 0.61],
    cardboard_crease_crush: [0.81, 0, 0.28]
  };
  function framePen(id,g,x,y,s,dim,ghost) {
    const fit = artworkFrames[id];
    if (!fit) return unit(g,x,y,s,dim,ghost);
    return unit(g,x+s*fit[1],y+s*fit[2],s*fit[0],dim,ghost);
  }
  const draw = (g, d, cx, cy, s, u, ghosts) => { const f = ART[d.id]; if (!f) return; if (ghosts) for (let j = 1; j < d.shown.length; j++) f(framePen(d.id, g, cx, cy, s, .16, true), poseAt(d, j, u), u); f(framePen(d.id, g, cx, cy, s, 1, false), poseAt(d, 0, u), u); };
  const view = scope(canvas, (g, t, w, H) => {
    const dt = Math.min(.05, Math.max(0, t - was)); was = t; if (!data) return; if (!paused) c += dt;
    if (tour && !paused && c > LOOP) {
      const ids = list.map((_,i) => i).filter(i => !list[i].href && !wall.children[i].hidden);
      if (ids.length) open(ids[(ids.indexOf(now)+1) % ids.length]);
      c = 0;
    }
    const u = still ? .6 : clamp01((c % LOOP) / (LOOP - 2.4)), d = data, small = w < 720, aw = small ? w : w * .5, ah = small ? H * .5 : H, s = Math.min(aw / 3.3, ah / 2.25); draw(g, d, small ? w / 2 : aw / 2, ah * .5, s, u, true);
    // the curve that decides, with the set of all futures
    const f = small ? 12 : 15, px = small ? 6 : w * .56, pw = small ? w - 12 : w * .42, bars = small ? 62 : 96, ph = (small ? H * .5 : H) - bars - (small ? 64 : 92), py = (small ? H * .5 : 0) + 34, lo = d.low, hi = d.top, edge = d.goal.line != null ? f + 9 : 0, pad = (hi - lo) * Math.max(.06, edge / Math.max(1, ph - 2 * edge)) || 1, X = (i) => px + pw * i / (d.t.length - 1), Y = (v) => py + ph * (1 - (v - lo + pad) / (hi - lo + 2 * pad)), n = u * (d.t.length - 1), k = Math.floor(n);
    const cut = (a) => { const o = []; for (let i = 0; i <= k; i++) o.push([X(i), Y(a[i])]); if (k + 1 < a.length) o.push([X(n), Y(mix(a[k], a[k + 1], n - k))]); return o; };
    const whole = [...d.hi.map((v, i) => [X(i), Y(v)]), ...d.lo.map((v, i) => [X(i), Y(v)]).reverse()]; g.shape(whole, BLUE, .05); g.shape([...cut(d.hi), ...cut(d.lo).reverse()], BLUE, .16); g.thin(cut(d.hi), BLUE, .75, 1.2); g.thin(cut(d.lo), BLUE, .75, 1.2);
    if (d.lazy) { g.c.setLineDash([3, 5]); g.thin(cut(d.lazy), AMBER, .85, 1.3); g.c.setLineDash([]); }
    d.paths.slice(1).forEach((p) => g.thin(cut(p), WHITE, .22, .9)); g.line(cut(d.paths[0]), WHITE, .95, 1.5); const e = cut(d.paths[0]).pop(); g.dot(e[0], e[1], 3, WHITE);
    for (const guide of guides(d)) {
      const y = Y(guide.line);
      g.thin([[px, y], [px + pw, y]], GOLD, .8, 1);
      g.text(guide.text, px + pw, y + (guide.side.endsWith("above") ? f + 5 : -8), f, GOLD, 1, "right");
    }
    const num = (v) => { const a = Math.abs(v); return a >= 1e5 || (a && a < 1e-3) ? v.toExponential(1) : (+v.toPrecision(3)).toLocaleString("en", { maximumFractionDigits: 6 }); };
    g.thin([[px, py + ph], [px + pw, py + ph]], WHITE, .3); g.text(`${d.label}, ${d.unit}`, px, py - 14, f, DIM); g.text(num(hi), px + pw, py - 14, f - 1, DIM, .8, "right"); const now_t = mix(d.t[k], d.t[Math.min(d.t.length - 1, k + 1)], n - k) / d.tunit[1]; g.text(`${num(now_t)} ${d.tunit[0]}`, px + pw, py + ph + f + 8, f, DIM, 1, "right");
    // the choices that were tried
    const T = d.knob.table, by = py + ph + bars + (small ? 4 : 18), bh = bars - (small ? 30 : 40), bw = pw / T.length; T.forEach(([v, q], i) => { const x = px + i * bw, on = i === d.knob.chosen, y = by - bh * q / d.rows; g.thin([[x + 2, by], [x + bw - 4, by]], WHITE, .25); g.shape([[x + 2, y], [x + bw - 4, y], [x + bw - 4, by], [x + 2, by]], on ? BLUE : WHITE, on ? .75 : .2); g.text(num(v), x + bw / 2 - 1, by + f + 4, f - 1, on ? WHITE : DIM, 1, "center"); });
    g.text(`${d.knob.name}, ${d.knob.unit}`, px, by - bh - 9, f - 1, DIM);
  });
  list.forEach((it,i) => {
    const b = document.createElement("button"), v = document.createElement("canvas");
    b.title = it.title;
    b.setAttribute("aria-label", it.title + (it.href ? " — go to Voyager" : " — " + it.law));
    if(!it.href)b.setAttribute("aria-controls","example");
    v.setAttribute("aria-hidden","true"); b.append(v); wall.append(b);
    b.addEventListener("click", () => {if(!it.href)history.replaceState(null,"","#law/"+it.id);open(i,true,true);});
  });
  ["All", ...new Set(list.map(x => x.group))].forEach(name => {
    const b = document.createElement("button"); b.textContent = name;
    b.setAttribute("aria-pressed", name === group); pick.append(b);
    b.addEventListener("click", () => {
      ++pending;
      group = name;
      [...pick.children].forEach(x => x.setAttribute("aria-pressed", x === b));
      [...wall.children].forEach((x,i) => { x.hidden = name !== "All" && list[i].group !== name; });
      const first = list.findIndex((x,i) => !wall.children[i].hidden && !x.href);
      if (first < 0) {
        const link = list.findIndex((x,i) => !wall.children[i].hidden && x.href);
        if (link >= 0) open(link,true);
      } else if (wall.children[now].hidden || !data){history.replaceState(null,"","#law/"+list[first].id);open(first,true);}
    });
  });
  // Draw a few per frame, including after a resize or a filter reveals a tile.
  const icons = () => {
    const items = new Map([...wall.children].map((b,i) => [b.firstChild, list[i]]));
    const queue = new Set();
    function step() {
      let painted = 0;
      for (const v of queue) {
        queue.delete(v);
        const w = v.clientWidth, h = v.clientHeight, r = Math.min(2, devicePixelRatio || 1);
        if (!w || !h) continue;
        const it = items.get(v), f = ART[it.id];
        v.width = Math.round(w * r); v.height = Math.round(h * r);
        const p = new Pen(v.getContext("2d"));
        p.size(w, h, r); p.clear();
        if (f) f(framePen(it.id, p, w / 2, h / 2, Math.min(w / 3.5, h / 2.5), 1, false), {
          ...it.pose, u: it.at, v: it.v, lo: k => it.span[k][0], hi: k => it.span[k][1],
          f: k => (it.pose[k] - it.span[k][0]) / ((it.span[k][1] - it.span[k][0]) || 1)
        }, it.at);
        if (++painted === 3) break;
      }
      if (queue.size) requestAnimationFrame(step);
    }
    const observer = new ResizeObserver(entries => {
      if (!queue.size) requestAnimationFrame(step);
      for (const e of entries) queue.add(e.target);
    });
    for (const v of items.keys()) observer.observe(v);
  };
  let done = false; const start = new IntersectionObserver((e, o) => { if (e.some((x) => x.isIntersecting) && !done) { done = true; o.disconnect(); icons(); if (!data && !pending) open(Math.max(0, list.findIndex((x) => x.id === "suction_cup"))); } }, { rootMargin: "80% 0px" });
  start.observe(canvas); start.observe(wall);
  window.leapArchive = { hold: () => {tour = false; paused = true; controls();}, open: (id) => open(list.findIndex((x) => x.id === id), true), at: (u) => { c = u * (LOOP - 2.4); view.paint(); }, list };
})();
