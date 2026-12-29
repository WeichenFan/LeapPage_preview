(()=>{
const $=id=>document.getElementById(id);
// One small drawing engine for all figures of the page: glowing lines on black, drawn only while they are on screen.
const AMBER = [230, 196, 151], WHITE = [246, 240, 228], BLUE = [155, 194, 223], GOLD = [242, 202, 126], DIM = [184, 185, 180];
const still = matchMedia("(prefers-reduced-motion: reduce)").matches, mix = (a, b, u) => a + (b - a) * u, clamp01 = (u) => Math.min(1, Math.max(0, u)), ease = (u) => { u = clamp01(u); return u * u * (3 - 2 * u); };
class Pen {
  constructor(c) { this.c = c; }
  size(w, h, r) { this.w = w; this.h = h; this.c.setTransform(r, 0, 0, r, 0, 0); }
  clear() { const c = this.c; c.globalCompositeOperation = "source-over"; c.globalAlpha = 1; c.clearRect(0, 0, this.w, this.h); c.globalCompositeOperation = "lighter"; c.lineCap = c.lineJoin = "round"; }
  rgb(k, a) { return `rgba(${k[0]},${k[1]},${k[2]},${clamp01(a)})`; }
  path(p, shut) { const c = this.c; c.beginPath(); let on = false; for (const q of p) { if (!q) { on = false; continue; } on ? c.lineTo(q[0], q[1]) : c.moveTo(q[0], q[1]); on = true; } if (shut) c.closePath(); }
  glow(k, b, w) { const c = this.c; for (const [f, a] of [[4, .037], [2, .085], [1, .96]]) { c.lineWidth = w * f; c.strokeStyle = this.rgb(k, b * a); c.stroke(); } }
  line(p, k = WHITE, b = 1, w = 1.4) { if (b < .01 || p.length < 2) return; this.path(p); this.glow(k, b, w); }
  thin(p, k = WHITE, b = 1, w = 1) { if (b < .01 || p.length < 2) return; this.path(p); this.c.lineWidth = w; this.c.strokeStyle = this.rgb(k, b); this.c.stroke(); }
  shape(p, k = BLUE, b = .15) { if (b < .003) return; this.path(p, true); this.c.fillStyle = this.rgb(k, b); this.c.fill(); }
  ring(x, y, r, k = WHITE, b = 1, w = 1.4) { if (b < .01) return; this.c.beginPath(); this.c.arc(x, y, Math.max(0, r), 0, 7); this.glow(k, b, w); }
  dot(x, y, r, k = WHITE, b = 1) { if (b < .01) return; const c = this.c; for (const [f, a] of [[3.2, .08], [1.8, .2], [1, 1]]) { c.beginPath(); c.arc(x, y, r * f, 0, 7); c.fillStyle = this.rgb(k, b * a); c.fill(); } }
  specks(p, r, k, b) { if (b < .01) return; const c = this.c; c.fillStyle = this.rgb(k, b); c.beginPath(); for (const q of p) { c.moveTo(q[0] + r, q[1]); c.arc(q[0], q[1], r, 0, 7); } c.fill(); }
  text(s, x, y, size = 14, k = DIM, b = 1, at = "left", serif) { if (b < .01) return; const c = this.c; c.font = `400 ${size}px -apple-system,BlinkMacSystemFont,"Segoe UI",system-ui,sans-serif`; c.textAlign = at; c.fillStyle = this.rgb(k, b); if ("letterSpacing" in c) c.letterSpacing = "0px"; c.fillText(s, x, y); }
}
const scopes = [];
// draw(pen, seconds on screen, width, height)
function scope(canvas, draw) {
  const s = { canvas, draw, pen: new Pen(canvas.getContext("2d")), on: false, t: 0 }; scopes.push(s);
  s.fit = () => { const r = Math.min(2, devicePixelRatio || 1), w = canvas.clientWidth, h = canvas.clientHeight; if (!w || !h) return; canvas.width = Math.round(w * r); canvas.height = Math.round(h * r); s.pen.size(w, h, r); s.paint(); };
  s.paint = () => { if (!s.pen.w) return; s.pen.clear(); s.draw(s.pen, s.t, s.pen.w, s.pen.h); };
  new ResizeObserver(s.fit).observe(canvas); new IntersectionObserver((e) => { s.on = e[e.length - 1].isIntersecting; if (s.on) wake(); }, { rootMargin: "6% 0px" }).observe(canvas);
  return s;
}
let last = 0, running = false;
function wake() { if (!running) { running = true; last = performance.now(); requestAnimationFrame(tick); } }
function tick(now) { const d = Math.min(.05, (now - last) / 1000); last = now; let any = false; for (const s of scopes) if (s.on && !paused) { any = true; s.t += d; s.paint(); } if (any && !document.hidden) requestAnimationFrame(tick); else running = false; }
document.addEventListener("visibilitychange", () => { if (!document.hidden) wake(); });
document.fonts && document.fonts.ready.then(() => scopes.forEach((s) => s.paint()));

  const canvas = $("flight"), bar = $("hour"), beats = [...document.querySelectorAll(".beats button")], clock = $("hour-now"); if (!canvas) return;
  const LAST = 144, PLAY = [11, 10, 9, 12], REST = 1.8; let V = null, beat = 0, u = 0, h = 0, held = 0, seen = [1, 0, 0, 0], was = 0, inside = [];
  const at = (hour) => { let a = 0, b = V.h.length - 1; while (b - a > 1) { const m = (a + b) >> 1; V.h[m] <= hour ? a = m : b = m; } return [a, b, clamp01((hour - V.h[a]) / (V.h[b] - V.h[a]))]; };
  const get = (list, [a, b, f]) => list[a].map((x, i) => mix(x, list[b][i], f));
  function go(k) { beat = k; u = 0; held = 0; beats.forEach((b, i) => b.setAttribute("aria-pressed", i === k)); }
  function stamp(hour) { const t = new Date(Date.UTC(1979, 2, 2, 12) + hour * 36e5); return `${t.getUTCDate()} Mar 1979 · ${String(t.getUTCHours()).padStart(2, "0")}:${String(t.getUTCMinutes()).padStart(2,"0")} UTC`; }
  const show = scope(canvas, (g, t, w, H) => {
    if (!V) return; const dt = Math.min(.05, Math.max(0, t - was)); was = t;
    if (!paused && !bar.matches(":active")) { u += dt / PLAY[beat]; if (u > 1 + REST / PLAY[beat]) go((beat + 1) % 4); h = clamp01(u) * LAST; bar.value = h; }

    const goal = [beat === 0 ? 1 : 0, beat >= 1 ? 1 : 0, beat >= 2 ? 1 : 0, beat === 3 ? 1 : 0]; seen = seen.map((x, i) => x + (goal[i] - x) * Math.min(1, dt * 3 + (still ? 1 : 0)));
    clock.textContent = stamp(h); bar.setAttribute("aria-valuetext", clock.textContent);
    const small = w < 700, s = Math.min(w * .94 / 6500, H * (small ? .44 : .8) / 3000), cx = w / 2 - 50 * s, cy = H - (small ? 46 : 70) - 350 * s, P = (p) => [cx + p[1] * s, cy + p[0] * s];
    const i = at(h), here = get(V.p, i), q = P(here), path = V.p.map(P), k = i[0];
    // the way: what is done glows, what comes is faint
    g.thin(path, WHITE, .16); g.line([...path.slice(0, k + 1), q], WHITE, .85, 1.3);
    for (let j = 0; j <= LAST; j += 6) { const e = P(get(V.p, at(j))); g.dot(e[0], e[1], 1.6, WHITE, j <= h ? .9 : .16); }
    // Jupiter at its true size on this scale, with a thin lit edge
    const J = P([0, 0]), r = Math.max(3, 71.5 * s); g.shape(Array.from({ length: 40 }, (_, a) => [J[0] + r * Math.cos(a / 6.366), J[1] + r * Math.sin(a / 6.366)]), AMBER, .22); g.ring(J[0], J[1], r, AMBER, .95, 1.1);
    for (const f of [-.45, -.1, .3]) { const y = J[1] + f * r, x = r * Math.sqrt(1 - f * f); g.thin([[J[0] - x, y], [J[0] + x, y]], AMBER, .35); }
    g.text("Jupiter", J[0], J[1] - r - 9, small ? 13 : 16, AMBER, .9, "center");
    // gravity on the craft
    const d = Math.hypot(here[0], here[1]), pull = Math.min(1, 900 / d), v = [J[0] - q[0], J[1] - q[1]], n = Math.hypot(...v) || 1, reach = Math.min(n - r, 16 + 60 * pull);
    if (reach > 6) { const e = [q[0] + v[0] / n * reach, q[1] + v[1] / n * reach]; g.line([q, e], AMBER, .25 + .6 * pull, 1); }
    g.dot(q[0], q[1], 3.2, WHITE, 1); if (!small && h < 8) g.text("Voyager 1", q[0] + 14, q[1] + 5, 15, WHITE, .8);
    // speeds, seen from the planet and from the Sun
    const a = Math.max(0, seen[0] - seen[1] * 2), mx = w / 2 - 50 * s;
    if (a > .02) {
      const W = small ? w * .8 : Math.min(500, w * .4), hh = small ? H * .2 : H * .26, x0 = mx - W / 2, y0 = small ? H * .35 : H * .47, X = (j) => x0 + V.h[j] / LAST * W, Y = (z) => y0 - (z - 10) / 30 * hh;
      for (const [list, c, name, side] of [[V.vs, AMBER, "seen from the Sun", 0], [V.vj, WHITE, "seen from Jupiter", 1]]) {
        const now = mix(list[i[0]], list[i[1]], i[2]), pts = V.h.map((_, j) => [X(j), Y(list[j])]); g.thin(pts, c, .2 * a); g.line([...pts.slice(0, k + 1), [x0 + h / LAST * W, Y(now)]], c, .9 * a, 1.2);
        const tx = side ? x0 + W : x0; g.text(now.toFixed(1) + " km/s", tx, y0 - hh - (small ? 34 : 44), small ? 25 : 40, c, a, side ? "right" : "left"); g.text(name, tx, y0 - hh - (small ? 14 : 16), small ? 12 : 15, DIM, a, side ? "right" : "left");
      }
      g.thin([[x0, y0], [x0 + W, y0]], WHITE, .2 * a);
    }
    // the magnifying glass: all futures of this hour, their set, and the real flight
    const b = seen[1];
    if (b > .02) {
      const R = small ? Math.min(w * .36, H * .25) : Math.min((J[1] - r - 44) / 2, w * .22), lx = mx, ly = R + 14, L = get(V.L, i), m = get(V.m, i), big = (Math.hypot(L[0], L[1], L[2]) + Math.hypot(m[0], m[1])) * 1.28, z = R / big, Q = (p) => [lx + p[1] * z, ly + p[0] * z];
      const dir = Math.atan2(q[1] - ly, q[0] - lx), far = Math.hypot(q[0] - lx, q[1] - ly);
      if (far > R + 10) for (const o of [-1, 1]) { const f = dir + o * Math.acos(Math.min(1, (R - 3) / far)); g.thin([[lx + R * Math.cos(f), ly + R * Math.sin(f)], q], BLUE, .32 * b); }
      const c = g.c; c.save(); c.globalCompositeOperation = "source-over"; c.beginPath(); c.arc(lx, ly, R, 0, 7); c.fillStyle = `rgba(7,8,11,${.93 * b})`; c.fill(); c.clip(); c.globalCompositeOperation = "lighter";
      for (const f of [.33, .66]) g.ring(lx, ly, R * f, WHITE, .05 * b, .6); g.thin([[lx - R, ly], [lx + R, ly]], WHITE, .07 * b); g.thin([[lx, ly - R], [lx, ly + R]], WHITE, .07 * b);
      const e = Array.from({ length: 73 }, (_, j) => { const x = Math.cos(j / 36 * Math.PI), y = Math.sin(j / 36 * Math.PI); return Q([m[0] + L[0] * x, m[1] + L[1] * x + L[2] * y]); });
      if (seen[2] > .02) { g.shape(e, BLUE, .2 * seen[2] * b); g.line(e, BLUE, seen[2] * b, 1.6); }
      // each future with the last hours of its way
      const old = [at(Math.max(0, h - 3)), at(Math.max(0, h - 1.5)), i], dim = b * mix(.95, .42, seen[2]);
      for (let j = 0; j < 96; j++) g.thin(old.map((o) => Q(get([V.dev[o[0]][j], V.dev[o[1]][j]], [0, 1, o[2]]))), WHITE, dim * .3, .8);
      g.specks(V.dev[0].map((_, j) => Q(get([V.dev[i[0]][j], V.dev[i[1]][j]], [0, 1, i[2]]))), small ? 1.3 : 1.7, WHITE, dim);
      if (seen[3] > .02) { const hr = Math.min(LAST - 1, Math.floor(h)), f = h - hr, tail = V.real.slice(Math.max(0, hr - 5), hr + 1).map(Q), now = Q(get([V.real[hr], V.real[hr + 1]], [0, 1, f])); g.line([...tail, now], GOLD, .8 * seen[3], 1.4); g.dot(now[0], now[1], small ? 3 : 4, GOLD, seen[3]); }
      c.restore(); g.ring(lx, ly, R, WHITE, .75 * b, 1.2);
      const step = [50, 100, 200, 500, 1000, 2000, 5000].reduce((x, y) => y * z < R * .7 ? y : x), sy = ly + R * .74; g.thin([[lx - step * z / 2, sy], [lx + step * z / 2, sy]], WHITE, .8 * b); g.text(step.toLocaleString("en") + " km", lx, sy + (small ? 15 : 19), small ? 11 : 14, DIM, b, "center");
      if (seen[3] > .5) { const n = Math.max(1, Math.floor(h)); g.text(h < 1 ? "" : `${inside[n]} of ${n} hours inside`, lx, ly - R * (small ? .67 : .8), small ? 12 : 15, GOLD, seen[3], "center"); }
    }
  });
  const toggle = $("flight-play");
  let paused = still;
  const mode = () => {toggle.textContent=paused?"Play":"Pause";toggle.setAttribute("aria-label",paused?"Play flyby":"Pause flyby");};
  const render = () => {
    if (!paused) wake();
    show.paint();
  };
  const jump = k => {
    go(k);
    if (!paused) h=0;
    u=h/LAST;
    bar.value=h;
    seen=[k===0?1:0,k>=1?1:0,k>=2?1:0,k===3?1:0];
    render();
  };
  show.canvas.addEventListener("click",()=>jump((beat+1)%4));
  beats.forEach((b,i)=>b.addEventListener("click",()=>jump(i)));
  bar.addEventListener("input",()=>{
    h=Number(bar.value);u=h/LAST;
    paused=true;mode();render();
  });
  toggle.addEventListener("click",()=>{
    paused=!paused;
    if (!paused && h>=LAST) { h=0;u=0; }
    mode();render();
  });
  if(still){h=LAST;bar.value=LAST;u=1;}
  mode();
  new IntersectionObserver((e, o) => { if (!e.some((x) => x.isIntersecting)) return; o.disconnect(); fetch("static/data/voyager.json?v=1227n").then((r) => r.json()).then((d) => {
    V = d; let n = 0; inside = V.real.map((p, hr) => { const j = at(hr), L = get(V.L, j), m = get(V.m, j), x = (p[0] - m[0]) / L[0], y = (p[1] - m[1] - L[1] * x) / L[2]; if (hr && Math.hypot(x, y) <= 1) n++; return n; }); show.fit(); wake(); }).catch(()=>{
    const note=document.querySelector(".flight-status");
    note.textContent="Flight data unavailable. Reload the page to try again.";
    note.hidden=false;
    bar.disabled=toggle.disabled=true;
  }); }, { rootMargin: "100% 0px" }).observe(canvas);
  go(0);

})();
