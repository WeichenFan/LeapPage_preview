/* Home-only controller. Drawings adapted from static/ideas.js, using the paper edition's Pen. */
(() => {
  "use strict";
  const root = document.getElementById("ideas");
  if (!root || root.hasAttribute("data-ready") || document.documentElement.dataset.report !== "index") return;
  const $ = id => root.querySelector("#" + id);
  const drawings = new Map();
  // Private registration keeps the library's scope, observers and clock untouched.
  const scope = (canvas, draw) => drawings.set(canvas.id, draw);

  class FigurePen extends Pen {
    text(s, x, y, size = 14, color = DIM, opacity = 1, align = "left") {
      if (opacity < .01) return;
      const c = this.c;
      c.font = `400 ${size}px -apple-system,BlinkMacSystemFont,"Segoe UI",system-ui,sans-serif`;
      if ("letterSpacing" in c) c.letterSpacing = "0px";
      c.fillStyle = this.rgb(color, opacity);
      // Put the hill's moving annotation on the free side of its marker.
      if (c.canvas.id === "hill" && x > 0 && x + c.measureText(s).width > this.w) {
        x -= 32;
        align = "right";
      }
      c.textAlign = align;
      const available = align === "center" ? 2 * Math.min(x, this.w-x) : align === "right" ? x : this.w-x;
      const center = c.canvas.id === "loop" && x === this.w / 2 && y > this.h * .3 && y < this.h * .7;
      c.fillText(s, x, y, Math.max(1, center ? this.w * .65 : available));
    }
  }

  // The four ideas and the two whole systems. Numbers are measured results, movement of the loop is an illustration.
  const between = (t, a, b) => ease((t - a) / (b - a));

  // 1. A law travels around the loop until every gate opens.
  scope($("loop"), (g, t, w, H) => {
    const small = w < 520, cx = w / 2, cy = H * .47, rx = Math.min(w * .39, H * .66), ry = Math.min(H * .36, cy - (small ? 44 : 54)), f = small ? 13 : 16, T = 21, c = t % T;
    const stop = ["Request", "Law", "Program", "Tests", "Lean proof", "GPU code"], at = (k) => { const a = -Math.PI / 2 + k * Math.PI / 3; return [cx + rx * Math.cos(a), cy + ry * Math.sin(a)]; };
    g.thin(Array.from({ length: 91 }, (_, i) => { const a = i / 45 * Math.PI; return [cx + rx * Math.cos(a), cy + ry * Math.sin(a)]; }), WHITE, .22);
    // the story: refused at the tests, refused at the proof, then through all gates
    const run = [[0, 1.2, 0, 1], [1.2, 3.8, 1, 3], [3.8, 6.2, 3, 2, "a test case breaks it"], [6.2, 10, 2, 4], [10, 12.6, 4, 2, "one case is not covered"], [12.6, 18.2, 2, 5]];
    let pos = at(5), back = null, k = 5, done = c >= 18.2;
    for (const [a, b, i, j, why] of run) if (c >= a && c < b) { const u = clamp01((c - a) / (b - a)); if (why) { const go = between(u, .28, 1), p = at(i), q = at(j), m = [cx, cy]; pos = [0, 1].map((n) => (1 - go) ** 2 * p[n] + 2 * go * (1 - go) * m[n] + go * go * q[n]); back = [p, m, q, go, why, u]; k = i; } else { k = i + (j - i) * u; pos = at(k); } }
    if (back) { const [p, m, q, go, why, u] = back, trail = []; for (let i = 0; i <= 24; i++) { const v = go * i / 24; trail.push([0, 1].map((n) => (1 - v) ** 2 * p[n] + 2 * v * (1 - v) * m[n] + v * v * q[n])); } g.line(trail, AMBER, .9, 1.6); const a = Math.min(1, u * 5, (1 - u) * 5); g.text("refused", cx, cy - 4, f + 5, AMBER, a, "center"); g.text(why, cx, cy + f + 10, f + 5, WHITE, a, "center", true); }
    else if (!done) { const tail = []; for (let i = 0; i <= 14; i++) tail.push(at(Math.max(0, k - i * .035))); g.line(tail, BLUE, .8, 1.8); }
    const act = ['“Add a belt drive that can slip.”', 'An agent writes the equation', 'One time step as a program', 'Tests try to break it', 'Lean checks the proof', 'The GPU code is read back'];
    if (!back && !done) { const i = Math.floor(k + .3), a = clamp01((k + .3 - i) * 5) * clamp01((i + 1 - k - .3) * 5 + (k === 0 ? 1 : 0)); g.text(act[Math.min(5, i)], cx, cy + 5, small ? 17 : 22, WHITE, c < 1.2 ? c / 1.2 : a, 'center', true); }
    if (done) { const u = between(c, 18.2, 19.2), p = at(5), out = Math.min(1, (T - c) * 2); g.text("accepted", cx, cy - 4, f + 5, BLUE, u * out, "center"); g.text("into the library", cx, cy + f + 10, f + 5, WHITE, u * out, "center", true); pos = p; g.ring(p[0], p[1], 20 + 60 * between(c, 18.2, 20), BLUE, (1 - between(c, 18.2, 20)) * .9, 1.4); }
    stop.forEach((s, i) => {
      const p = at(i), lit = done || (!back && k >= i - .02 && (i <= k)) || (back && i <= k), bad = back && i === k && back[5] < .6, col = bad ? AMBER : lit ? BLUE : WHITE, r = small ? 17 : 24, b = lit ? 1 : .5;
      g.c.save(); g.c.globalCompositeOperation = "source-over"; g.c.beginPath(); g.c.arc(p[0], p[1], r, 0, 7); g.c.fillStyle = "#111416"; g.c.fill(); g.c.restore(); g.ring(p[0], p[1], r, col, b, 1.3);
      const q = r * .5, X = (x) => p[0] + x * q, Y = (y) => p[1] + y * q, L = (...a) => g.line(a.map(([x, y]) => [X(x), Y(y)]), col, b, 1);
      if (i === 0) { L([-1, -.7], [1, -.7], [1, .5], [-.2, .5], [-.7, 1], [-.6, .5], [-1, .5], [-1, -.7]); }
      if (i === 1) { L(...Array.from({ length: 21 }, (_, j) => [j / 10 - 1, -.8 * Math.sin(j / 20 * 6.28)])); L([-1, 0], [1, 0]); }
      if (i === 2) { L([-.8, -.8], [0, 0], [.8, -.8]); L([0, 0], [0, .9]); for (const [x, y] of [[-.8, -.8], [.8, -.8], [0, 0], [0, .9]]) g.dot(X(x), Y(y), 2.2, col, b); }
      if (i === 3) { g.ring(p[0], p[1], q * .7, col, b, 1); L([-1.1, 0], [-.35, 0]); L([.35, 0], [1.1, 0]); L([0, -1.1], [0, -.35]); L([0, .35], [0, 1.1]); }
      if (i === 4) { L([-.8, -.9], [0, .9], [.8, -.9]); L([-.5, -.15], [.5, -.15]); }
      if (i === 5) { L([-.65, -.65], [.65, -.65], [.65, .65], [-.65, .65], [-.65, -.65]); for (const o of [-.35, 0, .35]) { L([o, -1.1], [o, -.65]); L([o, .65], [o, 1.1]); L([-1.1, o], [-.65, o]); L([.65, o], [1.1, o]); } }
      g.text(s, p[0], p[1] + (i === 0 ? -r - 12 : r + f + 9), f, lit ? WHITE : DIM, 1, "center");
    });
    g.dot(pos[0], pos[1], 4.5, back ? AMBER : WHITE, 1);
  });

  // 2. What is proved for each of the 14 laws, and what is only tested.
  scope($("board"), (g, t, w, H) => {
    const small = w < 560, laws = ["Pendulum", "Belt drive", "Joint friction", "Wear", "Motor winding", "Melting bar", "Flyby", "Buoy", "Lead screw", "Piezo stack", "Suction cup", "Supercapacitor", "Warm spring", "Electric cooler"], cols = small ? [["Source"], ["Step"], ["GPU","code"], ["1-step","bound"], ["Real","GPU"]] : [["Published","equation"], ["Time","step"], ["GPU","code"], ["One-step","bound"], ["Real","GPU"]];
    const x0 = small ? (w < 340 ? 93 : 110) : 151, top = small ? 42 : 48, dy = (H - top - 14) / 14, dx = (w - x0) / 5, scan = (t * 3.2) % 26, f = small ? (w < 340 ? 10.5 : 12) : 15;
    cols.forEach((lines,j) => lines.forEach((s,i) => g.text(s, x0 + dx * (j + .5), top - 14 - (lines.length - 1 - i) * (small ? 12 : 16), Math.min(small ? 11 : 14, (dx-2) / (s.length*.58)), DIM, 1, "center")));
    laws.forEach((name, i) => {
      const y = top + dy * (i + .5), hot = Math.exp(-(((scan - i) / 1.1) ** 2)); g.text(name, 0, y + f * .35, f + 1, WHITE, .62 + .38 * hot); const known = [i === 0, true, true, i > 2, false];
      for (let j = 0; j < 4; j++) if (known[j] && known[j + 1]) g.line([[x0 + dx * (j + .5) + 9, y], [x0 + dx * (j + 1.5) - 9, y]], BLUE, .28 + .6 * hot, 1);
      known.forEach((k, j) => { const x = x0 + dx * (j + .5); if (k) { g.dot(x, y, small ? 3.4 : 4.6, BLUE, .8 + .2 * hot); } else g.ring(x, y, small ? 3.6 : 4.8, j === 4 ? AMBER : DIM, j === 4 ? .75 : .35, 1); });
    });
  });

  // 3. The same work on 1 to 32 cards, played in real time.
  scope($("race"), (g, t, w, H) => {
    const small = w < 568, S = [[1, 11.999861], [2, 6.011213], [4, 3.012561], [8, 1.577612], [16, .810763], [32, .430462]], c = t % 15.5, x0 = small ? 39 : 92, W = w - x0 - (small ? 58 : 84), top = 34, dy = H * (small ? .5 : .52) / 6, f = small ? 13 : 16;
    g.text(small ? "262,144 lifts in real time" : "The same 262,144 lifts, shown in real time", 0, 14, f, DIM);
    S.forEach(([n, s], i) => {
      const y = top + dy * (i + .55), u = clamp01(c / s), done = c >= s, b = Math.min(1, (15.5 - c) * 2); g.text(n + (small ? "×" : n > 1 ? " GPUs" : " GPU"), 0, y + f * .35, f, done ? WHITE : DIM); g.thin([[x0, y], [x0 + W, y]], WHITE, .1);
      // every small bar stands for one card's share of the work
      const cell = W / 32, on = Math.max(1, dy * .5); for (let k = 0; k < 32; k++) { const part = n === 32 ? u : clamp01(u * (32 / n) - (k % (32 / n))); if (part > .02) g.shape([[x0 + k * cell + 1, y - on / 2], [x0 + k * cell + 1 + (cell - 2) * part, y - on / 2], [x0 + k * cell + 1 + (cell - 2) * part, y + on / 2], [x0 + k * cell + 1, y + on / 2]], done ? BLUE : AMBER, (done ? .85 : .75) * b); }
      g.text(Math.min(c, s).toFixed(2) + " s", w, y + f * .35, f + 1, done ? WHITE : DIM, 1, "right");
    });
    // 36 comparisons with another GPU simulator: every dot right of the line means faster
    const R = [7.898, 5.031, 3.813, 2.061, 2.046, 2.197, 7.906, 7.884, 5.638, 2.801, 3.423, 3.661, 2.296, 3.386, 1.441, 2.035, 2.8, 1.339, 9.393, 6.092, 4.804, 3.236, 3.155, 3.227, 7.501, 9.699, 6.875, 3.519, 5.344, 5.097, 2.147, 5.477, 2.213, 2.01, 4.418, 2.005];
    const y1 = H - (small ? 46 : 54), hh = H - (top + dy * 6) - (small ? 104 : 120), X = (r) => 8 + Math.log(r / .85) / Math.log(11 / .85) * (w - 16); g.text(small ? "Speed against MuJoCo Warp" : "Speed against tuned MuJoCo Warp, 36 comparisons", 0, top + dy * 6 + (small ? 30 : 38), f, DIM);
    g.thin([[8, y1], [w - 8, y1]], WHITE, .28); for (const r of [1, 2, 3, 5, 10]) { g.thin([[X(r), y1], [X(r), y1 + 6]], WHITE, .4); g.text(r + "×", X(r), y1 + 26, f - 1, r === 1 ? AMBER : DIM, 1, "center"); } g.line([[X(1), y1], [X(1), y1 - hh]], AMBER, .8, 1);
    R.forEach((r, i) => { const u = between((t * .6) % 30, .1 + i * .03, .8 + i * .03), j = ((i * 7) % 12) / 11, x = X(1 + (r - 1) * u); g.dot(x, y1 - 10 - j * (hh - 16), small ? 2.4 : 3.2, BLUE, .9); });
  });

  // 4. The same grid of grasps at 45 N, scored in one world and in 2,048 worlds.
  scope($("hill"), (g, t, w, H) => {
    const P = [[.5596, .5986, .6118, .6045, .5884, .561, .5347, .478, .397], [.9121, .9155, .9097, .8955, .8735, .8477, .8232, .7476, .6133], [.9854, .9883, .9878, .9824, .9722, .9531, .9336, .8604, .7148], [.9272, .9272, .9253, .9121, .8945, .874, .8413, .7539, .6172], [.542, .5957, .6123, .6074, .5918, .5762, .5474, .4932, .3979]];
    const small = w < 570, c = t % 16, u = between(c, 3.4, 6) * (1 - between(c, 14.6, 16)), spin = .52 + .1 * Math.sin(t * .22), sc = Math.min(w * .36, (H - 68) * .48), f = small ? 13 : 16;
    const val = (a, b) => { const i = Math.min(3, Math.floor(a)), j = Math.min(7, Math.floor(b)), x = a - i, y = b - j; return mix(mix(P[i][j], P[i][j + 1], y), mix(P[i + 1][j], P[i + 1][j + 1], y), x); };
    const Z = (a, b) => mix(1, val(a, b), u), to = (a, b, z) => { const x = (b / 8 - .5) * 2, y = (a / 4 - .5) * 1.25, X = x * Math.cos(spin) - y * Math.sin(spin), Y = x * Math.sin(spin) + y * Math.cos(spin); return [w / 2 + X * sc * 1.02, H * .73 + Y * sc * .46 - (z - .35) * sc * 1.05]; };
    g.shape([to(0, 0, .35), to(0, 8, .35), to(4, 8, .35), to(4, 0, .35)], WHITE, .02); g.thin([to(0, 0, .35), to(0, 8, .35), to(4, 8, .35), to(4, 0, .35), to(0, 0, .35)], WHITE, .18);
    for (let a = 0; a <= 4.001; a += .25) { const l = []; for (let b = 0; b <= 8.001; b += .25) l.push(b); for (let k = 0; k < l.length - 1; k++) { const z = Z(a, l[k]); g.thin([to(a, l[k], z), to(a, l[k + 1], Z(a, l[k + 1]))], BLUE, .16 + .75 * mix(.45, ((z - .4) / .6) ** 2, u), 1); } }
    for (let b = 0; b <= 8.001; b += .5) for (let a = 0; a < 3.99; a += .25) { const z = Z(a, b); g.thin([to(a, b, z), to(a + .25, b, Z(a + .25, b))], BLUE, .12 + .6 * mix(.45, ((z - .4) / .6) ** 2, u), 1); }
    // a grasp that follows the slope finds the summit; on the flat plate it has no direction
    const steps = [[3.9, 7.9]]; for (let k = 0; k < 60; k++) { const [a, b] = steps[k], e = .12, da = val(Math.min(4, a + e), b) - val(Math.max(0, a - e), b), db = val(a, Math.min(8, b + e)) - val(a, Math.max(0, b - e)), n = Math.hypot(da, db) || 1, m = Math.min(.17, Math.max(.07, n * 3)); steps.push([Math.min(4, Math.max(0, a + da / n * m)), Math.min(8, Math.max(0, b + db / n * m))]); }
    const go = between(c, 6.4, 12) * 60 * (c > 14.8 ? 0 : 1), n = Math.floor(go), trail = steps.slice(0, n + 1).map(([a, b]) => to(a, b, Z(a, b) + .012)), s = steps[Math.min(60, n)], q = to(s[0], s[1], Z(...s) + .012);
    g.line(trail, GOLD, .9, 1.8); g.dot(q[0], q[1], small ? 4 : 5.5, GOLD, 1); g.ring(q[0], q[1], 10 + 5 * Math.sin(t * 3), GOLD, u < .5 ? .5 : .2, 1);
    const one = Math.max(0, 1 - u * 2.4), all = Math.max(0, u * 2.4 - 1.4); g.text("One world", 0, 20, f + 6, WHITE, one); g.text(small ? "Every grasp works. No direction." : "Every grasp of this grid works. There is no direction to learn.", 0, 48, f + 4, DIM, one, "left", true); g.text("2,048 worlds", 0, 20, f + 6, WHITE, all); g.text(small ? "Some grasps work more often." : "Some grasps work far more often. The slope shows the way.", 0, 48, f + 4, DIM, all, "left", true);
    g.text(Math.round(100 * Z(...s)) + (u > .5 ? " of 100 lifts" : " of 100"), q[0] + 16, q[1] - 10, f, GOLD, u > .9 ? 1 : 0);
  });

  // Two whole systems.
  scope($("press"), (g, t, w, H) => {
    // 500 presses with each controller: a filled dot is a press that worked
    const c = t % 12, cols = 25, gap = Math.min((w - 32) / 2 / cols, (H - 70) / 20), W = gap * (cols - 1), f = w < 340 ? 12 : w < 420 ? 13 : 16, offset = Math.max(0, (H - 64 - gap * 20) / 2);
    for (const [k, ok, name] of [[0, 340, "4.5 MHz, 6 bits"], [1, 500, "5 MHz, 8 bits"]]) { const x0 = k ? w - W - gap / 2 : gap / 2, n = Math.floor(500 * between(c, .3, 5)); const good = [], bad = [];
      for (let i = 0; i < n; i++) { const p = [x0 + (i % cols) * gap, offset + 52 + Math.floor(i / cols) * gap]; ((i * 337 + 71) % 500) < ok ? good.push(p) : bad.push(p); } g.specks(good, gap * .27, k ? BLUE : WHITE, .9); g.specks(bad, gap * .2, AMBER, .35);
      g.text(name, x0 - gap / 2, offset + 16, f, DIM); g.text(good.length + " of 500", x0 - gap / 2, offset + 40, f + 5, k ? BLUE : WHITE); }
  });
  scope($("doubt"), (g, t, w, H) => {
    // illustration: the estimate of a box, one motion tried in many versions of it
    const c = t % 10, cx = w / 2, floor = H * .84, s = Math.min(w * .13, H * .2), look = between(c, 6, 8.2) * (1 - between(c, 9.4, 10)), spread = mix(1, .28, look); g.thin([[w * .06, floor], [w * .94, floor]], WHITE, .4);
    for (let i = 0; i < 26; i++) { const a = Math.sin(i * 12.9898) * 43758.5453, b = Math.sin(i * 78.233) * 12345.678, r1 = a - Math.floor(a) - .5, r2 = b - Math.floor(b) - .5, x = cx + (r1 + r2 * .5) * s * 2.6 * spread, k = 1 + r2 * .5 * spread; g.thin([[x - s * k, floor], [x - s * k, floor - s * 1.5 * k], [x + s * k, floor - s * 1.5 * k], [x + s * k, floor]], BLUE, .16 + .2 * look, 1); }
    const y = mix(H * .1, floor - s * 1.25, between(c, .6, 3)), jaw = s * mix(2.4, 1.05, between(c, 3, 4.2) * (1 - between(c, 9.2, 10))); g.line([[cx, 30], [cx, y - s * .9]], WHITE, .9); g.line([[cx - jaw, y + s * .4], [cx - jaw, y - s * .9], [cx + jaw, y - s * .9], [cx + jaw, y + s * .4]], WHITE, .95, 1.6);
    g.text(look > .5 ? "looked again" : "one estimate, 128 variations", 0, 16, w < 420 ? 13 : 16, DIM);
  });

  const tabs = root.querySelector(".orbit-tabs");
  const controls = root.querySelector(".orbit-controls");
  const play = controls.querySelector(".orbit-play");
  const seek = controls.querySelector("input");
  const clock = controls.querySelector(".orbit-time");
  const motion = matchMedia("(prefers-reduced-motion: reduce)");
  // Duration and a representative frame. The first frame matches the original ring at Tests.
  const times = {loop:[21,8.5], board:[26/3.2,1.85], race:[15.5,12.5],
                 hill:[16,12.8], press:[12,6], doubt:[10,4.5]};
  const views = Array.from(tabs.children, (tab,i) => {
    const pane = $(tab.getAttribute("aria-controls"));
    const canvas = pane.querySelector("canvas");
    const [duration,stillTime] = times[canvas.id];
    return {tab,pane,canvas,draw:drawings.get(canvas.id),duration,stillTime,
            hash:canvas.id === "doubt" ? "doubt" : pane.id, index:i,
            t:motion.matches || i===0 ? stillTime : 0, pen:new FigurePen(canvas.getContext("2d"))};
  });
  const byHash = () => views.find(v => [v.hash,v.canvas.id].includes(location.hash.slice(1)));
  let active, inView = false, paused = motion.matches, frame = 0, last = null;
  const stamp = t => "0:" + String(Math.floor(t)).padStart(2,"0");

  function paint() {
    const {pen,draw,t,duration} = active;
    if (!pen.w || !pen.h) return;
    pen.clear();
    draw(pen,t,pen.w,pen.h);
    seek.value = t;
    seek.style.setProperty("--played", (100*t/duration) + "%");
    const label = stamp(t)+" / "+stamp(duration);
    if (clock.textContent !== label) clock.textContent = label;
  }

  function fit() {
    const {canvas,pen} = active;
    const w = canvas.clientWidth, h = canvas.clientHeight, dpr = Math.min(devicePixelRatio || 1,2);
    if (!w || !h) return;
    canvas.width = Math.round(w*dpr);
    canvas.height = Math.round(h*dpr);
    pen.size(w,h,dpr);
    paint();
  }

  function tick(now) {
    if (last !== null) active.t = (active.t + (now-last)/1000) % active.duration;
    last = now;
    paint();
    frame = requestAnimationFrame(tick);
  }

  function schedule() {
    cancelAnimationFrame(frame);
    last = null;
    play.dataset.running = String(!paused);
    play.setAttribute("aria-label",paused ? "Play animation" : "Pause animation");
    if (!paused && inView && !document.hidden) frame = requestAnimationFrame(tick);
  }

  const size = new ResizeObserver(fit);
  const visible = new IntersectionObserver(entries => {
    const entry = entries.filter(e => e.target === active.canvas).pop();
    if (!entry) return;
    inView = entry.isIntersecting;
    schedule();
  });

  function select(next, updateHash=false) {
    if (active !== next) {
      size.disconnect();
      visible.disconnect();
      inView = false;
      active = next;
      for (const v of views) {
        v.tab.setAttribute("aria-selected",String(v===active));
        v.tab.tabIndex = v===active ? 0 : -1;
        v.pane.hidden = v!==active;
      }
      active.canvas.parentElement.append(controls);
      play.setAttribute("aria-controls",active.canvas.id);
      seek.setAttribute("aria-controls",active.canvas.id);
      seek.max = active.duration;
      size.observe(active.canvas);
      visible.observe(active.canvas);
      fit();
      schedule();
    }
    if (updateHash && location.hash !== "#"+next.hash) {
      history.replaceState(history.state,"","#"+next.hash);
    }
  }

  function navigate() {
    const target = byHash();
    if (!target) return;
    select(target);
    // An initial fragment can point into a panel that was hidden at parse time.
    requestAnimationFrame(() => {
      if (target === byHash()) root.scrollIntoView({block:"start",behavior:"instant"});
    });
  }
  for (const v of views) {
    v.tab.addEventListener("click", () => select(v,true));
    v.tab.addEventListener("keydown", e => {
      if (e.altKey || e.ctrlKey || e.metaKey) return;
      const n = views.length;
      const idx = {ArrowLeft:(v.index+n-1)%n,ArrowRight:(v.index+1)%n,Home:0,End:n-1}[e.key];
      if (typeof idx!=="number") return;
      e.preventDefault();
      select(views[idx],true);
      views[idx].tab.focus({preventScroll:true});
    });
  }
  play.addEventListener("click", () => { paused = !paused; schedule(); });
  seek.addEventListener("input", () => {
    paused = true;
    active.t = Math.min(active.duration-.001,seek.valueAsNumber);
    schedule();
    paint();
  });
  motion.addEventListener("change", () => {
    paused = motion.matches;
    if (paused) views.forEach(v => { v.t = v.stillTime; });
    paint();
    schedule();
  });
  window.addEventListener("hashchange",navigate);
  document.addEventListener("visibilitychange",schedule);
  document.fonts?.ready.then(paint);
  root.dataset.ready = "";
  controls.hidden = tabs.hidden = false;
  select(byHash() || views[0]);
  if (byHash()) navigate();
})();
