// The pictures of the missions. Every line, point and set is read from a recorded simulation.
window.MISSIONS = (() => {
const AMBER = [1, .43, .085], HOT = [1, .82, .55], ICE = [.42, .7, 1], WHITE = [.95, .97, 1], RED = [1, .16, .05];
const clamp = (v, a = 0, b = 1) => Math.max(a, Math.min(b, v)), mix = (a, b, u) => a + (b - a) * u, mix3 = (a, b, u) => a.map((v, i) => mix(v, b[i], u)), ease = (u) => { u = clamp(u); return u * u * (3 - 2 * u); };
const num = (v, d = 0) => v.toFixed(d).replace(/\B(?=(\d{3})+(?!\d))/g, ",");
const orbit = (at, r, az, el) => [at[0] + r * Math.cos(el) * Math.cos(az), at[1] + r * Math.cos(el) * Math.sin(az), at[2] + r * Math.sin(el)];
// value of a list at a fractional place
const at = (a, x) => { x = clamp(x, 0, a.length - 1); const i = Math.min(a.length - 2, Math.floor(x)); return Array.isArray(a[0]) ? mix3(a[i], a[i + 1], x - i) : mix(a[i], a[i + 1], x - i); };
const place = (t, x) => { let a = 0, b = t.length - 1; while (b - a > 1) { const m = (a + b) >> 1; t[m] <= x ? a = m : b = m; } return a + clamp((x - t[a]) / (t[b] - t[a] || 1)); };
const band = (out, P, lo, hi, tt, c, s) => { for (let i = 0; i + 1 < tt.length; i++) { const a = P(i, lo[i]), b = P(i, hi[i]), e = P(i + 1, lo[i + 1]), f = P(i + 1, hi[i + 1]); for (const [p, q] of [[a, i], [b, i], [e, i + 1], [e, i + 1], [b, i], [f, i + 1]]) out.push([...p, tt[q], c, s]); } };
// moves the picture inside the frame, so that the briefing stays free
const aside = (V, dx = .4, dy = -.34, s = 1) => { if (V.W / V.H < 1) { dx = 0; dy = -.5; s = Math.min(1, s * 1.3); } for (let c = 0; c < 4; c++) { V.m[c * 4] = V.m[c * 4] * s + dx * V.m[c * 4 + 3]; V.m[c * 4 + 1] = V.m[c * 4 + 1] * s + dy * V.m[c * 4 + 3]; } };
const M = [];

const globe = (c, R, tilt = 0, n = 7) => { const L = [], ct = Math.cos(tilt), st = Math.sin(tilt), T = (x, y, z) => [c[0] + x, c[1] + y * ct - z * st, c[2] + y * st + z * ct, 0], K = 48; for (let i = 1; i <= n; i++) { const a = (i / (n + 1) - .5) * Math.PI, p = []; for (let k = 0; k <= K; k++) p.push(T(R * Math.cos(a) * Math.cos(k / K * 6.2832), R * Math.cos(a) * Math.sin(k / K * 6.2832), R * Math.sin(a))); L.push({ p }); } for (let i = 0; i < 6; i++) { const b = i / 6 * Math.PI, p = []; for (let k = 0; k <= K; k++) { const a = k / K * 6.2832; p.push(T(R * Math.cos(a) * Math.cos(b), R * Math.cos(a) * Math.sin(b), R * Math.sin(a))); } L.push({ p }); } return L; };
const circle = (c, R, tilt = 0, K = 160) => { const p = []; for (let k = 0; k <= K; k++) { const a = k / K * 6.2832; p.push([c[0] + R * Math.cos(a), c[1] + R * Math.sin(a) * Math.cos(tilt), c[2] + R * Math.sin(a) * Math.sin(tilt), 0]); } return { p }; };

// ---- slingshot
M.push({
  id: "slingshot", menu: "REACH SATURN", words: "VOYAGER JUPITER GRAVITY SLINGSHOT SPACE", title: ["REACH SATURN", "YOUR SPEED FALLS SHORT"], axis: "41 AIMS PAST JUPITER, NEAR TO FAR",
  futures: "FLIGHTS PAST JUPITER, EACH ONE SIMULATED", count: () => "41 AIMS. START POSITION AND SPEED DRAWN AGAIN IN EACH.", sets: ["41 ARRIVAL SETS BEFORE ANY CORRECTION.", "ONLY ONE OF THEM CONTAINS THE PLANET."],
  say: (d, q) => [q.k ? "MEETS SATURN IN " + num(q.k) + " OF " + num(q.n) + " FLIGHTS" : "MISSES SATURN IN ALL " + num(q.n) + " FLIGHTS", q.k ? "MEDIAN KICK: " + Math.round(q.kick) + " M/S. LIMIT: 100." : q.kick ? "MEDIAN KICK: " + num(q.kick) + " M/S. THE LIMIT IS 100." : "NO MEETING FOUND, EVEN WITH A LARGE KICK."],
  rule: "THE AIM MOST LIKELY TO ARRIVE WITH A SMALL KICK.", act: "JUPITER GIVES THE SPEED. THIS FLIGHT NEEDS A 23 M/S KICK.",
  result: (d) => ["SATURN REACHED", num(d.test.k) + " OF " + num(d.test.n) + " NEW FLIGHTS GET THERE", "WITHOUT THE KICK, " + num(d.set.fresh_inside) + " OF " + num(d.set.fresh_n) + " LAND IN THE SET", num(d.worlds_total) + " FUTURES IN " + d.seconds + " S ON ONE GPU", "ASSUMED START SPREAD, PERFECT KICK. THE REAL ONE STEERED TOO"],
  build(V, d) {
    const g = d.g, q = 1 / 130, J = [], real = [], F = [], R = 71.492 * q;
    g.jup.forEach((a, c) => a.forEach((f, w) => { const n = f.length - 1, p = f.map(([x, y], i) => [x * q, y * q, (w - 5.5) * .006, i / n]); J.push({ p, c }); if (c === d.chosen && w === 0) real.push({ p, c }); }));
    g.fan.forEach((a, c) => a.forEach((f) => F.push({ p: f.map(([x, y], i) => [x, y, 0, i / (f.length - 1)]), c })));
    const orbits = [circle([0, 0, 0], g.jupiter_orbit), circle([0, 0, 0], g.saturn_orbit), circle([0, 0, 0], 1, 0, 60)], sat = globe([0, 0, 0], .0603, .44, 5), ring = [.0745, .092, .105, .1175, .122, .1368].map((r) => circle([0, 0, 0], r, .44, 90));
    // the plane of arrival, one unit is a million km
    const E = [], fill = []; g.hull99.forEach(([x, y, a, b, w], c) => { const N = 40, t = w * Math.PI / 180, P = (i, m) => { const u = i / N * 6.2832; return [x + Math.cos(u) * a * m * Math.cos(t) - Math.sin(u) * b * m * Math.sin(t), y + Math.cos(u) * a * m * Math.sin(t) + Math.sin(u) * b * m * Math.cos(t)]; }; for (const m of [1, .7, .4]) E.push({ p: Array.from({ length: N + 1 }, (_, i) => { const [u, v] = P(i, m); return [u, 0, v, 0]; }), c }); for (let i = 0; i < N; i++) for (const [u, v] of [[x, y], P(i, 1), P(i + 1, 1)]) fill.push([u, 0, v, 0, c, 1]); });
    const pts = []; g.end.forEach((a, c) => a.forEach(([x, y]) => pts.push([x, 0, y, 0, c])));
    const no = g.without_jupiter.map(([x, y], i) => [x, y, 0, i / (g.without_jupiter.length - 1)]), way = (a) => a.map(([l, x, y], i) => [x, l * .16, y, i / (a.length - 1)]);
    const cross = []; for (let i = -10; i <= 10; i++) cross.push({ p: [[i * 50, 0, -60, 0], [i * 50, 0, 60, 0]] }); for (const z of [-60, 0, 60]) cross.push({ p: [[-500, 0, z, 0], [500, 0, z, 0]] });
    return { J: V.lines(J), real: V.lines(real), F: V.lines(F), planet: V.lines(globe([0, 0, 0], R, .05, 9)), orbits: V.lines(orbits), sun: V.points([[0, 0, 0, 0]]), sat: V.lines(sat), ring: V.lines(ring), E: V.lines(E), fill: V.faces(fill), pts: V.points(pts), cross: V.lines(cross), inb: V.lines([{ p: g.inbound.map((p, i) => [p[0], p[1], 0, i / 30]) }]), no: V.lines([{ p: no }]), kick: V.lines([{ p: way(g.act.approach_with_kick) }]), miss: V.lines([{ p: way(g.act.approach_without_kick) }]), way: way(g.act.approach_with_kick), track: V.lines([{ p: g.act.path_with_kick.map(([x, y], i) => [x, y, 0, i / 59]) }]) };
  },
  sun(V, G, d, S, b, r, az, el, look) {
    const g = d.g; V.look(orbit(look, r * 2.2, az, el), look, V.W / V.H < 1 ? r * .8 : r * 1.28, r * .72); if (S.step === 0) aside(V, .36, -.36, .8);
    V.drawLines(G.orbits, { col: AMBER, b: .34 * b, width: .8, flat: true }); V.drawPoints(G.sun, { col: HOT, b: 2.4 * b, width: 9, flat: true }); V.drawLines(G.inb, { col: HOT, b: .7 * b, width: 1.2, flat: true });
    const j = g.jupiter_at_pass, s = g.saturn_at_arrival; V.live([circle([j[0], j[1], 0], r * .012, 0, 20).p, circle([s[0], s[1], 0], r * .015, 0, 24).p], { col: WHITE, b, width: 1.4, flat: true });
    for (const [n, p] of [["JUPITER", j], ["SATURN", s]]) { const [x, y] = V.project([p[0], p[1], 0]); V.text(n, x + V.cell * 1.3, y - V.cell * .8, V.cell * (V.tube ? .9 : 1), WHITE, .75 * b); }
  },
  saturn(V, G, b, u, head) {
    V.drawFaces(G.fill, { col: ICE, b: .1 * b, wt: u }); V.drawLines(G.E, { col: ICE, b: .95 * b, width: 1.3, wt: u }); V.drawPoints(G.pts, { col: ICE, b: .75 * b, width: 1.8, wt: u }); V.drawLines(G.sat, { col: HOT, b: .8 * b, width: .8 }); V.drawLines(G.ring, { col: HOT, b: 1.1 * b, width: 1 });
    if (head) { V.drawLines(G.miss, { col: AMBER, b: .9 * b, width: 1.1, head, tail: .3, rest: .6 }); V.drawLines(G.kick, { col: WHITE, b: 1.4 * b, width: 1.7, head, tail: .3, rest: .7 }); }
  },
  draw(V, G, d, S) {
    const g = d.g, thin = V.W / V.H < 1, t = S.time, only = S.only(d.chosen, 1), near = (b, r, az, el, head, w, main) => { V.look(orbit([0, 0, 0], r * 2, az, el), [0, 0, 0], thin ? r * .85 : r * 1.35, r * .8); V.drawLines(G.planet, { col: HOT, b: .85 * b, width: .9 }); V.drawLines(G.J, { col: AMBER, b: b * main, width: .8, head, tail: .12, rest: .5, wt: w }); };
    if (S.step === 0) { const u = ease(t / 5.2); this.sun(V, G, d, S, .55, mix(12.5, 11, u), -1.5 + u * .15, 1.02, [0, 0, 0]); V.drawLines(G.no, { col: RED, b: .9, width: 1.5, head: clamp((t - 1) / 3), tail: .2, rest: .6, flat: true }); return; }
    if (S.step === 1) {
      const u = S.u, a = clamp(1 - (u - .5) / .08), b = ease((u - .53) / .1);
      if (a > 0) near(a, 1.6 * Math.exp(ease(u / .6) * 2.9), 1.9 + u * .5, .85, clamp((u - .02) / .42) * 1.02, S.wt, .85);
      if (b > 0) { const v = ease((u - .5) / .5); this.sun(V, G, d, S, b, mix(5, 12.5, v), -1.35 + v * .25, mix(.7, 1.02, v), [mix(g.jupiter_at_pass[0], -2, v), mix(g.jupiter_at_pass[1], 0, v), 0]); V.drawLines(G.F, { col: AMBER, b: 1.1 * b, width: 1, head: clamp((u - .58) / .36) * 1.02, tail: .12, rest: .6, wt: S.wt, flat: true }); }
      return;
    }
    if (S.step === 2) {
      const u = S.u, z = Math.exp(mix(Math.log(330), Math.log(1.75), ease((u - .22) / .62))), k = ease(u / .08); V.look([z * .5 * (1 - u) + .0, -z * 2.4, z * .8], [0, 0, 0], thin ? z * .9 : z * 1.45, z * .85); V.drawLines(G.cross, { col: AMBER, b: .16 * k, width: .7, flat: true });
      const no = S.where((i) => i !== d.chosen); for (let i = 0; i < 41; i++) no[i] *= 3; V.drawPoints(G.pts, { col: AMBER, b: 1 * k, width: 2.2, wt: no, flat: true }); V.drawLines(G.E, { col: AMBER, b: .7 * k, width: 1.1, wt: no, flat: true }); this.saturn(V, G, k, only, 0);
      if (z > 6) V.live([circle([0, 0, 0], z * .03, Math.PI / 2, 30).p], { col: WHITE, b: k, width: 1.4, flat: true }); return;
    }
    if (S.step === 3 || S.what) { this.sun(V, G, d, S, .8, 12, -1.1 + t * .02, .98, [-2, 0, 0]); const hit = S.focus >= 0 && S.good[S.focus], o = S.where((i) => !(hit && i === S.focus)); V.drawLines(G.F, { col: AMBER, b: 1.25, width: 1.5, head: 1.02, tail: 1, rest: 1, wt: o, flat: true }); if (hit) V.drawLines(G.F, { col: ICE, b: 1.4, width: 1.8, head: 1.02, tail: 1, rest: 1, wt: S.where((i) => i === S.focus), flat: true }); return; }
    const u = S.step === 5 ? 1 : S.part(4, 0, 1), a = clamp(1 - (u - .3) / .05), b = ease((u - .32) / .05) * clamp(1 - (u - .66) / .05), c = ease((u - .68) / .06) * (S.step === 5 ? .6 : 1);
    if (a > 0) { const h = ease(u / .34); near(a, mix(9, 4.2, h), 2.2 + u * 1.3, .5, 9, S.only(d.chosen, .22), .5); V.drawLines(G.real, { col: WHITE, b: 1.5 * a, width: 2, head: .12 + h * .76, tail: .12, rest: .35 }); }
    if (b > 0) { const h = clamp((u - .33) / .35); this.sun(V, G, d, S, b, 10.5, -1.2 + u * .3, .85, [-3.4, 1, 0]); V.drawLines(G.track, { col: WHITE, b: 1.5 * b, width: 2, head: h, tail: .15, rest: .55, flat: true }); }
    if (c > 0) { const h = S.step === 5 ? 1.02 : clamp((u - .7) / .29), z = mix(2.6, 1.15, ease((u - .7) / .3)); V.look([z * 1.1, -z * 2.6, z * .75], [0, 0, 0], thin ? z * .95 : z * 1.55, z * .9); this.saturn(V, G, c, only, .25 + h * .77); }
  }
});

// ---- whip
M.push({
  id: "whip", menu: "BREAK THE SOUND BARRIER", words: "WHIP CRACK SPEED OF SOUND", title: ["BREAK THE SOUND BARRIER", "BY HAND"], axis: "HAND SPEED, SLOW TO FAST",
  futures: "WHIPS, EACH ONE SIMULATED", count: (d) => d.candidates.length + " HAND SPEEDS. WHIP AND HAND MOTION VARY.", setHead: "TIP SPEED BANDS", sets: ["PEAK TIMES DIFFER BETWEEN WHIPS.", "BLUE BARS PASS THE CRACK TEST."],
  say: (d, q) => ["PASSES 343.2 M/S IN " + num(q.k) + " OF " + num(q.n) + " WORLDS", q.pass ? "IT WORKS, BUT A GENTLER HAND IS ENOUGH." : "TOO OFTEN TOO SLOW, OR THE WHIP TEARS FIRST."],
  rule: "THE GENTLEST HAND THAT PASSES THE 99 % RULE.", act: "BLUE: WHERE THE WHIP CAN BE. IT BURSTS OPEN AT THE CRACK.",
  result: (d) => ["SOUND BARRIER BROKEN", num(d.test.k) + " OF " + num(d.test.n) + " NEW WHIPS CRACK AT " + d.candidates[d.chosen].label.toUpperCase(), num(d.set.inside) + " OF " + num(d.set.n_test) + " STAYED INSIDE THE SET ALL THE TIME", num(d.worlds_total) + " FUTURES, " + d.nodes + " POINTS PER WHIP", "ASSUMED SPREAD. THE TIP OFTEN TEARS RIGHT AFTER THE CRACK"],
  build(V, d) {
    const g = d.g, n = d.candidates.length, Y = (i) => (i - (n - 1) / 2) * .72, S = g.goal, Z = (v) => v / S * 1.7, L = [], F = [], E = [];
    g.speed.forEach((q, i) => { const T = q.t_ms[q.t_ms.length - 1], X = (t) => t / T * 10 - 5, tt = q.t_ms.map((t) => t / T); q.samples.forEach((v) => L.push({ p: v.map((h, k) => [X(q.t_ms[k]), Y(i), Z(h), tt[k]]), c: i })); band(F, (k, h) => [X(q.t_ms[k]), Y(i), Z(h)], q.t_ms.map(() => 0), q.hi, tt, i, 1); for (const w of [q.lo, q.hi]) E.push({ p: w.map((h, k) => [X(q.t_ms[k]), Y(i), Z(h), tt[k]]), c: i }); });
    const wall = []; for (let i = 0; i <= 10; i++) wall.push({ p: [[i - 5, Y(0) - .5, 1.7, 0], [i - 5, Y(n - 1) + .5, 1.7, 0]] }); for (let i = 0; i < n; i++) wall.push({ p: [[-5, Y(i), 1.7, 0], [5, Y(i), 1.7, 0]] });
    // the whips of many worlds, one behind the other
    const k = 2.3, ghosts = [], G = g.ghosts, m = G.xz.length, tf = G.t_ms.length - 1; G.xz.forEach((w, i) => w.forEach((f, j) => ghosts.push({ p: f.map(([x, z]) => [x * k, (i - (m - 1) / 2) * .34, z * k, j / tf]), c: j })));
    // the outer edge of the union of all circles, with circles in between so that it is smooth
    const tube = g.tube.centre.map((f, j) => { const o = []; f.forEach(([x, z], i) => { const r = Math.max(g.tube.radius[j][i], .006), n = f[i + 1], N = n ? 5 : 1; for (let q = 0; q < N; q++) o.push(n ? [mix(x, n[0], q / N), mix(z, n[1], q / N), mix(r, Math.max(g.tube.radius[j][i + 1], .006), q / N)] : [x, z, r]); });
      const out = []; o.forEach(([x, z, r], i) => { const M = 72, pt = (a) => [x + r * Math.cos(a / M * 6.2832), z + r * Math.sin(a / M * 6.2832)]; let run = []; const end = () => { if (run.length > 1) out.push({ p: run }); run = []; }; for (let a = 0; a < M; a++) { const c = pt(a + .5); if (o.some((v, w) => w !== i && Math.hypot(c[0] - v[0], c[1] - v[1]) < v[2] * .999)) { end(); continue; } const [p, q] = [pt(a), pt(a + 1)].map((v) => [v[0] * k, 0, v[1] * k, 0]); if (!run.length) run.push(p); run.push(q); } end(); }); return V.lines(out); });
    const xs = g.whip.xz.flat().map((p) => p[0]), zs = g.whip.xz.flat().map((p) => p[1]), mid = [(Math.min(...xs) + Math.max(...xs)) / 2 * k, 0, (Math.min(...zs) + Math.max(...zs)) / 2 * k], half = [(Math.max(...xs) - Math.min(...xs)) / 2 * k, (Math.max(...zs) - Math.min(...zs)) / 2 * k];
    const ip = Math.round(place(g.whip.t_ms, g.whip.pass_ms)), pass = g.whip.xz[ip][g.whip.xz[ip].length - 1].map((v) => v * k);
    return { pass, L: V.lines(L), F: V.faces(F), E: V.lines(E), wall: V.lines(wall), ghosts: V.lines(ghosts), one: V.lines(ghosts.slice(0, tf + 1)).n / (tf + 1), tf, tube, k, mid, half };
  },
  field(V, G, d, S, b) {
    const thin = V.W / V.H < 1, u = S.ease(1, .45, 1), g = S.ease(2, .05, .7), r = 1 - .26 * S.gone, n = d.candidates.length, at0 = [0, S.focus < 0 ? 0 : (S.focus - (n - 1) / 2) * .72 * .8 * S.gone, 1.1];
    V.look(orbit(at0, 16, mix(-1.9, -1.15, u) + S.time * .012, mix(.12, .4, u) + .1 * g), at0, (thin ? 5.8 : 7.6) * r, 3.4 * r);
    const head = S.part(1, .5, .98) * 1.02, ok = S.where((i) => S.good[i]), no = S.where((i) => !S.good[i]);
    V.drawLines(G.wall, { col: WHITE, b: .2 * b, width: .8 }); V.drawLines(G.L, { col: AMBER, b: mix(.9, .22, g) * b, width: .8, head, tail: .08, rest: .6, wt: S.wt });
    V.drawFaces(G.F, { col: ICE, b: .05 * g * b, wt: ok }); V.drawFaces(G.F, { col: AMBER, b: .045 * g * b, wt: no }); V.drawLines(G.E, { col: ICE, b: .8 * g * b, width: 1.1, wt: ok }); V.drawLines(G.E, { col: AMBER, b: .55 * g * b, width: .9, wt: no });
  },
  draw(V, G, d, S) {
    const thin = V.W / V.H < 1, g = d.g, u1 = S.u, a = S.step < 1 ? 0 : S.step === 1 ? clamp(1 - (u1 - .44) / .06) : 0;
    if (S.step === 1 && a > 0) { const h = clamp(u1 / .46), j = h * G.tf, r = 9, az = -2.05 + u1 * 1.1; V.look(orbit(G.mid, r, az, .16 + u1 * .4), G.mid, thin ? G.half[0] * 1.1 : Math.max(G.half[0] * 1.15, 4.4), G.half[1] * 1.12); const w = new Float32Array(64); for (let i = 0; i <= G.tf; i++) { const e = j - i; w[i] = e < 0 ? 0 : Math.exp(-e * .55) + .03; } V.drawLines(G.ghosts, { col: AMBER, b: 1 * a, width: 1, wt: w }); }
    if (S.step < 4 && S.step > 0 || S.what) { const b = S.step === 1 ? ease((u1 - .47) / .06) : 1; if (b > 0) this.field(V, G, d, S, b); return; }
    const intro = S.step === 0, F = g.whip, u = S.step === 5 ? 1 : intro ? clamp(S.t, 0, 12) * .04 : S.part(4, 0, .97), N = F.xz.length - 1, f = u * N, i = Math.min(N - 1, Math.floor(f)), P = F.xz[i].map((p, k) => [mix(p[0], F.xz[i + 1][k][0], f - i) * G.k, 0, mix(p[1], F.xz[i + 1][k][1], f - i) * G.k]), t = mix(F.t_ms[i], F.t_ms[i + 1], f - i), b = S.step === 5 ? .6 : intro ? .75 * ease(S.t / 2.4) : 1, z = 1 - .06 * ease(u / .7);
    const px = P.map((p) => p[0]), pz = P.map((p) => p[2]), eye = intro ? G.mid : [(Math.min(...px) + Math.max(...px)) / 2 + .5, 0, (Math.min(...pz) + Math.max(...pz)) / 2 - .1]; V.look(orbit(eye, 9, -1.72 + u * .35, .1 + .12 * u), eye, Math.max(G.half[0] * 1.12, thin ? 1 : 4.4) * z, G.half[1] * 1.15 * z);
    if (intro) aside(V, .2, -.5); const j = Math.round(place(g.ghosts.t_ms, t)), w = new Float32Array(64); w[Math.min(j, G.tf)] = 1; if (!intro) V.drawLines(G.ghosts, { col: AMBER, b: .2 * b, width: .7, wt: w }); if (!intro) V.drawLines(G.tube[Math.min(j, G.tf)], { col: ICE, b: .9 * b * (S.step === 5 ? .35 : 1), width: 1.2 });
    for (let q = 14; q > 0; q--) if (i - q >= 0) V.live([F.xz[i - q].map((p) => [p[0] * G.k, 0, p[1] * G.k])], { col: AMBER, b: .34 * b * (1 - q / 15), width: .8 }); V.live([P], { col: WHITE, b: 1.6 * b, width: 2.1 });
    const e = P[P.length - 1], past = t - F.pass_ms; if (past > 0) { const rr = 343 * past / 1000 * G.k, R = []; for (let q = 0; q < 5; q++) { const m = rr - q * .1; if (m > .02 && m < 9) R.push(circle([G.pass[0], 0, G.pass[1]], m, Math.PI / 2, 60).p); } V.live(R, { col: ICE, b: 1.2 * b * Math.exp(-rr * .22), width: 1.6 }); }
    const v = mix(F.tip_speed[i], F.tip_speed[i + 1], f - i), [x, y] = V.project(e); if (S.step === 4) V.text(num(v) + " M/S", clamp(x + V.cell * 1.5, 0, V.W - V.cell * 14), clamp(y - V.cell * 3, V.cell * 9, V.H * .8), V.cell * (V.tube ? 1 : 1.5), past > 0 ? ICE : HOT, 1.1);
  }
});

// ---- arch
M.push({
  id: "arch", menu: "OUTLAST THE EARTHQUAKE", words: "ARCH STONE BUILD EARTHQUAKE", title: ["BUILD THE THINNEST ARCH", "THAT SURVIVES THE EARTHQUAKE"], axis: "THICKNESS, 120 TO 300 MM",
  futures: "EARTHQUAKES, EACH ONE SIMULATED", count: (d) => d.candidates.length + " ARCHES. EACH WORLD HAS ANOTHER QUAKE AND OTHER STONES.", sets: ["WHERE THE TOP STONE CAN GO, FOR EACH ARCH.", "BLUE ARCHES KEEP STANDING."],
  say: (d, q) => ["STANDS IN " + num(q.k) + " OF " + num(q.n) + " EARTHQUAKES", q.pass ? "IT STANDS, BUT A THINNER ARCH IS ENOUGH." : "TOO THIN. TOO MANY QUAKES BRING IT DOWN."],
  rule: "THE THINNEST ARCH THAT PASSES THE 99 % RULE.", act: "FRONT: 220 MM IN A HARD QUAKE. BEHIND: 120 MM.",
  result: (d) => ["THE ARCH STANDS", num(d.test.k) + " OF " + num(d.test.n) + " NEW EARTHQUAKES SURVIVED", num(d.set.inside) + " OF " + num(d.set.n_test) + " PEAK POSITIONS INSIDE THE SET", num(d.worlds_total) + " FUTURES, 15 STONES, NO MORTAR", "RIGID STONES, SHAKING ONLY SIDEWAYS, PEAK 0.3 G"],
  stone(p, c, y0, dep, s = 1) { const [x, z, a] = p, co = Math.cos(a), si = Math.sin(a), q = c.map(([u, w]) => [x + (u * co + w * si) * s, z + (-u * si + w * co) * s]), f = q.map((v) => [v[0] * 3, y0 - dep, v[1] * 3]), b = q.map((v) => [v[0] * 3, y0 + dep, v[1] * 3]); return [[...f, f[0]], [...b, b[0]], ...f.map((v, i) => [v, b[i]])]; },
  build(V, d) {
    const g = d.g, n = d.candidates.length, Y = (i) => (i - (n - 1) / 2) * 1.5, A = [], P = [], W = [], E = [], F = [];
    d.candidates.forEach((q, i) => { const c = g.corners[i], r = g.laid[i]; for (let j = 0; j < 15; j++) { const a = (j - 7) * Math.PI / 15; for (const p of this.stone([r * Math.sin(a), r * Math.cos(a), a], c, Y(i), .5)) A.push({ p: p.map((v) => [...v, i / n * .5]), c: i }); }
      const [ex, ez, ea, eb, ew] = g.sets[i], K = 40, pt = (k, m) => { const u = k / K * 6.2832, x = Math.cos(u) * ea * m, z = Math.sin(u) * eb * m; return [(ex + x * Math.cos(ew) - z * Math.sin(ew)) * 3, Y(i) - .52, (ez + x * Math.sin(ew) + z * Math.cos(ew)) * 3]; }; E.push({ p: Array.from({ length: K + 1 }, (_, k) => [...pt(k, 1), 0]), c: i }); for (let k = 0; k < K; k++) for (const v of [pt(0, 0), pt(k, 1), pt(k + 1, 1)]) F.push([...v, 0, i, 1]);
      g.worst[i].forEach(([x, z]) => W.push([x * .003, Y(i) - .52, (r + z * .001) * 3, 0, i])); });
    for (const a of g.paths) for (const w of a.paths) for (let s = 0; s < 3; s++) P.push({ p: w.d.map((v, k) => [(a.laid[s][0] + v[s * 2] * .001) * 3, Y(a.index) - .5 + s * .02, (a.laid[s][1] + v[s * 2 + 1] * .001) * 3, k / 110]), c: a.index });
    const floor = []; for (let i = -8; i <= 8; i++) floor.push({ p: [[i, Y(0) - 3, -.02, 0], [i, Y(n - 1) + 3, -.02, 0]] }); for (let i = -7; i <= 7; i++) floor.push({ p: [[-8, i * 1.5, -.02, 0], [8, i * 1.5, -.02, 0]] });
    return { A: V.lines(A), P: V.lines(P), W: V.points(W), E: V.lines(E), F: V.faces(F), floor: V.lines(floor), Y };
  },
  draw(V, G, d, S) {
    const thin = V.W / V.H < 1, g = d.g;
    const intro = S.step === 0; if (!intro && (S.step < 4 || S.what)) {
      const u = S.ease(1, 0, 1), s = S.ease(2, .05, .7), r = 1 - .42 * S.gone, c = [0, S.focus < 0 ? 0 : G.Y(S.focus) * S.gone, 1.7], q = Math.sin(S.time * 9) * .05 * (S.step === 1 ? Math.sin(Math.PI * S.u) : 0);
      V.look(orbit([c[0] + q, c[1], c[2]], 17, mix(-1.5, -.98, u) + S.time * .01, mix(.05, .3, u)), [c[0] + q, c[1], c[2]], (thin ? 5.6 : 7.8) * r, 3.7 * r);
      const ok = S.where((i) => S.good[i]), no = S.where((i) => !S.good[i]); V.drawLines(G.floor, { col: AMBER, b: .1, width: .7 });
      V.drawLines(G.A, { col: s > 0 ? ICE : HOT, b: .42, width: .9, head: S.part(1, 0, .4) * .6, tail: .1, rest: .75, wt: s > 0 ? ok : S.wt }); if (s > 0) V.drawLines(G.A, { col: AMBER, b: .4, width: .9, wt: no });
      V.drawLines(G.P, { col: RED, b: mix(1, .4, s), width: .9, head: S.part(1, .3, .98) * 1.02, tail: .06, rest: .6, wt: S.wt });
      V.drawPoints(G.W, { col: RED, b: .9 * s, width: 2, wt: no }); V.drawPoints(G.W, { col: ICE, b: .9 * s, width: 2, wt: ok }); V.drawFaces(G.F, { col: AMBER, b: .03 * s, wt: no }); V.drawLines(G.E, { col: AMBER, b: .6 * s, width: 1, wt: no }); V.drawFaces(G.F, { col: ICE, b: .2 * s, wt: ok }); V.drawLines(G.E, { col: ICE, b: 1.2 * s, width: 1.4, wt: ok }); return;
    }
    const u = S.step === 5 ? 1 : intro ? 0 : S.part(4, .02, .96), f = u * 129, i = Math.min(128, Math.floor(f)), b = S.step === 5 ? .65 : intro ? .75 * ease(S.t / 2.4) : 1, one = (w, c, y, col, bb, width) => { const x = mix(w.ground[i], w.ground[i + 1], f - i), L = []; w.frames[i].forEach((p, j) => { const q = w.frames[i + 1][j]; L.push(...this.stone([mix(p[0], q[0], f - i) + x, mix(p[1], q[1], f - i), mix(p[2], q[2], f - i)], c, y, .525, w.size[j])); }); V.live(L, { col, b: bb, width }); for (const s of [-1, 1]) V.live([[[s * .75 * 3 + x * 3, y - .7, 0], [s * 1.35 * 3 + x * 3, y - .7, 0], [s * 1.35 * 3 + x * 3, y + .7, 0], [s * .75 * 3 + x * 3, y + .7, 0], [s * .75 * 3 + x * 3, y - .7, 0]]], { col: AMBER, b: bb * .7, width: 1.2 }); return x; };
    V.look(orbit([0, .8, 1.5], 13, -1.95 + u * .45, .16 + u * .06), [0, .8, 1.5], thin ? 4.3 : 6.6, 2.9); if (intro) aside(V, .3, -.5); V.drawLines(G.floor, { col: AMBER, b: .1 * b, width: .7 });
    if (intro) { one(g.fall, g.corners[0], 0, HOT, b, 1.3); return; }
    one(g.fall, g.corners[0], 3.2, f > 45 ? RED : AMBER, .75 * b, 1); const x = one(g.hero, g.corners[d.chosen], 0, WHITE, 1.05 * b, 1.5);
    const m = V.m, n = new Float32Array(m), dy = -G.Y(d.chosen); for (let r = 0; r < 4; r++) n[12 + r] += m[r] * x * 3 + m[4 + r] * dy; V.m = n; const w = S.only(d.chosen); V.drawFaces(G.F, { col: ICE, b: .3 * b, wt: w }); V.drawLines(G.E, { col: ICE, b: 1.6 * b, width: 1.8, wt: w }); V.m = m;
  }
});

// ---- wing
M.push({
  id: "wing", menu: "CROSS THE STORM", words: "WING GUST FLUTTER", title: ["CROSS THE STORM", "AS FAST AS THE WING ALLOWS"], axis: "FLIGHT SPEED, 90 TO 165 M/S",
  selection: true, setHead: "WING TIP BEND BANDS", sets: ["ONE BAND PER SPEED. FULL SET SHOWN IN FLIGHT.", "BLUE BARS PASS THE 99 % RULE."],
  say: (d, q) => [q.pass || q.p > .5 ? "SURVIVES " + num(q.k) + " OF " + num(q.n) + " STORMS" : q.k ? "SURVIVES " + num(q.k) + " OF " + num(q.n) + " STORMS" : "NO STORM OF " + num(q.n) + " IS SURVIVED", q.value > d.g.flutter ? "ABOVE FLUTTER: THE WING FEEDS ITS OWN SWING." : q.pass ? "PASSES. A FASTER SPEED MAY ALSO PASS." : "TOO MANY STORMS REACH THE LOAD LIMIT."],
  rule: "THE FASTEST SPEED THAT PASSES THE 99 % RULE.", act: "SLOWED 5 TIMES. BEND DRAWN 40 TIMES.",
  result: (d) => ["STORM CROSSED AT " + d.candidates[d.chosen].value + " M/S", num(d.test.k) + " OF " + num(d.test.n) + " NEW STORMS SURVIVED", num(d.set.inside) + " OF " + num(d.set.n_test) + " FLIGHTS STAYED INSIDE THE SET", num(d.worlds_total) + " SELECTION RUNS IN " + d.seconds + " S ON ONE GPU", "A CLOSE CALL. SIMPLE WING, ASSUMED GUSTS AND LOAD LIMIT"],
  build(V, d) {
    const g = d.g, Y = (i) => (i - 12.5) * .4, X = (t) => t / 13 * 12 - 6, Z = (h) => clamp(h / 38, -2.6, 2.6), L = [], end = [], E = [], F = [];
    for (const [i, stop, v] of g.tracks) { L.push({ p: v.map((h, k) => [X(k * .1), Y(i), Z(h), k / 130]), c: i }); if (stop) end.push([X((v.length - 1) * .1), Y(i), Z(v[v.length - 1]), (v.length - 1) / 130, i]); }
    const tt = g.t120.map((t) => t / 13); g.q.forEach((q, i) => { const z = g.fly[i].findIndex((v) => v < .5), n = z < 0 ? tt.length : Math.max(z, 2), cut = (a) => a.slice(0, n); q = q.map(cut); const P = (k, h) => [X(g.t120[k]), Y(i), Z(h)]; band(F, P, q[0], q[2], cut(tt), i, 1); for (const w of [0, 2]) E.push({ p: q[w].map((h, k) => [...P(k, h), tt[k]]), c: i }); });
    // the flight itself: x is the way ahead, y the span, z the height
    const s = g.set, K = 14, zz = (h) => h * .0262, set = []; s.time.forEach((t, k) => { if (t > 3.9 && t < 6.6) set.push([(t - 4.2) * K, k]); });
    const hall = [[], []], ribs = [], floor = []; for (const [x, k] of set) { hall[0].push([x, 4.25, zz(s.lo[k]), 0]); hall[1].push([x, 4.25, zz(s.hi[k]), 0]); if (k % 4 === 0) ribs.push({ p: [[x, 4.25, zz(s.lo[k]), 0], [x, 4.25, zz(s.hi[k]), 0]] }); }
    const wall = []; band(wall, (i, h) => [set[i][0], 4.25, zz(h)], set.map(([, k]) => s.lo[k]), set.map(([, k]) => s.hi[k]), set.map(() => 0), 0, 1);
    g.wind.root.forEach((r, k) => { const t = k * 2.5 / 132; const x = (t - 4.2) * K; if (x < -10 || x > 46) return; for (let j = 0; j <= 8; j++) { const w = mix(r, g.wind.tip[k], j / 8); floor.push({ p: [[x, j / 8 * 4, -2.4, 0], [x, j / 8 * 4, -2.4 + w * .55, 0]] }); } });
    return { L: V.lines(L), end: V.points(end), E: V.lines(E), F: V.faces(F), hall: V.lines(hall.map((p) => ({ p }))), ribs: V.lines(ribs), wall: V.faces(wall), floor: V.lines(floor), K, zz };
  },
  wing(V, G, d, r, u, col, b) {
    const w = d.g[r], x = u * (w.time.length - 1), h = at(w.height, x), p = at(w.pitch, x), st = d.g.st, ch = 1.2, out = [], pt = (y, c) => { const j = place(st, y), z = G.zz(at(h, j)), a = at(p, j) * .04; return [(.33 - c) * ch * Math.cos(a), y * 4, z + (.33 - c) * ch * Math.sin(a)]; };
    for (let j = 0; j <= 24; j++) out.push(Array.from({ length: 5 }, (_, c) => pt(j / 24, c / 4))); for (let c = 0; c <= 4; c++) out.push(Array.from({ length: 25 }, (_, j) => pt(j / 24, c / 4)));
    V.live(out, { col, b: b * .55, width: .8 }); V.live([out[25], out[29], out[0], out[24]], { col, b, width: 1.7 }); return pt(1, .33);
  },
  draw(V, G, d, S) {
    const sweep = S.time * .035, intro = S.step === 0, act = intro ? 1 : S.what ? 0 : S.part(4, 0, .06), res = S.step === 5;
    if (act < 1) {
      const u = S.ease(1, 0, .7), v = S.ease(2, 0, .8), el = mix(mix(mix(.06, .38, u), .62, v), .3, S.gone), az = mix(-2.2, -1.02, ease(u * .5 + v * .5)) - sweep * .6, look = [mix(-1, 0, u), S.focus < 0 ? 0 : (S.focus - 12.5) * .4 * S.gone, .1 - .5 * S.gone], r = mix(9, 17, u);
      V.look(orbit(look, r, az, el), look, (V.W / V.H < 1 ? 7.4 : mix(5.4, 9, u)) * (1 - .34 * S.gone), 3.7 * (1 - .34 * S.gone));
      const f = 1 - act, set = S.ease(2, .05, .7), head = S.part(1, .02, .8) * 1.02;
      V.drawLines(G.L, { col: AMBER, b: mix(.85, .16, set) * f, width: .8, head, tail: .05, rest: .55, wt: S.wt });
      V.drawPoints(G.end, { col: HOT, b: 1.5 * f * (1 - set * .7), width: 3.2, head, tail: .06, rest: .22, wt: S.wt });
      const ok = S.where((i) => S.good[i]), no = S.where((i) => !S.good[i]);
      V.drawFaces(G.F, { col: ICE, b: .036 * set * f, wt: ok }); V.drawFaces(G.F, { col: AMBER, b: .05 * set * f, wt: no }); V.drawLines(G.E, { col: ICE, b: .75 * set * f, width: 1, wt: ok }); V.drawLines(G.E, { col: AMBER, b: .5 * set * f, width: .9, wt: no });
      return;
    }
    const u = res ? 1 : intro ? clamp(S.t, 0, 12) * .03 : S.part(4, .04, 1), t = 1.49 * u, k = intro ? .62 * ease(S.t / 2.4) : ease(act); V.look([mix(-9, -6.4, u), mix(8.6, 10.2, u), mix(3.6, 2.6, u)], [2.4, 2.2, -.1], V.W / V.H < 1 ? 4.6 : 6.6, 3.1);
    if (intro) aside(V, .3, -.42); const e = V.m, b = k * (res ? .5 : 1), xx = -t * G.K; const shift = (x) => { const n = new Float32Array(e); for (let r = 0; r < 4; r++) n[12 + r] += e[r] * x; V.m = n; };
    shift(xx); V.drawLines(G.floor, { col: AMBER, b: .62 * b, width: .9 }); const st = intro ? 0 : b; V.drawFaces(G.wall, { col: ICE, b: .055 * st }); V.drawLines(G.hall, { col: ICE, b: 1 * st, width: 1.3 }); V.drawLines(G.ribs, { col: ICE, b: .2 * st, width: .7 }); V.m = e;
    const w = d.g.chosen, tip = this.wing(V, G, d, "chosen", u, WHITE, 1.15 * b), n = Math.floor(u * (w.time.length - 1)), path = []; for (let i = 0; i <= n; i++) path.push([(w.time[i] - w.time[0] - t) * G.K, 4.25, G.zz(at(w.height[i], 8))]); path.push([0, 4.25, tip[2]]); V.live([path], { col: HOT, b: 1.3 * b, width: 1.8 });
  }
});

// ---- chip
M.push({
  id: "chip", menu: "FIND THE SMALLEST CHIP", words: "CHIP PROCESSOR JOINT SILICON", title: ["FIND THE SMALLEST CHIP", "TRACK ONE JOINT AFTER 0.25 S"], axis: "200 DESIGNS BY MHZ X BITS",
  selection: true, setHead: "INTERVAL REACHABLE SET", futures: "SELECTION RUNS. 5 CHIPS SHOWN, 48 RUNS EACH", sets: ["ONE COLUMN PER CHIP: THE LARGEST ERROR OF ITS SET.", "BLUE: BOUND BELOW 1 MRAD AFTER 0.25 S."],
  say: (d, q) => [num(q.k) + " OF " + num(q.n) + " RUNS WITHIN 1 MRAD AFTER 0.25 S", q.bound === null ? "NO FINITE BOUND WAS FOUND." : "BOUND OF THE SET: " + (Math.ceil(q.bound * 1000) / 1000).toFixed(3) + " MRAD"],
  rule: "THE FEWEST MHZ TIMES BITS WITH A BOUND BELOW 1 MRAD.", act: "THE JOINT SWINGS. ITS ERROR IS MAGNIFIED.",
  result: (d) => { const q = d.candidates[d.chosen]; return [q.label + " HOLDS THE ARM", num(d.test.k) + " OF " + num(d.test.n) + " NEW RUNS WITHIN 1 MRAD AFTER 0.25 S", num(d.set.inside) + " OF " + num(d.set.n_test) + " STAYED INSIDE THE SET", q.missed.toFixed(1) + " % OF ITS DEADLINES ARE MISSED, AND IT STILL HOLDS", "HYPOTHETICAL CHIP, SYNTHETIC LOADS, ONE JOINT"]; },
  build(V, d) {
    const g = d.g, z = (e) => Math.asinh(e * 3) * .42, X = (t) => t / 1.25 * 9 - 4.5, L = [], F = [], E = [];
    const order = [1, 3, 0, 2, 4]; g.shown.forEach((s, i) => { const y = (order.indexOf(i) - 2) * 1.25; s.error.forEach((e, k) => { const yy = y + (k / 47 - .5) * .75; L.push({ p: e.map((v, j) => [X(g.time[j]), yy, z(v), g.time[j] / 1.25]), c: i }); }); });
    // the die: one column per chip, height is the logarithm of the error
    const cl = [...new Set(d.candidates.map((q) => q.mhz))], H = (v) => clamp(Math.log10(v / .05) * 1.05, .04, 5), px = (q) => (cl.indexOf(q.mhz) - 9.5) * .56, py = (q) => (q.bits - (q.bits === 16 ? 2 : 0) - 8.5) * .62, words = [...new Set(d.candidates.map((q) => q.bits))], yy = (q) => (words.indexOf(q.bits) - 4.5) * .62;
    const good = [], bad = [], tops = [], pads = [], none = [], T = (q) => clamp((cl.indexOf(q.mhz) + words.indexOf(q.bits)) / 30);
    d.candidates.forEach((q, i) => { const x = px(q), y = yy(q), h = q.bound === null ? 5.4 : H(q.bound), t = T(q) * .6, s = .17; pads.push({ p: [[x - s, y - s, 0, 0], [x + s, y - s, 0, 0], [x + s, y + s, 0, 0], [x - s, y + s, 0, 0], [x - s, y - s, 0, 0]] }); const col = q.pass ? good : bad; for (const [a, b] of [[-s, -s], [s, -s], [s, s], [-s, s]]) col.push({ p: [[x + a, y + b, 0, t], [x + a, y + b, h, t + .35]] }); if (q.bound !== null) { col.push({ p: [[x - s, y - s, h, t + .35], [x + s, y - s, h, t + .35], [x + s, y + s, h, t + .35], [x - s, y + s, h, t + .35], [x - s, y - s, h, t + .35]] }); } tops.push([x, y, H(q.worst), t]); });
    const l = H(1), plane = []; for (let i = 0; i <= 10; i++) { const x = (i - 5) * 1.12; plane.push({ p: [[x, -3.1, l, 0], [x, 3.1, l, 0]] }); } for (let i = 0; i <= 5; i++) { const y = (i - 2.5) * 1.24; plane.push({ p: [[-5.6, y, l, 0], [5.6, y, l, 0]] }); }
    // the hall of the chosen chip: x is time, z the error
    const s = g.shown[0], ZZ = (e) => clamp(e * 1.5, -2.6, 2.6), K = 16, i0 = g.time.findIndex((t) => t >= .25), ring = [], run = [], rail = [], Q = 20;
    for (let j = i0; j < g.time.length; j++) { const c = (ZZ(s.bound_low[j]) + ZZ(s.bound_high[j])) / 2, r = (ZZ(s.bound_high[j]) - ZZ(s.bound_low[j])) / 2, p = []; for (let a = 0; a <= Q; a++) p.push([g.time[j] * K, Math.cos(a / Q * Math.PI * 2) * r, c + Math.sin(a / Q * Math.PI * 2) * r, 0]); ring.push({ p }); }
    for (let a = 0; a < Q; a += 2) rail.push({ p: ring.map((q) => q.p[a]) });
    s.error.forEach((e, k) => run.push({ p: e.slice(i0).map((v, j) => [g.time[j + i0] * K, (k / 47 - .5) * .5, ZZ(v), g.time[j + i0]]) }));
    const lim = [-1, 1].flatMap((v) => [-1.4, -.7, 0, .7, 1.4].map((y) => ({ p: [[.25 * K, y, ZZ(v), 0], [1.25 * K, y, ZZ(v), 0]] }))); for (const v of [-1, 1]) for (let x = .25; x <= 1.25; x += .05) lim.push({ p: [[x * K, -1.4, ZZ(v), 0], [x * K, 1.4, ZZ(v), 0]] });
    return { L: V.lines(L), good: V.lines(good), bad: V.lines(bad), tops: V.points(tops), pads: V.lines(pads), plane: V.lines(plane), ring: V.lines(ring), rail: V.lines(rail), run: V.lines(run), lim: V.lines(lim), px, yy, H, K, ZZ, i0 };
  },
  draw(V, G, d, S) {
    const thin = V.W / V.H < 1, die = S.ease(2, 0, .25), intro = S.step === 0, act = S.step > 4 || (S.step === 4 && !S.what) || intro ? 1 : 0;
    if (die < 1 && !act) { const u = S.ease(1, 0, .8); V.look(orbit([0, 0, .2], 13, -1.35 + u * .5, mix(.12, .42, u)), [0, 0, .2], thin ? 4.2 : 5, 2.5); V.drawLines(G.L, { col: AMBER, b: .62 * (1 - die), width: .75, head: S.part(1, .02, .85) * 1.02, tail: .05, rest: .5 }); return; }
    if (!act) {
      const g = S.ease(2, .1, .8), a = S.time * .05, f = S.step >= 3 ? 1 - .72 * S.gone : 1; V.look(orbit([0, 0, 1.2], 15, -1.9 + a, .4 + .1 * g), [0, 0, 1.2], thin ? 5 : 7.6, 3.6);
      V.drawLines(G.pads, { col: AMBER, b: .4 * f, width: .7 }); V.drawLines(G.good, { col: ICE, b: .85 * f, width: 1, head: g * 1.02, tail: .1, rest: .75 }); V.drawLines(G.bad, { col: AMBER, b: .3 * f, width: .8, head: g * 1.02, tail: .1, rest: .6 }); V.drawPoints(G.tops, { col: HOT, b: .9 * f, width: 1.6, head: g }); V.drawLines(G.plane, { col: WHITE, b: .2 * g, width: .8 });
      if (S.focus >= 0) { const q = d.candidates[S.focus], x = G.px(q), y = G.yy(q), h = q.bound === null ? 5.4 : G.H(q.bound), c = q.pass ? ICE : HOT, L = []; for (const s of [.17, .24]) { for (const [u, v] of [[-s, -s], [s, -s], [s, s], [-s, s]]) L.push([[x + u, y + v, 0], [x + u, y + v, h]]); for (const z of [0, h]) L.push([[x - s, y - s, z], [x + s, y - s, z], [x + s, y + s, z], [x - s, y + s, z], [x - s, y - s, z]]); } V.live(L, { col: S.settled ? WHITE : c, b: 1.4, width: 1.8 }); }
      return;
    }
    const u = S.step === 5 ? 1 : intro ? clamp(S.t, 0, 12) * .05 : S.part(4, 0, 1), t = mix(.27, 1.25, u), x = t * G.K, b = S.step === 5 ? .5 : intro ? .65 * ease(S.t / 2.4) : ease(S.part(4, 0, .1)), v = intro ? 0 : b, g = d.g; V.look([x - 6, 4.2 - u * 1.2, 2.6], [x + .9, .9, .1], thin ? 3.1 : 4.8, 2.5);
    if (intro) aside(V, .1, -.5); V.drawLines(G.lim, { col: AMBER, b: .36 * b, width: .8 }); V.drawLines(G.ring, { col: ICE, b: .34 * v, width: .8 }); V.drawLines(G.rail, { col: ICE, b: .5 * v, width: .9 }); V.drawLines(G.run, { col: HOT, b: .8 * v, width: .9, head: t, tail: .12, rest: .5 });
    const j = place(g.time, t), a = at(g.target, j) / 1000, e = at(g.shown[0].error[0], j), y0 = -2.7, base = [x + .4, y0, -2.1], sh = [x + .4, y0, -.7], el = [x + .9, y0, .55], w = -.35 + a * 2, hand = [el[0] + Math.cos(w) * 1.5, y0, el[2] + Math.sin(w) * 1.5];
    V.live([[base, sh, el, hand], [[base[0] - .4, y0 - .3, -2.1], [base[0] + .4, y0 - .3, -2.1], [base[0] + .4, y0 + .3, -2.1], [base[0] - .4, y0 + .3, -2.1], [base[0] - .4, y0 - .3, -2.1]]], { col: WHITE, b: b, width: 2.6 }); V.live([[[x, -.02, G.ZZ(e)], [x, .02, G.ZZ(e)]]], { col: WHITE, b: 2 * b, width: 6 });
  }
});
// ---- robot
M.push({
  id: "robot", menu: "LIFT WHAT YOU CANNOT SEE", words: "ROBOT ARM GRASP BOX", title: ["LIFT THE BOX", "YOU CANNOT SEE IT EXACTLY"], axis: "12 OF THE GRASPS, SORTED BY SUCCESS",
  futures: "POSSIBLE LIFTS, EACH ONE SIMULATED", count: (d) => d.tried + " GRASPS. THE BOX IS DRAWN AGAIN IN EACH WORLD.", setHead: "FINAL BOX POSITIONS", sets: ["BLUE DOTS: HELD. RED DOTS: LOST.", "BLUE BARS HOLD IN AT LEAST 95 OF 100 TRIALS."],
  say: (d, q) => ["HOLDS THE BOX IN " + num(q.k) + " OF " + num(q.n) + " WORLDS", q.naive ? "THE OBVIOUS GRASP, RIGHT FOR THE MOST LIKELY BOX." : q.pass ? "GOOD, BUT ANOTHER GRASP HOLDS MORE OFTEN." : "TOO MANY BOXES SLIP OR TILT."],
  rule: "THE GRASP THAT HOLDS IN THE MOST WORLDS.", act: "SAME BOX TWICE. BEHIND: THE OBVIOUS GRASP.",
  result: (d) => ["THE BOX IS UP", "CHOSEN GRASP: " + num(d.test.k) + " OF " + num(d.test.n) + " NEW BOXES HELD", "OBVIOUS GRASP: " + num(d.naive_test.k) + " OF " + num(d.naive_test.n), num(d.set.inside) + " OF " + num(d.set.n_test) + " ENDED INSIDE THE 99 % SET", "SIMULATED ARM, ASSUMED SPREAD OF SIZE, MASS AND FRICTION"],
  build(V, d) {
    const g = d.g, k = .01, Y = (c) => (c - 5.5) * 1.12, L = [[], []], P = [[], []];
    for (const [c, ok, xyz] of g.tracks) L[ok].push({ p: xyz.map((q, j) => [q[0] * k * 1.6, Y(c) + q[1] * k * 1.1, q[2] * k * 1.35, g.at[j] / (g.T - 1)]), c });
    for (const [c, ok, q] of g.ends) P[ok].push([q[0] * k * 1.6, Y(c) + q[1] * k * 1.1, q[2] * k * 1.35, 0, c]);
    const grid = []; for (let c = 0; c <= 12; c++) grid.push({ p: [[-2, Y(c) - .56, 0, 0], [2, Y(c) - .56, 0, 0]] }); for (const x of [-2, -1, 0, 1, 2]) grid.push({ p: [[x, Y(0) - .56, 0, 0], [x, Y(11) + .56, 0, 0]] });
    const s = g.set99, set = [], fill = [], a = s.half_axes, r = s.rotation, N = 48, pt = (u, m) => { const e = [Math.cos(u) * a[0] * m, Math.sin(u) * a[1] * m]; return s.center.map((c, i) => (c + r[i][0] * e[0] + r[i][1] * e[1]) * 10); };
    for (const m of [1, .66, .33]) set.push({ p: Array.from({ length: N + 1 }, (_, i) => [...pt(i / N * 6.2832, m), 0]) }); for (let i = 0; i < N; i++) for (const q of [pt(0, 0), pt(i / N * 6.2832, 1), pt((i + 1) / N * 6.2832, 1)]) fill.push([...q, 0, 0, 1]);
    const ghost = []; for (const [x, y, w, l, b, h] of g.starts.slice(0, 90)) { const co = Math.cos(w), si = Math.sin(w), c = [[-1, -1], [1, -1], [1, 1], [-1, 1], [-1, -1]].map(([u, v]) => [(x + u * l / 2 * co - v * b / 2 * si) * 10, (y + u * l / 2 * si + v * b / 2 * co) * 10]); ghost.push({ p: c.map((q) => [...q, h * 10, 0]) }, { p: c.map((q) => [...q, 0, 0]) }); for (const q of c.slice(1)) ghost.push({ p: [[...q, 0, 0], [...q, h * 10, 0]] }); }
    const floor = []; for (let i = -6; i <= 6; i++) floor.push({ p: [[i, -3, 0, 0], [i, 6, 0, 0]] }); for (let i = -3; i <= 6; i++) floor.push({ p: [[-6, i, 0, 0], [6, i, 0, 0]] });
    return { up: V.lines(L[1]), down: V.lines(L[0]), held: V.points(P[1]), lost: V.points(P[0]), grid: V.lines(grid), set: V.lines(set), fill: V.faces(fill), ghost: V.lines(ghost), floor: V.lines(floor) };
  },
  arm(V, d, w, f, y, col, box, b) {
    const a = d.g.act, p = at(a[w].points, f).length ? a[w].points[Math.floor(f)].map((q, i) => mix3(q, a[w].points[Math.min(129, Math.floor(f) + 1)][i], f % 1).map((v, j) => v * .01 + (j === 1 ? y : 0))) : [], q = a[w].box[Math.round(f)], [s, x1, y1, z1] = q.slice(3), rot = (v) => { const c = [y1 * v[2] - z1 * v[1], z1 * v[0] - x1 * v[2], x1 * v[1] - y1 * v[0]], e = [y1 * c[2] - z1 * c[1], z1 * c[0] - x1 * c[2], x1 * c[1] - y1 * c[0]]; return v.map((u, i) => u + 2 * (s * c[i] + e[i])); };
    const corner = [0, 1, 2, 3, 4, 5, 6, 7].map((n) => rot([n & 1 ? .5 : -.5, n & 2 ? .5 : -.5, n & 4 ? .5 : -.5].map((v, i) => v * a.size[i])).map((v, i) => v * 10 + q[i] * .01 + (i === 1 ? y : 0)));
    V.live([p.slice(0, 5)], { col, b: b, width: 3.4 }); V.live([p.slice(0, 5)], { col, b: b * .25, width: 9 });
    for (const j of p.slice(0, 5)) { const c = []; for (let i = 0; i <= 12; i++) c.push([j[0] + Math.cos(i / 12 * 6.2832) * .17, j[1], j[2] + Math.sin(i / 12 * 6.2832) * .17]); V.live([c], { col, b, width: 1.2 }); }
    const [h, l, r] = p.slice(4); V.live([[h, [h[0], l[1], h[2] - .25], l], [h, [h[0], r[1], h[2] - .25], r]], { col, b, width: 2.2 }); for (const m of [l, r]) V.live([[[m[0] - .2, m[1], m[2] - .2], [m[0] + .2, m[1], m[2] - .2], [m[0] + .2, m[1], m[2] + .2], [m[0] - .2, m[1], m[2] + .2], [m[0] - .2, m[1], m[2] - .2]]], { col, b, width: 1.5 });
    V.live([[0, 1], [2, 3], [4, 5], [6, 7], [0, 2], [1, 3], [4, 6], [5, 7], [0, 4], [1, 5], [2, 6], [3, 7]].map(([i, j]) => [corner[i], corner[j]]), { col: box, b: b * 1.3, width: 2 }); return q;
  },
  draw(V, G, d, S) {
    const thin = V.W / V.H < 1, intro = S.step === 0, act = S.step > 4 || (S.step === 4 && !S.what) || intro;
    if (!act) {
      const u = S.ease(1, 0, .7), g = S.ease(2, .05, .6), az = mix(-.15, -.62, u) + S.time * .012, el = mix(.1, .42, u); const at0 = [0, S.focus < 0 ? 0 : (S.focus - 5.5) * 1.12 * .75 * S.gone, 1.05]; V.look(orbit(at0, 19, az, el), at0, (thin ? 6.6 : mix(5, 7.7, u)) * (1 - .3 * S.gone), 3 * (1 - .2 * S.gone));
      const head = S.part(1, .03, .95) * 1.02, f = 1 - .78 * g;
      V.drawLines(G.grid, { col: AMBER, b: .16, width: .7 }); V.drawLines(G.up, { col: AMBER, b: .8 * f, width: .8, head, tail: .12, rest: .5, wt: S.wt }); V.drawLines(G.down, { col: RED, b: .95 * f, width: .8, head, tail: .12, rest: .5, wt: S.wt });
      V.drawPoints(G.held, { col: ICE, b: 1.15 * g, width: 2.6, wt: S.wt }); V.drawPoints(G.lost, { col: RED, b: 1.1 * g, width: 2.4, wt: S.wt }); return;
    }
    const u = S.step === 5 ? 1 : intro ? clamp(S.t, 0, 12) * .012 : S.part(4, .02, .9), f = u * 129, b = S.step === 5 ? .55 : intro ? .7 * ease(S.t / 2.4) : 1; V.look([mix(4.6, 5.6, u), mix(-9.5, -7.5, u), mix(3.2, 3.8, u)], [-1.3, 1, 2.1], thin ? 4 : 6.2, 3.3);
    if (intro) aside(V, .6, -.5, .48); const wait = clamp(1 - (f - 12) / 26); V.drawLines(G.floor, { col: AMBER, b: .13 * b, width: .7 }); V.drawLines(G.ghost, { col: ICE, b: (intro ? .3 : .17) * wait * b, width: .7 });
    const s = ease((f - 60) / 40); V.drawFaces(G.fill, { col: ICE, b: .07 * s * b }); V.drawLines(G.set, { col: ICE, b: .85 * s * b, width: 1.1 });
    if (intro) { this.arm(V, d, "chosen", f, 0, WHITE, [0, 0, 0], b); return; }
    const q = this.arm(V, d, "naive", f, 3.6, AMBER, f > 75 ? RED : HOT, .75 * b); this.arm(V, d, "chosen", f, 0, WHITE, HOT, b);
  }
});
return M;
})();
