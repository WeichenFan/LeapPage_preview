// The terminal at the front of the page. Every curve is replayed from a recorded run (static/data).
(() => {
const gate = document.querySelector(".gate"), glass = document.getElementById("glass");
if (!gate || !glass) return;
const W = 960, H = 720, CW = 20, CH = 36;
const buf = document.createElement("canvas"); buf.width = W; buf.height = H;
const g = buf.getContext("2d");
const calm = matchMedia("(prefers-reduced-motion: reduce)").matches;

// ---- letters: 5 by 7 dots, one byte per column, lowest bit on top
const FONT = "0000000000 00005F0000 0007000700 147F147F14 242A7F2A12 2313086462 3649562050 0005030000 001C224100 0041221C00 2A1C7F1C2A 08083E0808 0050300000 0808080808 0000606000 2010080402 3E5149453E 00427F4000 4261514946 2141454B31 1814127F10 2745454539 3C4A494930 0171090503 3649494936 064949291E 0036360000 0056360000 0008142241 1414141414 4122140800 0201590906 3E415D594E 7E1111117E 7F49494936 3E41414122 7F4141413E 7F49494941 7F09090901 3E4149497A 7F0808087F 00417F4100 2040413F01 7F08142241 7F40404040 7F020C027F 7F0408107F 3E4141413E 7F09090906 3E4151215E 7F09192946 4649494931 01017F0101 3F4040403F 1F2040201F 3F4038403F 6314081463 0708700807 6151494543 007F414100 0204081020 0041417F00 0402010204 4040404040".split(" ");
const atlas = document.createElement("canvas"); atlas.width = CW * 64; atlas.height = CH * 2 + 8;
{
  const a = atlas.getContext("2d");
  FONT.forEach((hex, n) => { for (let i = 0; i < 5; i++) { const b = parseInt(hex.substr(i * 2, 2), 16); for (let j = 0; j < 7; j++) if (b >> j & 1) { a.fillStyle = "#fff"; a.fillRect(n * CW + 2 + i * 3.2, 4 + j * 4, 3.4, 3); } } });
  a.fillStyle = "#fff"; a.fillRect(0, CH + 6, atlas.width, CH - 2); a.globalCompositeOperation = "destination-out"; a.drawImage(atlas, 0, 0, atlas.width, CH, 0, CH + 6, atlas.width, CH);
}
function put(s, col, row, b = .8, inv = false, k = 1) {
  s = String(s).toUpperCase(); g.globalAlpha = Math.min(1, b);
  for (let i = 0; i < s.length; i++) { const c = s.charCodeAt(i) - 32; if (c < 0 || c > 63 || (!c && !inv)) continue; g.drawImage(atlas, c * CW, inv ? CH + 6 : 0, CW, CH - 1, Math.round((col + i * k) * CW), Math.round(row * CH), CW * k, (CH - 1) * k); }
  g.globalAlpha = 1;
}
const line = (pts, b = .8, w = 2, close) => { g.globalAlpha = Math.min(1, b); g.strokeStyle = "#fff"; g.lineWidth = w; g.beginPath(); pts.forEach((p, i) => i ? g.lineTo(p[0], p[1]) : g.moveTo(p[0], p[1])); if (close) g.closePath(); g.stroke(); g.globalAlpha = 1; };
const dot = (x, y, r = 2, b = .8) => { g.globalAlpha = Math.min(1, b); g.fillStyle = "#fff"; g.fillRect(x - r, y - r, 2 * r, 2 * r); g.globalAlpha = 1; };
const dash = (x0, x1, y, b = .5, s = 10) => { for (let x = x0; x < x1; x += s) dot(x, y, 1, b); };
const clamp = (v, a = 0, b = 1) => Math.max(a, Math.min(b, v)), mix = (a, b, u) => a + (b - a) * u;
const num = (v, d = 0) => v.toFixed(d).replace(/\B(?=(\d{3})+(?!\d))/g, ","), pad = (s, n) => String(s).padStart(n);
const DATA = {}, wait = {};
const need = (n) => wait[n] || (wait[n] = fetch("static/data/" + n + ".json").then((r) => { if (!r.ok) throw 0; return r.json(); }).then((d) => { DATA[n] = d; }).catch(() => { delete wait[n]; }));

// text that types itself, returns the moment it is complete
function type(rows, t, row0) {
  let at = 0;
  for (let i = 0; i < rows.length; i++) {
    const [text, b = .75, extra = .10] = rows[i], n = Math.floor((t - at) * 95);
    if (n > 0) { put(text.slice(0, n), 1, row0 + i, b); if (n < text.length) put(" ", 1 + n, row0 + i, 1, true); }
    at += text.length / 95 + extra;
  }
  return at;
}
const row = (a, b) => a + " " + ".".repeat(Math.max(1, 45 - a.length - b.length - 1)) + " " + b;
const gauge = (x, y, w, u) => { line([[x, y], [x + w, y], [x + w, y + 16], [x, y + 16]], .5, 2, true); for (let i = 0; i < Math.floor(clamp(u) * (w - 6) / 9); i++) { g.fillStyle = "#fff"; g.globalAlpha = .85; g.fillRect(x + 4 + i * 9, y + 4, 6, 9); } g.globalAlpha = 1; };
// a scale with every recorded setting on it, the chosen one inverted
function strip(p, r) {
  if (!p.dial) return; const lab = p.dial.show.map(String), k = p.dial.at; put("< " + p.dial.label, 1, r, .6); let c = 1 + p.dial.label.length + 3;
  if (lab.join(" ").length + c > 45) { put(" " + lab[k] + " ", c, r, 1, true); put("OF " + lab[0] + " TO " + lab[lab.length - 1] + " >", c + lab[k].length + 3, r, .6); return; }
  lab.forEach((s, i) => { put(i === k ? " " + s + " " : s, i === k ? c : c + 1, r, i === k ? 1 : .55, i === k); c += s.length + (p.key === "WING" ? 1 : 2); }); put(">", c, r, .6);
}

const PROG = [
{ key: "VOYAGER", name: "GRAVITY ASSIST", sub: "VOYAGER 1, JUPITER", data: "voyager", play: 15,
  head: "VOYAGER 1 GRAVITY ASSIST",
  load: () => [[row("LAW", "NEWTON GRAVITY + FLATTENING")], [row("BODIES", "SUN, JUPITER, 4 LARGE MOONS")], [row("START", "2 MARCH 1979, 12:00")], [row("POSITION SPREAD, EACH AXIS", "100 KM")], [row("SPEED SPREAD, EACH AXIS", "1 M/S")], [row("FLIGHTS TO BUILD THE SET", "524,288")], [row("NEW FLIGHTS TO TEST IT", "524,288")], [row("REAL FLIGHT, FOR COMPARISON", "NASA/JPL HORIZONS")]],
  draw(u, d) {
    const s = 2 * u - 1, hour = clamp(72 + 72 * Math.sign(s) * Math.abs(s) ** 1.5, 0, 144); let i = 0; while (i < d.h.length - 2 && d.h[i + 1] <= hour) i++;
    const f = clamp((hour - d.h[i]) / (d.h[i + 1] - d.h[i])), at = (a) => a[i].map((v, k) => mix(v, a[i + 1][k], f)), one = (a) => mix(a[i], a[i + 1], f), hh = Math.min(143, Math.floor(hour)), fh = hour - hh;
    // left: the flight past Jupiter, distances to scale
    const r = one(d.r) / 1e3, half = Math.max(820, r * 1.12), k = 215 / half, cx = 250, cy = 330, P = (q) => [cx + q[1] * k, cy - q[0] * k], now = at(d.nom);
    put("JUPITER AT REST", 1, 2, .55);
    const R = 71.492 * k; for (let y = -R; y <= R; y += 3) { const w = Math.sqrt(R * R - y * y); g.globalAlpha = .6; g.fillStyle = "#fff"; g.fillRect(cx - w, cy + y, 2 * w, 1.6); } g.globalAlpha = 1;
    d.nom.forEach((q, j) => { const p = P(q); if (p[0] > 18 && p[0] < 480 && p[1] > 112 && p[1] < 552) dot(p[0], p[1], j <= i ? 1.6 : 1, j <= i ? .8 : .25); });
    const p = P(now); line([[p[0] - 12, p[1]], [p[0] - 5, p[1]]], 1); line([[p[0] + 5, p[1]], [p[0] + 12, p[1]]], 1); line([[p[0], p[1] - 12], [p[0], p[1] - 5]], 1); line([[p[0], p[1] + 5], [p[0], p[1] + 12]], 1); dot(p[0], p[1], 2, 1);
    // right: the same moment, seen from our own flight
    const L = at(d.L), m = at(d.mean), E = []; for (let a = 0; a < 6.3; a += .13) E.push([m[0] + L[0] * Math.cos(a), m[1] + L[1] * Math.cos(a) + L[2] * Math.sin(a)]);
    const big = Math.max(...E.map((q) => Math.hypot(q[0], q[1]))) * 1.12, c2 = 720, Q = (q) => [c2 + q[1] * 205 / big, cy - q[0] * 205 / big];
    put("SEEN FROM OUR FLIGHT", 26, 2, .55); line(E.map(Q), 1, 3, true);
    const A = d.dev[i], B = d.dev[i + 1]; A.forEach((q, j) => { const v = Q([mix(q[0], B[j][0], f), mix(q[1], B[j][1], f)]); dot(v[0], v[1], 1.5, .45); });
    const fl = [0, 1].map((c) => mix(d.flight[hh][c], d.flight[hh + 1][c], fh)), v = Q(fl); line([[v[0] - 11, v[1] - 11], [v[0] + 11, v[1] + 11]], 1.4, 4); line([[v[0] - 11, v[1] + 11], [v[0] + 11, v[1] - 11]], 1.4, 4);
    put("X REAL FLIGHT", 26, 14.6, 1); put("FRAME " + pad(num(2 * big), 6) + " KM", 26, 15.6, .55);
    const day = new Date(Date.UTC(1979, 2, 2, 12) + Math.floor(hour) * 36e5); put(pad(day.getUTCDate(), 2) + " MARCH 1979  " + pad(day.getUTCHours(), 2).replace(" ", "0") + ":00", 1, 15.6, .9);
    put("DISTANCE " + pad(num(one(d.r)), 9) + " KM", 1, 16.7, .7); put("INSIDE THE SET", 26, 16.7, .7); put(pad(Math.floor(hour), 3) + " OF 144 H", 26, 17.7, 1);
    put("SPEED (SUN) " + pad(one(d.vs).toFixed(1), 6) + " KM/S", 1, 17.7, 1);
  },
  end: () => [["SPEED SEEN FROM THE SUN   14.1 TO 25.9 KM/S", 1], ["SEEN FROM JUPITER         13.4 TO 13.4 KM/S"], [""], ["THE SET HELD 518,885 OF 524,288 NEW FLIGHTS", 1], ["AND THE REAL FLIGHT AT ALL 144 LATER HOURS.", 1], [""], ["WE CHOSE THE STARTING SPREAD AFTER A FIRST", .55], ["LOOK AT THE DATA.", .55]] },

{ key: "WHIP", name: "WHIP CRACK", sub: "LEATHER, 2.2 M LONG", data: "whip", play: 12,
  head: "WHIP CRACK",
  load: () => [[row("LAW", "BENDING, STRETCHING LINE")], [row("MATERIAL", "TAPERED LEATHER, TWINE TIP")], [row("LENGTH", "2.2 M")], [row("MASS", "199 G")], [row("NODES", "532")], [row("FASTEST HAND SPEED", "10.0 M/S")], [row("TIME STEP", "0.129 MICROSECONDS")], [row("STEPS", "1,943,429")]],
  draw(u, d) {
    const n = d.t.length, q = u * (n - 1.001), i = Math.floor(q), f = q - i, mid = (r) => { let a = 9, b = -9; for (const p of r) { a = Math.min(a, p[0]); b = Math.max(b, p[0]); } return (a + b) / 2; }, c0 = mix(mid(d.x[i]), mid(d.x[i + 1]), f), S = (p) => [480 + (p[0] - c0) * 330, 218 - (p[1] - .02) * 330], t = mix(d.t[i], d.t[i + 1], f), v = mix(d.v[i], d.v[i + 1], f);
    const X = d.x[i].map((p, j) => S([mix(p[0], d.x[i + 1][j][0], f), mix(p[1], d.x[i + 1][j][1], f)]));
    put("THE WHIP, SIDE VIEW", 1, 2, .55); put("MARKS EVERY 0.5 M", 29, 2, .4); for (let m = -5; m < 6; m++) { const x = S([m * .5, 0])[0]; if (x > 24 && x < 936) line([[x, 258], [x, m % 2 ? 250 : 242]], .4); } line(X.slice(0, 41), .95, 4); line(X.slice(40), .95, 2); const e = X[X.length - 1]; dot(e[0], e[1], 4, 1); dot(X[0][0], X[0][1], 5, .8);
    const x0 = 80, x1 = 930, y0 = 546, y1 = 330, T = (a) => x0 + (a + 151.3) / 252 * (x1 - x0), V = (a) => y0 - a / 800 * (y0 - y1);
    put("SPEED OF THE TIP", 5, 9, .55); line([[x0, y1], [x0, y0], [x1, y0]], .5); dash(x0, x1, V(343.2), .8, 12); put("SOUND 343 M/S", 5, (V(343.2) - 34) / CH, .7);
    line(d.t.slice(0, i + 1).map((a, j) => [T(a), V(d.v[j])]).concat([[T(t), V(v)]]), 1, 3);
    put("TIME  " + pad(t.toFixed(2), 7) + " MS", 1, 15.7, .7); put("TIP " + pad(num(v), 5) + " M/S", 1, 16.7, 1); put("MACH " + (v / 343.2).toFixed(2), 1, 17.7, 1); put("PULL " + pad(num(mix(d.ten[i], d.ten[i + 1], f)), 4) + " N", 19, 15.7, .7);
    if (v >= 343.2) put(" FASTER THAN SOUND ", 19, 16.7, 1.1, true); else if (t > d.tpeak) put("PEAK " + num(d.peak) + " M/S", 19, 16.7, 1); if (t >= d.cross) put("PASSED SOUND AT 98.02 MS", 19, 17.7, .8);
  },
  end: () => [["THE HAND MOVES AT 10 M/S.", 1], ["THE TIP PASSES THE SPEED OF SOUND AT 98.02 MS", 1], ["AND PEAKS AT 768 M/S, MACH 2.24.", 1], [""], ["HAND PATH AND LEATHER VALUES ARE ASSUMED.", .55], ["NO REAL WHIP WAS MEASURED.", .55]] },

{ key: "ARCH", name: "STONE ARCH", sub: "15 STONES, NO MORTAR", data: "arch", play: 9,
  head: "STONE ARCH", dial: { label: "THICK, MM", show: [100, 110, 120], at: 1 },
  load: () => [[row("LAW", "CONTACT AND FRICTION")], [row("MATERIAL", "STONE, 2,200 KG/M3")], [row("FRICTION", "0.7")], [row("STONES", "15, NO MORTAR")], [row("SHAPE", "HALF CIRCLE, 1 M MEAN RADIUS")], [row("GRAVITY", "0 TO 9.81 M/S2 IN 0.5 S")], [row("TIME STEP", "1 MS")]],
  draw(u, D) {
    const h = this.dial.show[this.dial.at], d = D[h], q = u * (d.p.length - 1.001), i = Math.floor(q), f = q - i, S = (x, z) => [480 + x * 268, 392 - z * 268], t = q * D.dt;
    g.save(); g.beginPath(); g.rect(20, 80, 920, 472); g.clip();
    for (let k = 0; k < 15; k++) { const a = mix(d.a[i][k], d.a[i + 1][k], f), x = mix(d.p[i][k][0], d.p[i + 1][k][0], f), z = mix(d.p[i][k][1], d.p[i + 1][k][1], f), c = Math.cos(a), s = Math.sin(a), P = d.loc[k].map((o) => S(x + o[0] * c + o[1] * s, z - o[0] * s + o[1] * c));
      g.globalAlpha = .16; g.fillStyle = "#fff"; g.beginPath(); P.forEach((p, j) => j ? g.lineTo(p[0], p[1]) : g.moveTo(p[0], p[1])); g.fill(); g.globalAlpha = 1; line(P, .95, 2.4, true); }
    g.restore();
    for (const s of [-1, 1]) for (let j = 0; j < 5; j++) line([[480 + s * 225, 396 + j * 8], [480 + s * 320, 396 + j * 8]], .5, 2);
    put("THICKNESS " + h + " MM", 1, 2, .8); put("SLOWED " + (this.play / ((d.p.length - 1) * D.dt)).toFixed(0) + " TIMES", 32, 2, .55);
    put("GRAVITY", 1, 15.7, .7); gauge(180, 15.7 * CH + 6, 260, t / .5); put(pad((9.81 * clamp(t / .5)).toFixed(2), 5) + " M/S2", 24, 15.7, .7);
    put("TIME " + t.toFixed(2) + " S", 1, 16.7, .7); const dr = mix(d.drop[i], d.drop[i + 1], f) * 1000; put("CROWN DOWN " + (dr < 10 ? dr.toFixed(1) : num(dr)) + " MM", 18, 16.7, 1);
  },
  end() { const h = this.dial.show[this.dial.at]; return [[h === 120 ? "120 MM STANDS." : h + " MM FALLS.", 1], ["RESULT AFTER 2 S OF SIMULATED TIME."], [""], ["100 MM   240 KG   FALLS", h === 100 ? 1 : .6], ["110 MM   264 KG   FALLS", h === 110 ? 1 : .6], ["120 MM   288 KG   STANDS", h === 120 ? 1 : .6], [""], ["ONE CENTIMETRE DECIDES.", 1], ["SIMULATED. NO REAL ARCH WAS TESTED.", .55]]; } },

{ key: "WING", name: "WING IN A GUST", sub: "BEND AND TWIST", data: "wing", play: 11,
  head: "WING IN A GUST", dial: { label: "M/S", show: [100, 125, 135, 137.25, 140, 150], at: 5 },
  load: () => [[row("LAW", "BENDING, TWIST, AIR WITH MEMORY")], [row("SPAN", "6.10 M")], [row("CHORD", "1.83 M")], [row("MASS", "35.7 KG PER METRE")], [row("GUST", "1 TO 2 M/S FOR 0.1 S")], [row("STOP AT ROOT MOMENT", "100 KN M")], [row("TIME STEP", "0.25 MS")]],
  draw(u, d) {
    const k = this.dial.at, N = d.t.length, q = u * (N - 1.001), end = d.end[k], i = Math.min(Math.floor(q), N - 2), t = d.t[i], Z = d.H[k][i], A = d.P[k][i], stop = end < 1 && t >= end;
    const S = (y, c, z) => [150 + y * 640 + c * 130, 300 - y * 70 + c * 95 - z * .945];
    put("BEND AND TWIST DRAWN 9 TIMES LARGER", 1, 2, .55); const Lx = [], Tx = [];
    Z.forEach((z, j) => { const y = j / 8, le = z + .33 * 1.8288 * A[j], te = z - .67 * 1.8288 * A[j]; Lx.push(S(y, -.33, le)); Tx.push(S(y, .67, te)); line([Lx[j], Tx[j]], j === 8 ? 1 : .6, j === 8 ? 3 : 2); });
    line(Lx, 1, 3); line(Tx, 1, 3); line([[150 - 60, 180], [150 - 60, 420]], .5, 4); for (let j = 0; j < 7; j++) line([[90, 190 + j * 36], [76, 204 + j * 36]], .4);
    for (let j = 0; j < 6; j++) { const x = (j * 160 + q * 9) % 960; line([[x, 118 + j * 6], [x + 30, 118 + j * 6]], .22); }
    const x0 = 80, x1 = 930, y0 = 490, T = (a) => x0 + a * (x1 - x0); put("TIP HEIGHT, MM", 1, 11.2, .55); line([[x0, 440], [x0, 542]], .5); dash(x0, x1, y0, .4, 14);
    const m = Math.min(i, end < 1 ? Math.floor(end / .0025) : N); line(d.h[k].slice(0, m + 1).map((h, j) => [T(d.t[j]), y0 - h * .42]), 1, 2.5);
    put("AIR SPEED " + d.speed[k].toFixed(2) + " M/S", 1, 15.7, .8); put("TIME " + Math.min(t, end).toFixed(3) + " S", 1, 16.7, .7); put("TIP " + pad(d.h[k][m].toFixed(1), 6) + " MM", 27, 16.7, 1);
    if (stop) put(" LOAD LIMIT REACHED ", 26, 15.7, 1.2, true); else put("FLUTTER FROM 137.25", 27, 15.7, .55);
  },
  end() { const d = DATA.wing, k = this.dial.at, e = d.end[k]; return [[e < 3 ? "LOAD LIMIT REACHED AFTER " + e.toFixed(3) + " S." : "THE LOAD LIMIT WAS NOT REACHED IN 3 S.", 1], ["BELOW 137.25 M/S THE AIR CALMS THE WING."], ["ABOVE IT THE SWING GROWS."], [""], ["10,000 WINGS, 625 GUSTS PER SPEED. SHARE THAT", .7], ["REACHED THE LIMIT WITHIN 1 S:", .7]]; },
  after(t) { DATA.wing.sweep.forEach(([v, n], i) => { const x = 40 + i * 56, h = 110 * n / 625 * clamp(t * 2 - i * .12); line([[x, 560], [x + 40, 560]], .5); g.fillStyle = "#fff"; g.globalAlpha = .75; for (let y = 0; y < h; y += 7) g.fillRect(x, 555 - y, 40, 4); g.globalAlpha = 1; if (i % 3 === 0) put(v, x / CW, 15.8, .6); }); put("M/S", 44, 14.6, .5); } },

{ key: "CHIP", name: "CHIP TO JOINT", sub: "200 CONTROLLER DESIGNS", data: "chip", play: 9,
  head: "CHIP TO JOINT", dial: { label: "CLOCK, MHZ", show: [], at: 1 }, bits: 4,
  load: () => [[row("CHAIN", "CLOCK, CYCLES, DEADLINE")], [row("", "VOLTAGE, CURRENT, TORQUE, ANGLE")], [row("DESIGNS", "200, HYPOTHETICAL")], [row("CLOCK", num(DATA.chip[0][0]) + " TO " + DATA.chip[199][0] + " MHZ")], [row("WORD LENGTH", DATA.chip[0][1] + " TO " + DATA.chip[199][1] + " BITS")], [row("WORLDS PER DESIGN", "500")], [row("LIMIT ON THE ANGLE ERROR", "1 MRAD")]],
  ready() { this.dial.show = [...new Set(DATA.chip.map((d) => d[0]))]; this.words = [...new Set(DATA.chip.map((d) => d[1]))]; },
  draw(u, D) {
    const kind = (d) => (d[5] !== null && d[5] <= 1 ? 2 : d[4] <= 1 ? 1 : 0), n = Math.floor(clamp(u * 1.35) * 200), c = this.dial.at, b = this.bits, W0 = this.words;
    put("WORD LENGTH AND CLOCK", 1, 2, .55); const cnt = [0, 0, 0];
    D.forEach((d, j) => { const x = 110 + this.dial.show.indexOf(d[0]) * 41, y = 470 - W0.indexOf(d[1]) * 38; if (j > n) { dot(x, y, 1, .3); return; } const k = kind(d); cnt[k]++; if (k === 2) { g.globalAlpha = .9; g.fillStyle = "#fff"; g.fillRect(x - 14, y - 12, 28, 24); g.globalAlpha = 1; } else if (k === 1) line([[x - 13, y - 11], [x + 13, y - 11], [x + 13, y + 11], [x - 13, y + 11]], .8, 2, true); else dot(x, y, 2.5, .6); if (j === n) line([[x - 19, y - 17], [x + 19, y - 17], [x + 19, y + 17], [x - 19, y + 17]], 1, 3, true); });
    put(W0[0], 1, 12.6, .6); put(W0[9], 1, 3.1, .6); put(this.dial.show[0] + " MHZ", 4, 13.8, .6); put(this.dial.show[19] + " MHZ", 41, 13.8, .6);
    const x = 110 + c * 41, y = 470 - b * 38, d = D.find((e) => e[0] === this.dial.show[c] && e[1] === W0[b]); if (n >= 199) { line([[x - 19, y - 17], [x + 19, y - 17], [x + 19, y + 17], [x - 19, y + 17]], 1.2, 4, true); const up = (v) => { const s = v >= 100 ? 0 : v >= 10 ? 1 : 3; return (Math.ceil(v * 10 ** s - 1e-9) / 10 ** s).toFixed(s); };
      put(d[0] + " MHZ, " + d[1] + " BITS", 1, 15.2, 1); put("MISSED " + (d[2] > 0 && d[2] < .1 ? "<0.1" : d[2] < 100 && d[2] > 99.9 ? ">99.9" : d[2].toFixed(1)) + " %", 26, 15.2, .8); put("WORST OF 500 " + up(d[4]) + " MRAD", 1, 16.2, .8); put("BOUND " + (d[5] === null ? "NONE" : up(d[5]) + " MRAD"), 26, 16.2, .8); }
    else put("DESIGN " + pad(n + 1, 3) + " OF 200", 1, 15.2, 1);
    put("BOUND OK " + pad(cnt[2], 3) + "  SAMPLES OK " + pad(cnt[1], 3) + "  FAILS " + pad(cnt[0], 3), 1, 17.3, .7);
  },
  end: () => [["A LATE COMMAND LEAVES THE MOTOR AT ITS OLD", 1], ["VOLTAGE, AND THE JOINT DRIFTS.", 1], [""], ["83 DESIGNS   BOUND WITHIN 1 MRAD", 1], ["43 DESIGNS   ALL SAMPLES PASS, NO PROOF"], ["74 DESIGNS   A SAMPLE FAILS"], [""], ["ONE SIMULATED JOINT. NO PHYSICAL CONTROLLER", .55], ["WAS TESTED.", .55]] },

{ key: "WORLDS", name: "MANY WORLDS", sub: "262,144 AT ONCE", data: "worlds", play: 13.5,
  head: "MANY WORLDS", dial: { label: "GPUS", show: [2, 4, 8, 16, 32], at: 4 },
  load: () => [[row("SCENE", "A GRIPPER LIFTS A BOX")], [row("WORLDS", "262,144, INDEPENDENT")], [row("SIMULATED TIME", "2 S IN EACH WORLD")], [row("CARDS", "1 TO 32 H100")], [row("TIMED", "START TO CHECKED POSITIONS")], [row("NOT TIMED", "SET-UP AND COMPILATION")]],
  draw(u, d) {
    const n = this.dial.show[this.dial.at], t = u * this.play, T = [d.lift[1], d.lift[n]], field = (y, k, time) => {
      const p = clamp(t / time), cw = 896 / k; for (let i = 0; i < k; i++) { const x = 32 + i * cw, w = cw - (k > 1 ? 4 : 0), cols = Math.floor(w / 6); for (let c = 0; c < cols; c++) { const on = c / cols < p; g.globalAlpha = on ? .85 : .16; g.fillStyle = "#fff"; for (let r = 0; r < 20; r++) if (on || !((c + r) % 3)) g.fillRect(x + c * 6, y + r * 8, 4, 5); } } g.globalAlpha = 1; };
    put("PLAYED BACK IN REAL TIME", 1, 2, .55);
    put("1 GPU", 1, 3.2, .9); put(pad(Math.min(t, T[0]).toFixed(2), 6) + " S", 38, 3.2, 1); field(156, 1, T[0]);
    put(n + " GPUS", 1, 9.2, .9); put(pad(Math.min(t, T[1]).toFixed(2), 6) + " S", 38, 9.2, 1); if (t >= T[1]) put(" DONE ", 30, 9.2, 1, true); if (t >= T[0]) put(" DONE ", 30, 3.2, 1, true); field(372, n, T[1]);
    put("262,144 WORLDS EACH", 1, 15.5, .7); if (t >= T[0]) put((T[0] / T[1]).toFixed(1) + " TIMES AS FAST", 26, 15.5, 1);
  },
  end() { const d = DATA.worlds, n = this.dial.show[this.dial.at]; return [[n + " GPUS FINISH " + (d.lift[1] / d.lift[n]).toFixed(1) + " TIMES AS FAST AS ONE.", 1], ["SAME ORDER, SAME BYTES IN THE FINAL POSITIONS.", 1], [""], ["32 GPUS   LIFT     27.9 TIMES"], ["          PILE     " + d.pile.toFixed(1) + " TIMES"], ["          DRAWER   30.0 TIMES"], [""], ["MEDIAN OF FIVE CALLS, WITHOUT SET-UP.", .55]]; } }];

// ---- what the screen shows
let mode = "boot", t0 = 0, cur = 0, typed = "", hover = -1, held = false, user = false, note = "", shift = 0;
const say = document.getElementById("say"), now = () => performance.now() / 1000;
const bar = (a, b) => put(" " + a.padEnd(46 - b.length) + b + " ", 0, 0, .62, true);
const loadT = (p) => p._load || (p._load = p.load());
function go(m, p) { mode = m; t0 = now(); shift = 0; note = ""; if (p !== undefined) { cur = p; PROG[p]._load = null; need(PROG[p].data); need(PROG[(p + 1) % 6].data); } gate.classList.toggle("near", user && m !== "menu" && m !== "boot"); if (user && m === "run") say.textContent = "Replaying " + PROG[cur].name.toLowerCase() + "."; if (user && m === "end") say.textContent = PROG[cur].end().map((r) => r[0]).join(" "); }
function menu(t) {
  bar("LEAPSIM", "PHYSICS TERMINAL"); put("SELECT A PROGRAM", 1, 2, .6);
  PROG.forEach((p, i) => { if (t < i * .07) return; const s = ` ${i + 1}  ${p.name.padEnd(17)}${p.sub.padEnd(25)}`; put(s, 0, 4 + i * 1.5, i === hover ? 1 : .85, i === hover); });
  put("EVERY RUN IS REPLAYED FROM RECORDED DATA.", 1, 14.4, .55); put(note || "TYPE A NUMBER, OR CLICK A LINE.", 1, 15.5, .55); put("> " + typed, 1, 17.6, .95); if (Math.floor(t * 2) % 2 === 0) put(" ", 3 + typed.length, 17.6, .9, true);
}
function frame(t) {
  const p = PROG[cur], d = DATA[p.data];
  if (mode === "boot") { put("LEAPSIM", 6, 5, clamp(t * 1.4), false, 5); if (t > .9) put("ONE LAW. MANY WORLDS.".slice(0, Math.floor((t - .9) * 30)), 13, 11.5, .8); if (t > 2.2) put("READY", 21, 14, Math.floor(t * 3) % 2 ? .9 : .3); if (t > 3.4) go("menu"); return; }
  if (mode === "menu") { menu(t); if (!user && !calm && t > 5.5) go("load", cur); return; }
  bar("PROGRAM " + (cur + 1) + "  " + p.name, "RECORDED RUN");
  if (mode === "load") {
    if (d && p.ready && !p.words) { p.ready(); } if (!d) { need(p.data); type([["INITIATE " + p.head, 1], ["LOADING RECORDED RUN ...", .6]], t, 2); return; }
    const e = type([["> INITIATE " + p.head + " SIMULATION", 1, .35], ["", 0, .1], ...loadT(p)], t, 2), v = clamp((t - e) / 1.1); if (t > e) { put("LOADING RUN", 1, 13.4, .7); gauge(260, 13.4 * CH + 6, 560, v); put(pad(Math.floor(v * 100), 3) + "%", 43, 13.4, .7); }
    if (t > e) strip(p, 15.2); if (t > e + 1.5) go("run"); return;
  }
  if (mode === "run") { const u = clamp((t + shift) / p.play); p.draw(u, d); strip(p, 18.6); if (!p.dial) put("< BACK   FORWARD >", 1, 18.6, .45); put("0 MENU", 41, 18.6, .45); if (t + shift > p.play + 1.6) go("end"); return; }
  const e = type(p.end(), t, 2.4); if (t > e && p.after) p.after(t - e); if (t > e) { strip(p, 17.2); put("ENTER  RUN AGAIN     0  MENU     N  NEXT", 1, 18.6, .6); }
  if (!user && t > e + (p.after ? 5 : 3.5)) { cur = (cur + 1) % 6; go("load", cur); } if (user && t > 45 && !held) { user = false; go("menu"); }
}
// ---- hands
function turn(s, v) { const p = PROG[cur]; if (mode === "menu") { hover = (hover + s + 6) % 6; return; } if (v && p.bits !== undefined) { p.bits = (p.bits + s + 10) % 10; if (mode === "end") go("run"), shift = p.play * .8; return; } if (v) return; if (p.dial && p.dial.show.length) { p.dial.at = (p.dial.at + s + p.dial.show.length) % p.dial.show.length; if (cur === 4) { const keep = p.play * .8; if (mode !== "load") { go("run"); shift = keep; } } else go("run"); } else if (mode === "run") shift = clamp(shift + s * p.play * .06, -(now() - t0), p.play - (now() - t0)); }
function start(i) { user = true; typed = ""; go("load", i); }
function leave() { user = false; hover = -1; typed = ""; go("menu"); say.textContent = ""; }
function enter() {
  if (mode === "menu") { const s = typed.trim().replace(/^(RUN|INITIATE|START|OPEN)\s+/, ""); const i = s === "" ? hover : /^[1-6]$/.test(s) ? +s - 1 : PROG.findIndex((p) => s.length > 2 && (p.name.includes(s) || p.key.includes(s) || p.sub.includes(s))); if (i >= 0) start(i); else if (s) { note = s === "HELP" || s === "LIST" ? "1 TO 6, OR A NAME SUCH AS WHIP." : "UNKNOWN PROGRAM. TRY 1 TO 6."; typed = ""; } else note = "TYPE A NUMBER FROM 1 TO 6."; }
  else start(cur);
}
let inView = true;
addEventListener("keydown", (e) => {
  if (!inView || e.metaKey || e.ctrlKey || e.altKey || /^(INPUT|TEXTAREA|SELECT)$/.test(e.target.tagName)) return;
  const k = e.key, mine = document.activeElement === glass || gate.classList.contains("near");
  if (/^[1-6]$/.test(k) && !typed) { user = true; start(+k - 1); }
  else if (k === "Escape" || (k === "0" && mode !== "menu")) { if (mode === "menu" && !typed) return; leave(); }
  else if (k === "ArrowLeft" && mine) turn(-1); else if (k === "ArrowRight" && mine) turn(1);
  else if (k === "ArrowUp" && document.activeElement === glass) turn(mode === "menu" ? -1 : 1, true); else if (k === "ArrowDown" && document.activeElement === glass) turn(mode === "menu" ? 1 : -1, true);
  else if (k === "Enter" && (mine || typed) && !/^(A|BUTTON)$/.test(e.target.tagName)) enter();
  else if (k === "Backspace" && typed) typed = typed.slice(0, -1);
  else if (k.toLowerCase() === "n" && mine && mode !== "menu") start((cur + 1) % 6);
  else if (/^[a-z0-9 ]$/i.test(k) && mode === "menu" && (k !== " " || typed) && typed.length < 28) { user = true; note = ""; typed += k.toUpperCase(); t0 = now() - 1; }
  else return;
  e.preventDefault();
});
const cell = (e) => { const r = glass.getBoundingClientRect(), u = (e.clientX - r.left) / r.width, v = (e.clientY - r.top) / r.height; return [((u - .5) * PADX + .5) * W / CW, ((v - .5) * PADY + .5) * H / CH]; };
const PADX = 1.09, PADY = 1.09, onLine = (y) => { const i = Math.floor((y - 3.8) / 1.5); return i >= 0 && i < 6 ? i : -1; };
glass.addEventListener("pointermove", (e) => { const c = cell(e); hover = mode === "menu" ? onLine(c[1]) : -1; glass.style.cursor = mode === "menu" && hover < 0 ? "default" : "pointer"; });
glass.addEventListener("pointerleave", () => { hover = -1; });
glass.addEventListener("click", (e) => {
  const [x, y] = cell(e); glass.focus({ preventScroll: true });
  if (mode === "boot" || (!user && mode !== "menu")) { if (mode === "boot") go("menu"); else start(cur); return; }
  if (mode === "menu") { const i = onLine(y); if (i >= 0) start(i); return; }
  if (mode === "end" && y > 18.2) { if (x > 33) start((cur + 1) % 6); else if (x > 20) leave(); else start(cur); return; }
  if (mode === "run" && y > 18 && x > 39) { leave(); return; }
  if (mode === "load") { go("run"); return; } turn(x < 24 ? -1 : 1);
});
document.querySelectorAll("[data-run]").forEach((b) => b.addEventListener("click", () => { start(+b.dataset.run); }));
const back = document.getElementById("back"); if (back) back.addEventListener("click", leave);

// ---- the glass: a mesh measured in the rendered scene, so text bends with the tube
const gl = glass.getContext("webgl2", { premultipliedAlpha: true, antialias: true, alpha: true });
let paint, fit;
if (gl) {
  const sh = (k, s) => { const o = gl.createShader(k); gl.shaderSource(o, s); gl.compileShader(o); return o; }, pr = gl.createProgram();
  gl.attachShader(pr, sh(gl.VERTEX_SHADER, "#version 300 es\nin vec4 a;out vec2 v;void main(){v=a.zw;gl_Position=vec4(a.xy,0.,1.);}"));
  gl.attachShader(pr, sh(gl.FRAGMENT_SHADER, `#version 300 es
precision highp float;in vec2 v;out vec4 o;uniform sampler2D s;uniform float t,b;
void main(){vec2 p=(v-.5)*vec2(1.09)+.5;vec2 q=abs(v-.5)-vec2(.5-.075,.5-.1);float e=length(max(q/vec2(.075,.1),0.));float edge=1.-smoothstep(.86,1.,e);
float x=texture(s,p).r;float glow=textureLod(s,p,2.).r*.35+textureLod(s,p,3.5).r*.42+textureLod(s,p,5.).r*.5;
if(p.x<0.||p.x>1.||p.y<0.||p.y>1.){x=0.;}
float roll=.05*smoothstep(.12,0.,abs(fract(p.y*.8-t*.11)-.5));float i=x*1.12+glow*.62;
vec3 c=mix(vec3(1.,.40,.055),vec3(1.,.84,.50),smoothstep(.45,1.5,i))*i;c+=vec3(1.,.45,.09)*(.020+roll*.35);
float n=fract(sin(dot(gl_FragCoord.xy+t*61.,vec2(12.9898,78.233)))*43758.5453);c*=.95+.07*n;c*=1.-.018*sin(t*47.);
vec2 w=v-.5;c*=1.-.75*dot(w,w);c=min(c*edge*b,1.);o=vec4(c,max(c.r,max(c.g,c.b)));}`));
  gl.linkProgram(pr); gl.useProgram(pr); const vb = gl.createBuffer(), loc = gl.getAttribLocation(pr, "a"); let count = 0, box = null;
  gl.bindTexture(gl.TEXTURE_2D, gl.createTexture()); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.LINEAR_MIPMAP_LINEAR); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE);
  const ut = gl.getUniformLocation(pr, "t"), ub = gl.getUniformLocation(pr, "b"), tall = matchMedia("(max-aspect-ratio: 4/5)");
  const lay = () => { const G = SCREEN[tall.matches ? "tall" : "wide"], X = G.flat().map((p) => p[0]), Y = G.flat().map((p) => p[1]); box = [Math.min(...X), Math.min(...Y), Math.max(...X), Math.max(...Y)]; const w = box[2] - box[0], h = box[3] - box[1]; Object.assign(glass.style, { left: box[0] * 100 + "%", top: box[1] * 100 + "%", width: w * 100 + "%", height: h * 100 + "%" });
    const V = [], nr = G.length, nc = G[0].length, at = (j, i) => V.push((G[j][i][0] - box[0]) / w * 2 - 1, 1 - (G[j][i][1] - box[1]) / h * 2, i / (nc - 1), j / (nr - 1)); for (let j = 0; j < nr - 1; j++) for (let i = 0; i < nc - 1; i++) { at(j, i); at(j + 1, i); at(j, i + 1); at(j, i + 1); at(j + 1, i); at(j + 1, i + 1); }
    gl.bindBuffer(gl.ARRAY_BUFFER, vb); gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(V), gl.STATIC_DRAW); gl.enableVertexAttribArray(loc); gl.vertexAttribPointer(loc, 4, gl.FLOAT, false, 0, 0); count = V.length / 4; };
  fit = () => { lay(); const r = Math.min(devicePixelRatio || 1, 2) * (tall.matches ? 1 : 1.5), k = Math.min(1, 1500 / (glass.offsetWidth * r)); glass.width = glass.offsetWidth * r * k; glass.height = glass.offsetHeight * r * k; gl.viewport(0, 0, glass.width, glass.height); };
  paint = (t) => { gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, gl.RGBA, gl.UNSIGNED_BYTE, buf); gl.generateMipmap(gl.TEXTURE_2D); gl.uniform1f(ut, calm ? 0 : t % 1000); gl.uniform1f(ub, 1); gl.clearColor(0, 0, 0, 0); gl.clear(gl.COLOR_BUFFER_BIT); gl.drawArrays(gl.TRIANGLES, 0, count); };
} else {
  const c = glass.getContext("2d"), tall = matchMedia("(max-aspect-ratio: 4/5)"); glass.style.mixBlendMode = "screen";
  fit = () => { const G = SCREEN[tall.matches ? "tall" : "wide"], a = G[0][0], b = G[G.length - 1][G[0].length - 1]; Object.assign(glass.style, { left: a[0] * 100 + "%", top: a[1] * 100 + "%", width: (b[0] - a[0]) * 100 + "%", height: (b[1] - a[1]) * 100 + "%" }); glass.width = W; glass.height = H; };
  paint = () => { c.globalCompositeOperation = "source-over"; c.drawImage(buf, 40, 30, W - 80, H - 60); c.globalCompositeOperation = "multiply"; c.fillStyle = "#ffb050"; c.fillRect(0, 0, W, H); };
}
fit(); addEventListener("resize", fit);
new IntersectionObserver((e) => { inView = e[0].isIntersecting; if (inView) loop(); }, { threshold: .15 }).observe(gate);
let last = 0, live = false;
function loop() { if (live) return; live = true; requestAnimationFrame(tick); }
function tick(ms) {
  if (!inView || document.hidden) { live = false; return; } requestAnimationFrame(tick); if (ms - last < 30) return; const gap = (ms - last) / 1000; last = ms; if (gap > 1 && gap < 1e5 && t0) t0 += gap - .03;
  const trail = mode === "run" && cur < 4; g.fillStyle = "#000"; g.globalAlpha = .92; if (trail) { g.fillRect(0, 0, W, 112); g.fillRect(0, 552, W, H - 552); g.globalAlpha = .4; g.fillRect(0, 112, W, 440); } else g.fillRect(0, 0, W, H); g.globalAlpha = 1; frame(now() - t0); paint(ms / 1000);
}
document.addEventListener("visibilitychange", () => { if (!document.hidden) loop(); });
if (calm) go("menu"); else go("boot"); need("voyager"); loop();
window.leapTerminal = { go, start, leave, turn, get mode() { return mode; }, PROG, set shift(v) { shift = v; } };
})();
