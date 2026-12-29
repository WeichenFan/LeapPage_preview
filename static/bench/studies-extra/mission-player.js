// Missions of the terminal. Each one replays recorded simulations: a task, many futures, the set of each choice,
// the choice, the act. The numbers come from static/data/m_*.json, the pictures from missions.js.
(() => {
const gate = document.querySelector(".gate"), glass = document.getElementById("glass"), wide = document.getElementById("vision"), say = document.getElementById("say");
if (!gate || !glass || !window.MISSIONS) return;
const calm = matchMedia("(prefers-reduced-motion: reduce)").matches;
const AMBER = [1, .43, .085], HOT = [1, .82, .55], ICE = [.42, .7, 1], WHITE = [.95, .97, 1];
const clamp = (v, a = 0, b = 1) => Math.max(a, Math.min(b, v)), mix = (a, b, u) => a + (b - a) * u, ease = (u) => { u = clamp(u); return u * u * (3 - 2 * u); };
const num = (v, d = 0) => v.toFixed(d).replace(/\B(?=(\d{3})+(?!\d))/g, ",");
const STEPS = [["TASK", 5.2], ["FUTURES", 8], ["SETS", 5.5], ["CHOICE", 5.5], ["ACT", 8.5], ["RESULT", 9]];
const list = window.MISSIONS, DATA = {}, asked = {};
const need = (m) => asked[m.id] || (asked[m.id] = fetch(document.documentElement.dataset.site+"static/data/m_" + m.id + ".json?v=1227n").then((r) => { if (!r.ok) throw 0; return r.json(); }).then((d) => { DATA[m.id] = d; }).catch(() => { delete asked[m.id]; }));

const projection = document.getElementById("projection");
const exit = document.getElementById("back");
const missionName = document.getElementById("mission-label");
let previous, plain = false;
function fallback() {
  if (plain) return;
  plain = true;
  gate.classList.add("no-light");
  const note = gate.querySelector(".no-webgl");
  const foot = gate.querySelector(".footnote");
  foot.textContent = "Interactive playback requires WebGL 2. Choose a mission to read its recorded result.";
  foot.after(note);
  note.hidden = false;
  let ticket = 0;
  const choose = async (button) => {
    const id = ++ticket, m = list[Number(button.dataset.run)];
    gate.querySelectorAll("[data-run]").forEach(b => b.setAttribute("aria-pressed", String(b === button)));
    note.textContent = "Loading the recorded result…";
    await need(m);
    if (ticket !== id) return;
    const d = DATA[m.id];
    if (!d) { note.textContent = "The recording could not be loaded. Select the mission again to retry."; return; }
    const pick = d.candidates[d.chosen];
    note.textContent = [m.title.join(" "), pick.long || pick.label, ...m.result(d)].join("\n");
  };
  gate.querySelectorAll("[data-run]").forEach(b => b.addEventListener("click", e => {
    e.stopImmediatePropagation();
    choose(b);
  }, true));
  choose(gate.querySelector("[data-run]"));
}
function overlay(open) {
  document.documentElement.classList.toggle("in-terminal",open);
  if (open) {
    projection.inert = false;
    projection.setAttribute("aria-hidden","false");
    wide.focus({preventScroll:true});
  } else {
    previous?.focus({preventScroll:true});
    projection.inert = true;
    projection.setAttribute("aria-hidden","true");
  }
}

let tube = null, view = null;
try { tube = new Vision(glass); } catch { fallback(); return; }
let mode = "boot", at = 0, cur = 0, step = 0, sel = null, user = false, hover = -1, typed = "", paused = false;
const now = () => performance.now() / 1000;
const go = (m) => { mode = m; at = now(); };
function begin(i, s = 0) { cur = (i + list.length) % list.length; step = s; sel = null; paused = false; need(list[cur]); need(list[(cur + 1) % list.length]); go("run"); if (user) { missionName.textContent = list[cur].menu; say.textContent = list[cur].title.join(" "); } }
function next() { if (step < 5) { step++; at = now(); } else begin(cur + 1); }
function enter(i, trigger = null) {
  if (plain) return;
  if (!user) previous = trigger || document.activeElement;
  user = true; typed = ""; gate.classList.add("near");
  if (!view) { try { view = new Vision(wide); } catch { leave(); fallback(); return; } fit(); }
  begin(i); overlay(true); loop();
}
function leave() { user = false; sel = null; gate.classList.remove("near"); overlay(false); say.textContent = ""; hover = -1; typed = ""; go("menu"); }

// ---- the frame of every mission
function hud(V, m, d, S) {
  const small = V.W / V.H < 1.45 || V.tube, c = V.cell, L = V.tube ? c * 1.4 : small ? c * 1.6 : c * 3.4, R = V.W - L, row = c * 2.25, T = V.tube ? c * 1.1 : small ? c * 9 : c * 3.2, B = V.H - (V.tube ? c * 1.6 : c * 3.2);
  const txt = (s, x, y, k, col, b, inv) => V.text(s, x, y, c * k, col, b, inv), typing = (s, t, speed = 60) => s.slice(0, Math.max(0, Math.floor(t * speed)));
  if (step > 0) { V.dim(0, V.H, small ? V.W * 2.2 : V.W * .52, -c * (small ? V.tube ? 12 : 30 : step === 5 ? 27 : 19), .96); V.dim(0, 0, small ? V.W * 2.2 : V.W * .46, c * (small ? V.tube ? 9 : 19 : 12), .93); if (!small && (step < 4 || sel !== null) && step > 1) V.dim(V.W, V.H, -V.W * .5, -c * 17, .93); }
  // the task, large at first, then a headline
  const cols = Math.floor((R - L) / c);
  const g = ease((S.time - STEPS[0][1] + 1) / 1), longest = Math.max(...m.title.map((s) => s.length)), k0 = Math.min(V.tube ? 1.75 : small ? 1.62 : 4.4, (R - L) / c / longest), k1 = V.tube ? 1 : small ? 1 : 1.55, k = mix(k0, k1, g);
  const h0 = m.title.length * k0 * c * 2.3, y0 = V.tube ? V.H * .22 : V.H * .36 - h0 / 2, ty = mix(y0, T + (small ? row : 0), g), t0 = S.time - .5;
  let sent = 0; m.title.forEach((s, i) => { const vis = typing(s, t0 - sent / 34, 34); sent += s.length; txt(vis, L, ty + i * k * c * 2.3, k, HOT, mix(1.15, .95, g)); if (S.time < 3.4 && vis.length < s.length && vis.length) txt(" ", L + vis.length * k * c, ty + i * k * c * 2.3, k, AMBER, 1, true); });
  if (step === 0) {
    const out = 1 - clamp(g * 4); txt("MISSION " + (cur + 1), L, y0 - c * 3.6, 1, AMBER, .8 * clamp(S.time * 2) * out);
    const y = y0 + h0 + c * 2.2, Q = small && !V.tube ? d.unknown.slice(0, d.unknown.length > 5 ? 4 : 5).flatMap((q, k) => [[k ? q[0] : "UNKNOWN: " + q[0], .95], ...wrap("  " + q[1], cols).map((s) => [s, .6])]) : d.unknown.slice(0, V.tube ? 3 : 6).map((q, k) => [((k ? "         " : "UNKNOWN  ") + q[0] + ": " + q[1]).slice(0, cols), .85]);
    const limit = V.tube ? 3 : small ? 5 : 6;
    if (d.unknown.length > limit) Q.splice(small && !V.tube ? Q.length : Q.length - 1, 1, ["+ " + (d.unknown.length - limit + 1) + " MORE VARIABLES", .85]);
    Q.forEach(([s, b], k) => { const t = S.time - 2 - k * .16; if (t > 0) txt(typing(s, t, 110), L, y + k * row, 1, AMBER, b * out); });
  }
  // where we are
  if (!small) { let x = R - STEPS.slice(0, 5).reduce((a, s) => a + s[0].length + 3, -3) * c; STEPS.slice(0, 5).forEach(([s], i) => { const on = i === Math.min(step, 4); txt(s, x, c * 3.2, 1, on ? HOT : AMBER, on ? 1.1 : i < step ? .5 : .22); x += (s.length + 3) * c; }); }
  else if (step > 0 && step < 5 && !V.tube) txt(STEPS[step][0], R - STEPS[step][0].length * c, T, 1, HOT, 1);
  // the choices: one bar for each, the height is the share of worlds that reach the goal
  const N = d.candidates.length, bw = V.tube ? (R - L) * .5 : small ? R - L : Math.min(V.W * .36, c * 52), bh = V.tube ? c * 3.4 : c * 4.6, bx = R - bw, by = B - (V.tube ? 0 : row * 1.5), pick = sel ?? d.chosen, show = ease((S.time - S.from[2]) / 1.6);
  if (show > 0 && (step < 4 || sel !== null)) {
    const w = bw / N, up = [], ok = [], hot = []; d.candidates.forEach((q, i) => { const x = bx + (i + .5) * w, r = clamp((show * 1.4 - i / N * .4)), y = by - Math.max(1.5, (q.p ?? (q.pass ? 1 : .06)) * bh * r), p = [[x, by], [x, y]]; (i === S.focus ? hot : good(d, q) ? ok : up).push(p); });
    const lw = clamp(w * .32 / V.px, .8, 5); V.flat(up, AMBER, .5, lw); V.flat(ok, ICE, .8, lw); V.flat(hot, WHITE, 1.5, lw * 1.25); V.flat([[[bx, by + c * .5], [bx + bw, by + c * .5]]], AMBER, .3, .7);
    if (S.focus >= 0) { const q = d.candidates[S.focus], s = String(q.label), x = clamp(bx + (S.focus + .5) * w - s.length * c / 2, bx, bx + bw - s.length * c); txt(s, x, by - bh - c * 2.2, 1, WHITE, 1); }
    if (!V.tube) txt(m.axis, bx, by + c * 1.1, small ? .8 : .85, AMBER, .6); V.bars = { x: bx, w: bw, y: by - bh - c * 3, h: bh + c * 5, n: N };
  } else V.bars = null;
  // the sentence of this step: small lines at the bottom, one large line above them
  const by2 = small && !V.tube ? (V.bars ? by - bh - c * 5 : B) : B - (V.tube ? 0 : row * .5), rows = [], put = (s, b, col = AMBER) => rows.push(...wrap(s, cols).map((s) => [s, b, col])); let head = "", big = 3, hc = HOT;
  if (step === 1) { head = num(Math.round(d.worlds_total * Math.pow(ease(S.u * 1.25), 2.2))); put(V.tube ? (m.selection ? "SELECTION RUNS" : "POSSIBLE FUTURES") : m.futures || "POSSIBLE FUTURES, EACH ONE SIMULATED", .9); if (!V.tube) put(m.count ? m.count(d) : N + " CHOICES. EVERY UNKNOWN DRAWN AGAIN IN EACH WORLD.", .55); }
  if (step === 2) { put(m.setHead || "PROBABILISTIC REACHABLE SET", 1.1, ICE); if (!V.tube) m.sets.forEach((s) => put(s, .7)); }
  if (step === 3 || step === 4) {
    const q = d.candidates[S.focus], w = m.say(d, q); if (S.focus === d.chosen) w[1] = m.rule; head = (S.settled ? (sel === null ? "CHOSEN: " : "WHAT IF: ") : "TRYING: ") + (V.tube || small ? q.label : q.long || q.label); big = 1.6; hc = S.settled ? WHITE : HOT;
    put(w[0], .95, good(d, q) ? ICE : AMBER); if (!V.tube) put(sel === null && S.settled ? step === 4 ? m.act : m.rule : w[1], .6);
  }
  if (step === 5) { const r = m.result(d); head = r[0]; hc = WHITE; r.slice(1, V.tube ? 2 : 5).forEach((s, i, a) => { const p = S.t - 1.4 - i * .5; if (p > 0 || !V.tube) put(p > 0 ? typing(s, p, 70) : "", !i ? .9 : i === a.length - 1 ? .5 : .75, i ? AMBER : ICE); }); }
  big = Math.min(big, V.tube ? 1.5 : small ? 1.9 : 4, (R - L) / c / Math.max(1, head.length)); const live = step === 1 || (step === 3 && !S.settled);
  rows.forEach(([s, b, col], i, a) => txt(live && step === 3 ? s : step === 5 ? s : typing(s, S.t - .15 - i * .12, 90), L, by2 - (a.length - 1 - i + .3) * row, V.tube ? .92 : 1, col, b));
  if (head) txt(live ? head : typing(head, S.t + (step === 5 ? -.4 : step === 3 ? 9 : .1), step === 5 ? 26 : 60), L, by2 - (rows.length - .5) * row - big * c * 1.75, big, hc, 1.15);
  if (!V.tube) { const s = small ? "TAP: NEXT STEP" : "SPACE  NEXT STEP     ARROWS  TRY ANOTHER CHOICE     N  NEXT MISSION"; txt(s, L, V.H - c * 2.1, small ? .8 : .8, AMBER, .42); }
}
const wrap = (s, n) => { const o = []; let r = ""; for (const w of String(s).split(" ")) { if (r && (r + " " + w).length > n) { o.push(r); r = w; } else r = r ? r + " " + w : w; } o.push(r); return o; };
const good = (d, q) => q.pass !== undefined ? q.pass : q.lo >= .99;

function mission(V) {
  const m = list[cur], d = DATA[m.id]; if (!d) { need(m); V.text("LOADING", V.W * .5 - V.cell * 3.5, V.H * .5, V.cell, AMBER, .5 + .4 * Math.sin(now() * 6)); at = now(); return; }
  V.made = V.made || {}; if (!V.made[m.id]) V.made[m.id] = m.build(V, d);
  const t = now() - at, from = STEPS.reduce((a, s) => (a.push(a[a.length - 1] + s[1]), a), [0]), time = from[step] + Math.min(t, STEPS[step][1]);
  const S = { step, t, u: clamp(t / STEPS[step][1]), time, from, N: d.candidates.length, calm };
  // progress of each part, all from 0 to 1
  S.part = (i, a = 0, b = 1) => clamp(((time - from[i]) / STEPS[i][1] - a) / (b - a)); S.ease = (i, a, b) => ease(S.part(i, a, b));
  const pick = sel ?? d.chosen, scan = S.part(3, .06, .72); S.settled = sel !== null || step > 3 || scan >= 1; S.what = sel !== null;
  S.focus = step < 3 && sel === null ? -1 : S.settled ? pick : scan <= 0 ? 0 : (() => { const w = S.N, q = scan * 1.35; return q < 1 ? Math.min(w - 1, Math.floor(q * w)) : Math.round(mix(w - 1, pick, ease((q - 1) / .35))); })();
  const w = new Float32Array(64), s = S.part(2, .1, .6), c = step >= 3 || sel !== null ? (step > 3 || sel !== null ? 1 : ease(S.t / .5)) : 0, gone = S.settled ? (step > 3 || sel !== null ? 1 : S.ease(3, .72, .95)) : 0;
  d.candidates.forEach((q, i) => { if (i > 63) return; const base = mix(1, good(d, q) ? 1.25 : .3, s); w[i] = mix(mix(base, i === S.focus ? 1.7 : .16, c), i === S.focus ? 1.7 : .012, gone); }); S.wt = w; S.gone = gone; S.good = d.candidates.map((q) => good(d, q));
  S.only = (i, v = 1) => { const o = new Float32Array(64); o[i] = v; return o; }; S.where = (f) => { const o = new Float32Array(64); for (let i = 0; i < S.N; i++) if (f(i)) o[i] = w[i]; return o; };
  m.draw(V, V.made[m.id], d, S); hud(V, m, d, S);
  if (!paused && t > STEPS[step][1]) { if (user && step === 5) { if (t > 40) leave(); } else next(); }
}
function menu(V, t) {
  const c = V.cell; V.text("LEANSIM", c * 1.6, c * 1.4, c * 1.5, HOT, 1); V.text("SEE EVERY FUTURE. CHOOSE ONE.", c * 1.6, c * 4.6, c, AMBER, .75);
  list.forEach((m, i) => { if (t < .25 + i * .09) return; const y = c * (8.3 + i * 3.15), on = i === hover; V.text((i + 1) + "  " + m.menu.padEnd(on ? 41 : 0), c * 1.6, y, c, on ? AMBER : HOT, on ? 1 : .85, on); });
  V.text("> " + typed, c * 1.6, c * 28.4, c, HOT, .9); if (Math.floor(t * 2) % 2 === 0) V.text(" ", c * (3.6 + typed.length), c * 28.4, c, AMBER, 1, true);
  if (!user && !calm && t > 5 && !typed) begin(cur);
}
function boot(V, t) {
  const c = V.cell, s = "LEANSIM"; V.text(s.slice(0, Math.floor(t * 9)), V.W / 2 - c * 4.2 * 3.5, V.H * .36, c * 4.2, HOT, 1.1); if (t > 1.1) V.text("ONE LAW. MANY WORLDS.".slice(0, Math.floor((t - 1.1) * 30)), V.W / 2 - c * 10.5, V.H * .58, c, AMBER, .85); if (t > 2.9) go("menu");
}
// ---- hands
function other(s) { const d = DATA[list[cur].id]; if (!d || !user) return; const n = d.candidates.length; sel = clamp((sel ?? d.chosen) + s, 0, n - 1); if (sel === d.chosen) sel = null; if (step < 4) { step = 4; } at = now(); say.textContent = d.candidates[sel ?? d.chosen].label; }
function submit() { const s = typed.trim().replace(/^(RUN|INITIATE|START|OPEN)\s+/, ""), i = s === "" ? hover : /^\d$/.test(s) ? +s - 1 : list.findIndex((m) => s.length > 2 && (m.menu + " " + m.words).includes(s)); typed = ""; if (i >= 0 && i < list.length) enter(i); }
let inView = false;
addEventListener("keydown", (e) => {
  if (user && e.key === "Tab") { e.preventDefault(); (document.activeElement === exit ? wide : exit).focus({preventScroll:true}); return; }
  if ((!user && (!inView || !gate.contains(e.target))) || e.metaKey || e.ctrlKey || e.altKey || /^(INPUT|TEXTAREA|SELECT)$/.test(e.target.tagName)) return;
  const k = e.key, mine = user || document.activeElement === glass; let did = true;
  if (/^[1-9]$/.test(k) && !typed && +k <= list.length) enter(+k - 1);
  else if ((k === "Escape" || k === "0") && user) leave();
  else if (user && (k === " " || k === "Enter") && !/^(A|BUTTON)$/.test(e.target.tagName)) next();
  else if (user && k === "ArrowRight") other(1); else if (user && k === "ArrowLeft") other(-1);
  else if (user && k.toLowerCase() === "n") begin(cur + 1);
  else if (!user && mine && (k === "ArrowDown" || k === "ArrowUp")) { if (mode !== "menu") go("menu"); hover = (hover + (k === "ArrowDown" ? 1 : -1) + list.length) % list.length; }
  else if (!user && k === "Enter" && (typed || (mine && mode === "menu")) && !/^(A|BUTTON)$/.test(e.target.tagName)) submit();
  else if (!user && k === "Backspace" && typed) typed = typed.slice(0, -1);
  else if (!user && /^[a-z ]$/i.test(k) && (k !== " " || typed) && typed.length < 26) { if (mode !== "menu") go("menu"); at = now() - 1; typed += k.toUpperCase(); }
  else did = false;
  if (did) e.preventDefault();
});
const line = (e) => { const r = glass.getBoundingClientRect(), y = (((e.clientY - r.top) / r.height - .5) * 1.07 + .5) * tube.H / tube.cell, i = Math.floor((y - 7.4) / 3.15); return i >= 0 && i < list.length ? i : -1; };
glass.addEventListener("pointermove", (e) => { hover = mode === "menu" ? line(e) : -1; });
glass.addEventListener("pointerleave", () => { hover = -1; });
glass.addEventListener("click", (e) => { if (mode === "menu") { const i = line(e); if (i >= 0) enter(i); } else if (mode === "run") enter(cur); else go("menu"); });
wide.addEventListener("click", (e) => { const b = view && view.bars, r = wide.getBoundingClientRect(), x = (e.clientX - r.left) / r.width * view.W, y = (e.clientY - r.top) / r.height * view.H; if (b && x > b.x && x < b.x + b.w && y > b.y && y < b.y + b.h) { const d = DATA[list[cur].id], i = Math.floor((x - b.x) / b.w * b.n); sel = i === d.chosen ? null : i; if (step < 4) step = 4; at = now(); } else next(); });
document.querySelectorAll("[data-run]").forEach((b) => b.addEventListener("click", () => enter(+b.dataset.run, b)));
document.getElementById("back").addEventListener("click", leave);

// ---- size and clock
function fit() {
  tube.setMesh(SCREEN.wide); const [x, y, w, h] = tube.box; Object.assign(glass.style, { left: x * 100 + "%", top: y * 100 + "%", width: w * 100 + "%", height: h * 100 + "%" });
  const r = Math.min(devicePixelRatio || 1, 2), W = Math.round(glass.offsetWidth * r), H = Math.round(glass.offsetHeight * r), k = Math.min(1, 1200 / Math.max(W, 1)); tube.size(Math.max(2, W * k | 0), Math.max(2, H * k | 0), 1024, 768); tube.cell = 1024 / 48; tube.px = 1024 / 560;
  if (view) { const q = Math.min(devicePixelRatio || 1, 2), cw = wide.offsetWidth, ch = wide.offsetHeight, s = Math.min(q, 1920 / cw, 1400 / ch) * slow; view.size(Math.round(cw * s), Math.round(ch * s)); view.cell = (cw < 700 ? cw / 47 : clamp(cw / 128, 9, 15)) * s; view.px = s * clamp(cw / 1100, .8, 1.5); }
}
let slow = 1, bad = 0, last = 0, live = false;
fit(); let wait; addEventListener("resize", () => { clearTimeout(wait); wait = setTimeout(fit, 120); });
new IntersectionObserver((e) => { inView = e[0].isIntersecting; if (inView) { need(list[0]); loop(); } }, { threshold: .1 }).observe(gate);
function loop() { if (live) return; live = true; requestAnimationFrame(tick); }
function tick(ms) {
  if ((!inView && !user) || document.hidden) { live = false; last = 0; return; } requestAnimationFrame(tick); const V = user && view ? view : tube; if (!user && ms - last < (calm ? 250 : 41)) return;
  const gap = ms - last; if (last && gap > 1000) at += gap / 1000 - .03; if (user && last && gap > 34 && gap < 200) { if (++bad > 40 && slow > .55) { slow *= .8; bad = 0; fit(); } } else if (bad) bad -= .5; last = ms;
  const t = now(); V.begin(); if (mode === "boot") boot(V, t - at); else if (mode === "menu") menu(V, t - at); else mission(V); V.finish(t);
}
document.addEventListener("visibilitychange", () => { if (!document.hidden) loop(); });
go(calm ? "menu" : "boot");
window.leapTerminal = { enter, leave, next, other, jump(i, s, t = 0) { cur = i; step = s; at = now() - t; paused = true; mode = "run"; }, state: () => ({ mode, cur, step, sel, slow, bad }), DATA, bench(n = 40) { const V = view || tube, g = V.gl, p = new Uint8Array(4), a = performance.now(); for (let i = 0; i < n; i++) { V.begin(); mission(V); V.finish(now()); g.readPixels(0, 0, 1, 1, g.RGBA, g.UNSIGNED_BYTE, p); } return (performance.now() - a) / n; } };
})();
