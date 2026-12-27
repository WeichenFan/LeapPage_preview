// One small drawing engine for all figures of the page: glowing lines on black, drawn only while they are on screen.
const AMBER = [255, 170, 92], WHITE = [246, 240, 228], BLUE = [122, 176, 232], GOLD = [255, 206, 92], DIM = [150, 146, 138];
const still = matchMedia("(prefers-reduced-motion: reduce)").matches, mix = (a, b, u) => a + (b - a) * u, clamp01 = (u) => Math.min(1, Math.max(0, u)), ease = (u) => { u = clamp01(u); return u * u * (3 - 2 * u); };
class Pen {
  constructor(c) { this.c = c; }
  size(w, h, r) { this.w = w; this.h = h; this.c.setTransform(r, 0, 0, r, 0, 0); }
  clear() { const c = this.c; c.globalCompositeOperation = "source-over"; c.globalAlpha = 1; c.clearRect(0, 0, this.w, this.h); c.globalCompositeOperation = "lighter"; c.lineCap = c.lineJoin = "round"; }
  rgb(k, a) { return `rgba(${k[0]},${k[1]},${k[2]},${clamp01(a)})`; }
  path(p, shut) { const c = this.c; c.beginPath(); let on = false; for (const q of p) { if (!q) { on = false; continue; } on ? c.lineTo(q[0], q[1]) : c.moveTo(q[0], q[1]); on = true; } if (shut) c.closePath(); }
  glow(k, b, w) { const c = this.c; for (const [f, a] of [[7, .055], [3, .13], [1, .95]]) { c.lineWidth = w * f; c.strokeStyle = this.rgb(k, b * a); c.stroke(); } }
  line(p, k = WHITE, b = 1, w = 1.4) { if (b < .01 || p.length < 2) return; this.path(p); this.glow(k, b, w); }
  thin(p, k = WHITE, b = 1, w = 1) { if (b < .01 || p.length < 2) return; this.path(p); this.c.lineWidth = w; this.c.strokeStyle = this.rgb(k, b); this.c.stroke(); }
  shape(p, k = BLUE, b = .15) { if (b < .003) return; this.path(p, true); this.c.fillStyle = this.rgb(k, b); this.c.fill(); }
  ring(x, y, r, k = WHITE, b = 1, w = 1.4) { if (b < .01) return; this.c.beginPath(); this.c.arc(x, y, Math.max(0, r), 0, 7); this.glow(k, b, w); }
  dot(x, y, r, k = WHITE, b = 1) { if (b < .01) return; const c = this.c; for (const [f, a] of [[3.2, .08], [1.8, .2], [1, 1]]) { c.beginPath(); c.arc(x, y, r * f, 0, 7); c.fillStyle = this.rgb(k, b * a); c.fill(); } }
  specks(p, r, k, b) { if (b < .01) return; const c = this.c; c.fillStyle = this.rgb(k, b); c.beginPath(); for (const q of p) { c.moveTo(q[0] + r, q[1]); c.arc(q[0], q[1], r, 0, 7); } c.fill(); }
  text(s, x, y, size = 14, k = DIM, b = 1, at = "left", serif) { if (b < .01) return; const c = this.c; c.font = `${serif ? 400 : 300} ${size}px ${serif ? "Cormorant,Georgia,serif" : "Josefin,Futura,sans-serif"}`; c.textAlign = at; c.fillStyle = this.rgb(k, b); if ("letterSpacing" in c) c.letterSpacing = serif ? "0px" : size * .06 + "px"; c.fillText(s, x, y); }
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
function tick(now) { const d = Math.min(.05, (now - last) / 1000); last = now; let any = false; for (const s of scopes) if (s.on) { any = true; if (!still) s.t += d; s.paint(); } if (any && !still && !document.hidden) requestAnimationFrame(tick); else running = false; }
document.addEventListener("visibilitychange", () => { if (!document.hidden) wake(); });
document.fonts && document.fonts.ready.then(() => scopes.forEach((s) => s.paint()));
