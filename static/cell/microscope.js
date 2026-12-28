// One embedded, read-only view. No dependencies or global event handlers after destroy().
const KNOTS = 10, FRAMES = 144, COUNT = 108, HEADER = 32;
const LAST = FRAMES - 1, SIZE = HEADER + 6 * COUNT * FRAMES * KNOTS;
const PI = Math.PI, STEP_MS = 1000 / 18;
const clamp = (x, lo, hi) => Math.max(lo, Math.min(x, hi));

async function load(url) {
  const path = new URL(url, document.baseURI);
  if (path.origin !== location.origin || !/^https?:$/.test(path.protocol)) {
    throw new Error("Provide the local argon data over the same HTTP origin.");
  }
  const response = await fetch(path, {mode: "same-origin", redirect: "error"});
  if (!response.ok) throw new Error("Could not load the local argon trajectory.");
  const raw = await response.arrayBuffer();
  if (raw.byteLength !== SIZE) throw new Error("Unexpected trajectory length.");
  const bytes = new DataView(raw);
  const u16 = i => bytes.getUint16(i, true);
  const magic = String.fromCharCode(...new Uint8Array(raw, 0, 8));
  const dt = bytes.getFloat64(16, true), start = bytes.getFloat64(24, true);
  if (magic !== "LJCELL01" || u16(8) !== KNOTS || u16(10) !== FRAMES ||
      u16(12) !== COUNT || u16(14) !== 3 || !(dt > .043 && dt < .044) ||
      !(Math.abs(start - 2400 * dt) < 1e-9)) {
    throw new Error("Unexpected trajectory dimensions or clock.");
  }
  return {dt, start, coordinate: i => u16(HEADER + 2*i) / 65536 - .5};
}

const template = `
<style>
  :host{display:block;min-width:0;contain:content;color:var(--cell-text,#f3efe6);font:400 14px/1.44 system-ui,sans-serif;
    --line:var(--cell-line,#373d3f);--muted:#b6b9b8;--red:var(--cell-accent,#ec8a76);color-scheme:dark}
  *{box-sizing:border-box}
  section{container-type:inline-size;background:var(--cell-surface,#111416);padding:0 clamp(12px,2.2vw,22px) 8px;margin:0}
  .head,.footer,.controls,.readout{display:flex;align-items:center;gap:.75rem}
  .head,.footer,.readout{justify-content:space-between}
  .head{padding:.8rem 0;border-bottom:1px solid var(--line);align-items:baseline;flex-wrap:wrap}
  strong{font-size:1.03rem;font-weight:500;letter-spacing:-.016em}
  .mono{font:500 .77rem/1.4 ui-monospace,SFMono-Regular,Consolas,monospace;
        font-variant-numeric:tabular-nums;white-space:nowrap}
  .density{color:var(--red)}
  .stage{position:relative;isolation:isolate}
  canvas{display:block;width:100%;height:clamp(245px,85cqw,var(--cell-height,460px));
         cursor:grab;touch-action:pan-y pinch-zoom}
  canvas:active{cursor:grabbing}
  .corner{position:absolute;pointer-events:none;color:var(--muted);font-size:.73rem}
  .corner.top{left:0;top:10px}
  .corner.bottom{right:0;bottom:10px}
  .dot{display:inline-block;width:7px;height:7px;background:var(--red);border-radius:50%;margin:0 5px 1px 0}
  .readout{padding:.56rem 0;color:var(--muted);border-top:1px solid var(--line)}
  .readout time{color:inherit}
  button,input{color:inherit;font:inherit;cursor:pointer;touch-action:manipulation}
  button{border:1px solid var(--line);border-radius:3px;background:transparent;min-height:40px;min-width:40px;
         padding:0 9px;font-size:.84rem;display:inline-flex;align-items:center;justify-content:center}
  button:hover{background:#292f32}
  button:disabled{opacity:.36;cursor:default}
  button:focus-visible,canvas:focus-visible,input:focus-visible{outline:2px solid var(--red);outline-offset:-2px}
  button[data-play]{min-width:71px;border-color:var(--red)}
  button svg{width:15px;height:15px;fill:none;stroke:currentColor;stroke-width:1.65}
  input{flex:1 1 auto;accent-color:var(--red);height:40px;width:60px;min-width:45px;margin:0}
  .controls{gap:6px}
  .footer{flex-wrap:wrap;color:var(--muted);font-size:.76rem;gap:.2rem .7rem;padding:.6rem 0 .2rem}
  p{font-size:.78rem;color:var(--muted);margin:.35rem 0 .55rem}
  p b{color:var(--red);font-weight:500}
  @container (max-width:375px){
    .head{gap:3px .5rem}.controls{gap:4px}
    button{min-width:35px;padding:0 7px}.mono{font-size:.72rem}strong{font-size:.98rem}
    .footer{font-size:.72rem}.corner{font-size:.68rem}
  }
  @container (max-width:286px){.controls{flex-wrap:wrap}input{order:5;flex-basis:100%}}
</style>
<section aria-label="Computational microscope">
  <div class="head"><strong>Computational microscope</strong><span class="density mono"></span></div>
  <div class="stage">
    <canvas tabindex="0" role="img" aria-describedby="guide"
      aria-label="Projected periodic cell with 108 argon model atoms. Drag or use arrow keys to rotate."></canvas>
    <span class="corner top mono">108 Ar · T* 1.80</span>
    <span class="corner bottom mono"><span class="dot"></span><span data-tag></span></span>
  </div>
  <div class="mono readout"><span data-index></span><time></time></div>
  <div class="controls">
    <button type="button" data-play>Play</button>
    <button type="button" data-prev aria-label="Previous frame" title="Previous frame">
      <svg aria-hidden="true" viewBox="0 0 16 16"><path d="M3 2v12M13 2 5 8l8 6Z"/></svg></button>
    <input type="range" min="0" max="143" step="1" value="0" aria-label="Recorded frame"/>
    <button type="button" data-next aria-label="Next frame" title="Next frame">
      <svg aria-hidden="true" viewBox="0 0 16 16"><path d="M13 2v12M3 2l8 6-8 6Z"/></svg></button>
    <button type="button" data-home aria-label="Reset orientation" title="Reset orientation">
      <svg aria-hidden="true" viewBox="0 0 16 16"><path d="M2 2v5h5M2 7a6 6 0 1 1 1 5"/></svg></button>
  </div>
  <div class="footer"><span data-box></span><span data-step></span></div>
  <p data-site></p>
  <p id="guide">Drag or use arrow keys to rotate. Select a dot or use [ and ] to tag an atom.
  The dots show centers at illustrative size. At a periodic face an atom reappears on the opposite side.</p>
  <p>Equilibrium snapshots on a separate clock. The nearest sampled density selects an independent
  run, replica 1. Changing runs keeps the frame number. Atom identities belong to each run.</p>
</section>`;

function particle(coral) {
  const glyph = document.createElement("canvas");
  glyph.width = glyph.height = 112;
  const ctx = glyph.getContext("2d");
  const gradient = ctx.createRadialGradient(39, 35, 2, 56, 56, 50);
  const colors = coral ? ["#ffe4d7", "#ef9c87", "#c36153", "#7e3937", "#a76a60"]
                       : ["#fffef7", "#e7e7df", "#a5acac", "#586166", "#768085"];
  [0, .28, .70, .94, 1].forEach((p, i) => gradient.addColorStop(p, colors[i]));
  ctx.fillStyle = gradient;
  ctx.beginPath();
  ctx.arc(56, 56, 50, 0, PI*2);
  ctx.fill();
  return glyph;
}

const faces = [[0, 2, 6, 4], [1, 3, 7, 5], [0, 1, 5, 4],
               [2, 3, 7, 6], [0, 1, 3, 2], [4, 5, 7, 6]];

function drawCell(ctx, w, h, read, frame, knot, yaw, pitch, tag, glyphs) {
  const cs = Math.cos(yaw), sn = Math.sin(yaw), up = Math.sin(pitch), down = Math.cos(pitch);
  const scale = Math.min(w, h) * .555;
  const rho = (100 + knot*50) / 1000;
  const side = Math.cbrt(COUNT/rho);
  const project = (x, y, z) => ({
    x:w*.5 + scale*(cs*x-sn*y), y:h*.5 - scale*(down*z + up*(sn*x+cs*y)),
    depth:up*z - down*(sn*x+cs*y)
  });
  const corners = Array.from({length:8}, (_, i) =>
    project((i&1)-.5, ((i>>1)&1)-.5, ((i>>2)&1)-.5));
  const path = chain => {
    ctx.beginPath();
    chain.forEach(({x,y}, i) => i ? ctx.lineTo(x,y) : ctx.moveTo(x,y));
  };
  const sides = faces.map(ids => {
    const points = ids.map(i => corners[i]);
    return {points, z:points.reduce((a,p) => a+p.depth, 0)/4};
  }).sort((a,b)=>a.z-b.z);
  ctx.clearRect(0,0,w,h);
  const glow = ctx.createRadialGradient(w*.5,h*.47,0,w*.5,h*.47,scale*.93);
  glow.addColorStop(0, "rgba(101,116,120,.14)");
  glow.addColorStop(1, "rgba(101,116,120,0)");
  ctx.fillStyle = glow; ctx.fillRect(0,0,w,h);
  ctx.lineJoin = "round";
  const sheet = (surface, front) => {
    const col = Math.abs(surface.z);
    path(surface.points); ctx.closePath();
    ctx.fillStyle = front ? "rgba(206,222,222,.014)" : "rgba(150,164,170," + (.02+col*.044) + ")";
    ctx.fill();
    ctx.strokeStyle = front ? "rgba(199,211,214,.43)" : "rgba(170,184,188,.21)";
    ctx.lineWidth = front ? 1 : .75;
    ctx.stroke();
  };
  sides.slice(0,3).forEach(s => sheet(s, false));

  const base = (knot*FRAMES + frame)*COUNT*3;
  const particles = Array.from({length:COUNT}, (_, id) => {
    const j = base + id*3;
    return {...project(read(j), read(j+1), read(j+2)), id};
  }).sort((a,b) => a.depth-b.depth);
  for (const p of particles) {
    const near = clamp(.5+p.depth*.64,0,1);
    const radius = scale*.248/side;
    const size = radius*112/50;
    p.radius = radius;
    ctx.globalAlpha = p.id === tag ? 1 : .38 + .62*near;
    ctx.drawImage(glyphs[Number(p.id===tag)], p.x-size/2, p.y-size/2, size, size);
  }
  ctx.globalAlpha = 1;
  sides.slice(3).forEach(s => sheet(s, true));
  const featured = particles.find(p => p.id===tag);
  ctx.beginPath();
  ctx.arc(featured.x, featured.y, featured.radius+3.5, 0, 2*PI);
  ctx.lineWidth = 1.1;
  ctx.strokeStyle = "#ed907c";
  ctx.stroke();
  // One reduced length, with orthographic projection in the screen plane.
  const bar = Math.round(scale/side);
  ctx.strokeStyle = "#aeb5b6"; ctx.lineWidth = 1;
  path([{x:1,y:h-17}, {x:1,y:h-12}, {x:bar+1,y:h-12}, {x:bar+1,y:h-17}]);
  ctx.stroke();
  ctx.fillStyle = "#b6b9b8"; ctx.font = "11px system-ui,sans-serif";
  ctx.fillText("σ", bar+7, h-10);
  return particles;
}

/** Mount once per container. Density is reduced number density, not kg/m³. */
export async function mount(container, url) {
  if (!(container instanceof Element)) throw new TypeError("Expected a container element.");
  const data = await load(url);
  const host = document.createElement("div");
  const root = host.attachShadow({mode:"open"});
  root.innerHTML = template;
  const get = s => root.querySelector(s);
  const canvas = get("canvas"), ctx = canvas.getContext("2d");
  if (!ctx) throw new Error("Canvas 2D rendering is unavailable.");
  const playButton = get("[data-play]"), prev = get("[data-prev]"), next = get("[data-next]");
  const slider = get("input"), clock = get("time"), index = get("[data-index]");
  const label = get("[data-tag]"), site = get("[data-site]");
  const glyphs = [particle(false), particle(true)];
  const motion = window.matchMedia("(prefers-reduced-motion: reduce)");
  const lifetime = new AbortController();
  const on = (target, name, handler) => target.addEventListener(name, handler, {signal:lifetime.signal});
  let yaw = -.68, pitch = .42, frame = 0, knot = 5, tag = 0;
  let width = 0, height = 0, points = [], drag = null, destroyed = false;
  let playing = !motion.matches, visible = !("IntersectionObserver" in window);
  let handle = 0, previousTime = null, requested = .35;
  get("[data-step]").textContent = data.dt.toFixed(4) + " ps per frame";
  container.append(host);

  function paint() {
    if (destroyed || !visible || document.hidden || !width || !height) return;
    points = drawCell(ctx, width, height, data.coordinate, frame, knot, yaw, pitch, tag, glyphs);
  }
  function resize() {
    if (destroyed) return;
    const rect = canvas.getBoundingClientRect();
    const dpr = clamp(window.devicePixelRatio || 1, 1, 2.5);
    width = rect.width;
    height = rect.height;
    if (width < 1 || height < 1) return;
    canvas.width = Math.round(width*dpr);
    canvas.height = Math.round(height*dpr);
    ctx.setTransform(canvas.width/width,0,0,canvas.height/height,0,0);
    paint();
  }
  function info() {
    slider.value = String(frame);
    const text = (data.start + frame*data.dt).toFixed(3) + " ps";
    slider.setAttribute("aria-valuetext", "Frame " + (frame+1) + " of " + FRAMES + ", " + text);
    index.textContent = String(frame+1).padStart(3,"0") + " / " + FRAMES;
    clock.textContent = text;
    label.textContent = "Atom " + String(tag+1).padStart(3, "0");
    prev.disabled = frame===0;
    next.disabled = frame===LAST;
    playButton.textContent = playing ? "Pause" : frame===LAST ? "Replay" : "Play";
    paint();
  }
  function schedule() {
    if (handle) cancelAnimationFrame(handle);
    handle = 0;
    previousTime = null;
    if (!destroyed && playing && visible && !document.hidden) handle = requestAnimationFrame(tick);
  }
  function tick(now) {
    handle = 0;
    if (destroyed || !playing || !visible || document.hidden) return;
    if (previousTime === null) previousTime = now;
    if (now - previousTime >= STEP_MS) {
      // Never skip a stored frame to catch up after a slow repaint.
      previousTime = now - ((now-previousTime) % STEP_MS);
      frame++;
      if (frame>=LAST) playing = false;
      info();
    }
    if (playing) handle = requestAnimationFrame(tick);
  }
  function play() {
    if (destroyed) return;
    if (frame===LAST) frame=0;
    playing = true;
    info(); schedule();
  }
  function pause() {
    playing = false;
    info(); schedule();
  }
  function setFrame(n) {
    if (!Number.isInteger(n) || n<0 || n>LAST) throw new RangeError("Frame must be 0–143.");
    frame = n;
    pause();
  }
  function setDensity(rho) {
    if (!Number.isFinite(rho)) throw new TypeError("Expected finite reduced density.");
    requested = rho;
    const outside = rho < .1 - 1e-12 || rho > .55 + 1e-12;
    const k = clamp(Math.ceil((rho-.1)*20 - .5 - 1e-11), 0, KNOTS-1);
    const changed = k !== knot;
    knot = k;
    const selected = (100+50*k)/1000;
    const side = Math.cbrt(COUNT/selected);
    get(".density").textContent = "Cell ρ* " + selected.toFixed(3);
    get("[data-box]").textContent = "Side " + side.toFixed(2) + "σ · " + (side*.3405).toFixed(2) + " nm";
    const message = outside ? "Outside the sampled range. Showing the nearest boundary cell." : "";
    if (site.textContent !== message) {
      site.textContent = message;
      site.hidden = !outside;
    }
    if (changed) paint();
    return selected;
  }
  function home() { yaw=-.68; pitch=.42; paint(); }
  function rotate(dx, dy) {
    yaw = (yaw + dx) % (2*PI);
    pitch = clamp(pitch+dy, -1.50, 1.50);
    paint();
  }
  function toggle() { if (playing) pause(); else play(); }
  on(playButton, "click", toggle);
  on(get("[data-home]"), "click", home);
  on(prev, "click", () => setFrame(Math.max(0,frame-1)));
  on(next, "click", () => setFrame(Math.min(LAST,frame+1)));
  on(slider, "input", () => setFrame(Number(slider.value)));
  on(canvas, "keydown", e => {
    if (e.altKey || e.ctrlKey || e.metaKey) return;
    switch (e.key) {
      case "ArrowLeft": rotate(-.12,0); break;
      case "ArrowRight": rotate(.12,0); break;
      case "ArrowUp": rotate(0,.10); break;
      case "ArrowDown": rotate(0,-.10); break;
      case "Home": home(); break;
      case " ": if (!e.repeat) toggle(); break;
      case ",": setFrame(Math.max(0,frame-1)); break;
      case ".": setFrame(Math.min(LAST,frame+1)); break;
      case "[": tag = (tag+COUNT-1)%COUNT; info(); break;
      case "]": tag = (tag+1)%COUNT; info(); break;
      default: return;
    }
    e.preventDefault();
  });
  on(canvas, "pointerdown", e => {
    if (!e.isPrimary || e.button!==0) return;
    drag = {id:e.pointerId, x:e.clientX,y:e.clientY,moved:false};
    canvas.setPointerCapture(e.pointerId);
  });
  on(canvas, "pointermove", e => {
    if (!drag || e.pointerId!==drag.id) return;
    const dx=e.clientX-drag.x, dy=e.clientY-drag.y;
    if (!drag.moved && Math.hypot(dx,dy)<4) return;
    drag.moved=true; drag.x=e.clientX; drag.y=e.clientY;
    rotate(dx*.01,dy*.009);
  });
  on(canvas, "pointerup", e => {
    if (!drag || e.pointerId!==drag.id) return;
    if (!drag.moved) {
      const rect=canvas.getBoundingClientRect(), x=e.clientX-rect.left, y=e.clientY-rect.top;
      for (let i=points.length-1; i>=0; i--) {
        const p=points[i];
        if (Math.hypot(p.x-x,p.y-y) <= p.radius+3) { tag=p.id; info(); break; }
      }
    }
    drag=null;
  });
  on(canvas, "lostpointercapture", () => {drag=null;});
  on(canvas, "pointercancel", () => {drag=null;});
  on(window, "resize", resize);
  on(motion, "change", () => {if (motion.matches) pause();});
  on(document, "visibilitychange", () => {paint(); schedule();});
  const resizeObserver = "ResizeObserver" in window ? new ResizeObserver(resize) : null;
  resizeObserver?.observe(canvas);
  const visibilityObserver = "IntersectionObserver" in window ? new IntersectionObserver(entries => {
    visible = entries[entries.length-1].isIntersecting;
    if (visible) resize();
    schedule();
  }) : null;
  visibilityObserver?.observe(canvas);
  function destroy() {
    if (destroyed) return;
    destroyed = true;
    playing = false;
    schedule();
    lifetime.abort();
    visibilityObserver?.disconnect();
    resizeObserver?.disconnect();
    points=[];
    host.remove();
  }
  site.hidden = true;
  setDensity(requested);
  resize();
  info();
  schedule();
  return {setDensity, setFrame, play, pause, destroy, resetView:home,
          state:() => ({frame, playing, requested, density:(100+50*knot)/1000,
                        atom:tag, time_ps:data.start+frame*data.dt})};
}
