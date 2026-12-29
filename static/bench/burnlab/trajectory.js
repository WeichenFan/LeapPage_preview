// synthetic.tower.replay/1 — all positions are recorded centre-of-mass coordinates.
const T = 0, X = 1, Z = 3, TILT = 16;
const WINDOW = 500;
const NS = "http://www.w3.org/2000/svg";
let serial = 0;

function check(rows) {
  let t = -Infinity;
  for (const row of rows) {
    if (![row[T], row[X], row[Z], row[TILT]].every(Number.isFinite) ||
        row[T] < t || row[TILT] < 0 || row[TILT] > 180) {
      throw new RangeError("Expected time-ordered flight samples with x, z and tilt");
    }
    t = row[T];
  }
  return rows;
}

// A binary search preserves very short terminal intervals and distinct clocks.
function indexAt(rows, t) {
  let lo = 0, hi = rows.length;
  while (lo < hi) {
    const mid = (lo + hi) >>> 1;
    if (rows[mid][T] <= t) lo = mid + 1;
    else hi = mid;
  }
  return lo - 1;
}

function number(value, places) {
  const s = value.toFixed(places);
  return (Number(s) === 0 ? (0).toFixed(places) : s).replace("-", "−");
}

function reading(metres) {
  if (Math.abs(metres) >= 1000) return number(metres / 1000, 2) + " km";
  return number(metres, Math.abs(metres) < 10 ? 2 : 1) + " m";
}

function axis(min, max, count, fixed = false) {
  if (max === min) max = min + 1;
  const ideal = (max - min) / count;
  const base = 10 ** Math.floor(Math.log10(ideal));
  const step = base * [1, 2, 2.5, 5, 10].find(v => base * v >= ideal * (1 - 1e-9));
  // Tiny final residuals must not buy an entire negative tick interval.
  const low = Math.abs(min) < .2 * step ? min : Math.floor(min / step) * step;
  const high = fixed ? max : Math.ceil(max / step) * step;
  const digits = Math.max(0, Math.min(8, 1 - Math.floor(Math.log10(step))));
  const ticks = [];
  for (let k = Math.ceil(low / step - 1e-9); k <= Math.floor(high / step + 1e-9); k++) {
    ticks.push({value: k * step, text: number(Number((k * step).toFixed(digits)), digits)
      .replace(/(\.[0-9]*?)0+$/, "$1").replace(/\.$/, "")});
  }
  return {ticks, rel: value => (value - low) / (high - low)};
}

function bounds(runs, zoom) {
  let left = 0, right = 0, bottom = 0, top = zoom ? WINDOW : 0, count = 0;
  for (const rows of runs) for (const row of rows) {
    if (zoom && row[Z] > WINDOW) continue;
    left = Math.min(left, row[X]);
    right = Math.max(right, row[X]);
    bottom = Math.min(bottom, row[Z]);
    top = Math.max(top, row[Z]);
    count++;
  }
  if (right - left < 1) { left -= .5; right += .5; }
  if (top - bottom < 1) top = bottom + 1;
  const unit = zoom || Math.max(top - bottom, right - left) < 2000 ? 1 : 1000;
  return {left, right, bottom, top, unit, count};
}

function add(svg, tag, cls, attrs, text) {
  const child = svg.ownerDocument.createElementNS(NS, tag);
  if (cls) child.setAttribute("class", "tp-" + cls);
  for (const [key, value] of Object.entries(attrs)) child.setAttribute(key, value);
  if (text !== undefined) child.textContent = text;
  svg.append(child);
  return child;
}

function curve(rows, x, y, zoom) {
  // Segment clipping is visual only. Pins never use interpolated endpoints.
  let d = "", drawing = false;
  const xy = row => x(row[X]).toFixed(2) + " " + y(row[Z]).toFixed(2);
  for (let i = 0; i < rows.length; i++) {
    const row = rows[i];
    if (zoom && row[Z] > WINDOW) {
      if (drawing) d += "L" + xy(row);
      drawing = false;
      continue;
    }
    if (!drawing && i > 0) d += "M" + xy(rows[i - 1]);
    d += (i ? "L" : "M") + xy(row);
    drawing = true;
  }
  return d;
}

/** Mount once. Rows stay with the caller and must remain immutable during playback. */
export function mountPlot(el) {
  const doc = el.ownerDocument, view = doc.defaultView;
  let id;
  do { id = "tp-window-" + (++serial); } while (doc.getElementById(id));
  const root = doc.createElement("figure");
  root.className = "tp-flight";
  root.setAttribute("aria-label", "Flight path comparison");
  root.innerHTML = `
    <figcaption class="tp-top">
      <span class="tp-key tp-choice"><span>Selected</span><small></small></span>
      <span class="tp-key tp-base"><span>Nominal</span><small></small></span>
      <span class="tp-toggle" role="group" aria-label="Altitude range">
        <button type="button" aria-pressed="true" disabled>Full flight</button>
        <button type="button" aria-pressed="false" disabled>Final 500 m</button>
      </span>
    </figcaption>
    <div class="tp-frame">
      <div class="tp-graph">
        <span class="tp-height"></span>
        <svg class="tp-chart" role="img" focusable="false"></svg>
        <span class="tp-range"></span>
      </div>
      <div class="tp-read" role="group" aria-label="Selected flight readings">
        <svg class="tp-dial" aria-hidden="true" focusable="false" viewBox="-50 -50 100 100">
          <circle class="tp-rim" r="41"/>
          <path class="tp-upright" d="M0-46V46 M-45 0h9 M36 0h9"/>
          <path class="tp-arc"/>
          <g class="tp-body">
            <path class="tp-fin" d="M-4-17l-8-1v4l8 2 M4-17l8-1v4l-8 2 M-3 22l-2 5h10l-2-5"/>
            <path class="tp-shell" d="M-4.4-25Q0-27 4.4-25V22H-4.4Z"/>
            <path class="tp-ribs" d="M-4-20h8 M-4-11h8 M-4 11h8 M-4 18h8 M-1.5-10V10"/>
            <path class="tp-tip" d="M0-45l4 7h-8Z"/>
          </g>
        </svg>
        <span class="tp-tilt"><span>Tilt from vertical</span><b>—</b></span>
        <span class="tp-x"><span>Position x</span><b>—</b></span>
        <span class="tp-z"><span>Altitude z</span><b>—</b></span>
      </div>
    </div>
    <span class="tp-help">The axes use independent scales. Altitude is relative to the transfer plane.
      Lines join recorded samples. Each marker follows the latest sample at or before the playback time
      and stays at its labelled stop. The enlarged glyph shows tilt magnitude from vertical.</span>`;
  el.append(root);
  const find = cls => root.querySelector(".tp-" + cls);
  const svg = find("chart"), panel = find("graph");
  const keys = [find("choice"), find("base")];
  const stamps = keys.map(k => k.querySelector("small"));
  const [full, near] = root.querySelectorAll("button");
  const arm = find("body"), arc = find("arc");
  const values = ["tilt", "x", "z"].map(k => find(k).querySelector("b"));
  let runs = [[], []], seconds = null, zoom = false, closed = false;
  let marks = null, last = "", width = -1;

  function paint() {
    if (closed || !marks) return;
    const indices = runs.map(rows => indexAt(rows, seconds));
    const key = indices.join("/");
    if (key === last) return;
    last = key;
    const {x, y, selected, nominal, guide} = marks;
    const chosen = runs[0][indices[0]];
    for (const [i, rows] of runs.entries()) {
      const at = indices[i], row = rows[at], pin = i ? nominal : selected;
      const visible = row && (!zoom || row[Z] <= WINDOW);
      pin.style.display = visible ? "" : "none";
      if (!i) guide.style.display = visible ? "" : "none";
      if (!rows.length) { stamps[i].textContent = "—"; continue; }
      if (!row) { stamps[i].textContent = "Starts " + number(rows[0][T], 2) + " s"; continue; }
      const stop = at === rows.length - 1;
      const time = (stop ? "Stop " : "") + number(row[T], 2) + " s";
      stamps[i].textContent = visible ? time : (stop ? "Stop above 500 m" : "Above 500 m");
      if (visible) {
        const px = x(row[X]), py = y(row[Z]);
        pin.setAttribute("transform", `translate(${px} ${py})`);
        if (!i) guide.setAttribute("d", `M${x(0)} ${py}H${px}V${y(0)}`);
      }
    }
    arm.style.display = chosen ? "" : "none";
    if (!chosen) {
      arc.removeAttribute("d");
      values.forEach(v => { v.textContent = "—"; });
      return;
    }
    const a = chosen[TILT], theta = a * Math.PI / 180;
    arm.setAttribute("transform", `rotate(${a})`);
    arc.setAttribute("d", `M0 -41 A41 41 0 0 1 ${41 * Math.sin(theta)} ${-41 * Math.cos(theta)}`);
    values[0].textContent = number(a, a < 10 ? 2 : 1) + "°";
    values[1].textContent = reading(chosen[X]);
    values[2].textContent = reading(chosen[Z]);
  }

  function draw() {
    if (closed) return;
    width = Math.floor(panel.clientWidth);
    const w = Math.max(210, width), h = Math.max(174, Math.min(286, Math.round(w * .42)));
    svg.setAttribute("viewBox", `0 0 ${w} ${h}`);
    svg.style.height = h + "px";
    svg.replaceChildren();
    const {left, right, bottom, top, unit} = bounds(runs, zoom);
    const label = unit === 1 ? "m" : "km";
    find("height").textContent = "Height above transfer plane (" + label + ")";
    find("range").textContent = "Horizontal position x (" + label + ")";
    svg.setAttribute("aria-label", runs[0].length
      ? `Altitude against horizontal position. ${zoom ? "Final 500 metres." : "Full flight."} ${runs[1].length ? "Nominal path dashed." : ""}`
      : "Waiting for flight samples");
    const ax = axis(left / unit, right / unit, Math.max(3, Math.min(8, Math.floor(w / 72))));
    const az = axis(bottom / unit, top / unit, zoom ? 5 : Math.max(3, Math.floor(h / 42)), zoom);
    const span = a => Math.max(...a.ticks.map(tick => tick.text.length));
    const l = Math.max(31, span(az) * 7 + 11), r = w - Math.max(13, span(ax) * 3.6 + 4);
    const upper = 12, lower = h - 25;
    const x = v => l + ax.rel(v / unit) * (r - l);
    const y = v => lower - az.rel(v / unit) * (lower - upper);
    for (const tick of az.ticks) {
      const py = y(tick.value * unit);
      add(svg, "line", tick.value ? "grid" : "zero", {x1:l, x2:r, y1:py, y2:py});
      add(svg, "text", "tick", {x:l - 8, y:py + 3.8, "text-anchor":"end"}, tick.text);
    }
    for (const tick of ax.ticks) {
      const px = x(tick.value * unit);
      add(svg, "line", tick.value ? "cross" : "zero", {x1:px, x2:px, y1:upper, y2:lower});
      add(svg, "text", "tick", {x:px, y:lower + 18, "text-anchor":"middle"}, tick.text);
    }
    const clip = add(add(svg, "defs", "", {}), "clipPath", "", {id});
    add(clip, "rect", "", {x:l - 2, y:upper - .5, width:r - l + 4, height:lower - upper + 2.5});
    const lines = add(svg, "g", "", {"clip-path":`url(#${id})`});
    if (runs[0].length) add(lines, "path", "path", {d:curve(runs[0], x, y, zoom)});
    if (runs[1].length) {
      const d = curve(runs[1], x, y, zoom);
      add(lines, "path", "under", {d});
      add(lines, "path", "reference", {d});
    }
    const guide = add(svg, "path", "guide", {});
    const nominal = add(svg, "g", "nominal", {});
    add(nominal, "circle", "ring", {r:7.3});
    add(nominal, "circle", "outline", {r:7.3});
    const selected = add(svg, "g", "selected", {});
    add(selected, "circle", "dot", {r:4.6});
    marks = {x, y, guide, selected, nominal};
    last = "";
    paint();
  }

  function viewMode(nearby) {
    zoom = nearby && !near.disabled;
    full.setAttribute("aria-pressed", String(!zoom));
    near.setAttribute("aria-pressed", String(zoom));
    draw();
  }
  const whole = () => viewMode(false), approach = () => viewMode(true);
  const resize = () => { if (width !== Math.floor(panel.clientWidth)) draw(); };
  full.addEventListener("click", whole);
  near.addEventListener("click", approach);
  const observer = view.ResizeObserver ? new view.ResizeObserver(resize) : null;
  if (observer) observer.observe(panel);
  else view.addEventListener("resize", resize);
  keys[1].hidden = true;
  draw();
  return {
    setPath(samples, reference) {
      if (closed) return;
      runs = [check(samples || []), check(reference || [])];
      if (seconds === null && runs[0].length) seconds = runs[0][0][T];
      keys[1].hidden = !runs[1].length;
      full.disabled = !runs[0].length;
      near.disabled = full.disabled || !bounds(runs, true).count;
      near.title = near.disabled ? "No samples in the final 500 m" : "Zoom to 500 m above the transfer plane";
      viewMode(zoom);
    },
    seek(t) {
      if (closed) return;
      if (!Number.isFinite(t)) throw new TypeError("Expected elapsed seconds");
      seconds = t;
      paint();
    },
    destroy() {
      closed = true;
      observer?.disconnect();
      view.removeEventListener("resize", resize);
      full.removeEventListener("click", whole);
      near.removeEventListener("click", approach);
      marks = null;
      runs = [[], []];
      root.remove();
    }
  };
}
