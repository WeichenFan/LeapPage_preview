// The three immutable catalogues and each path are checked after HTTP decompression.
const files = [
  ["study.json", 292043, "8581af3e0043ab762cc83bd719dce1e915825240adb07cf015d58962f3d10950"],
  ["public.json", 63866, "9f254b20bdf1dc78e62e2f6e355f12490ec85f4eeb7ec7422def56b8fe33ffca"],
  ["replay/index.json", 60919, "a15305d1f63b85f1783fbfcbd18d0f046591a3d2524f56d3e142ab2e92f232c7"]
];
const nominal = "studio/reference";
const labels = {
  caught: "Caught", propellant_limit: "Propellant limit", attitude_screen: "Attitude check failed",
  fast_at_command_limit: "Too fast at command limit", missed_approach: "Approach check failed",
  descent_reversal: "Descent reversed", flight_timeout: "Flight timed out",
  unsupported_handoff: "Outside contact model", contact_unresolved: "Contact unresolved",
  "contact_failure/missed": "Missed the arms",
  "contact_failure/slid off": "Slid off", "contact_failure/overload": "Overload",
  "contact_failure/body hit": "Body contact",
  handoff_fuel: "handoff propellant", tilt: "tilt", angular_rate: "rotation rate",
  too_fast: "fast descent", too_slow: "slow descent", position: "position", drift: "lateral drift",
  wall: "wall clearance", clearance: "support clearance",
  angle_out_of_screen: "angle outside the clearance model", reserve: "reserve reached",
  time_limit: "time limit", reversal: "descent reversed"
};
const phases = ["Turn", "Return", "Coast", "Entry", "Braking", "Final"];
const label = key => labels[key] || key.replace("contact_domain/", "contact model limit for ").replaceAll("_", " ");
const requireData = ok => { if (!ok) throw Error("Flight archive mismatch"); };
const format = (v, digits) => Number(v.toFixed(digits)).toFixed(digits).replace("-", "−");
const $ = id => document.getElementById("bl-" + id);
const set = (id, text) => { $(id).textContent = text; };
const cache = new Map();

async function checked(file, size, hash, signal) {
  const response = await fetch(new URL(file, import.meta.url), {mode: "same-origin", signal});
  requireData(response.ok);
  const buffer = await response.arrayBuffer();
  requireData(buffer.byteLength === size);
  const digest = new Uint8Array(await crypto.subtle.digest("SHA-256", buffer));
  requireData(Array.from(digest, v => v.toString(16).padStart(2, "0")).join("") === hash);
  return buffer;
}

async function readPath(path, signal) {
  if (cache.has(path.sha256)) return cache.get(path.sha256);
  const data = new DataView(await checked("replay/" + path.file, path.bytes, path.sha256, signal));
  const rows = [];
  for (let i = 0; i < path.rows; i++) {
    const r = new Float64Array(23);
    for (let j = 0; j < 23; j++) r[j] = data.getFloat64((i * 23 + j) * 8, true);
    requireData(r.every(Number.isFinite) && (!i || rows[i - 1][0] < r[0]));
    rows.push(r);
  }
  requireData(path.first.every((v, j) => v === rows[0][j]) &&
              path.last.every((v, j) => v === rows.at(-1)[j]));
  if (!signal.aborted) {
    cache.set(path.sha256, rows);
    if (cache.size > 3) cache.delete(cache.keys().next().value);
  }
  return rows;
}

function checkIndex(study, series, index) {
  requireData(index.studySha256 === files[0][2] && index.stride === 23 && index.dtype === "<f8" &&
    index.layout === "row-major" && index.sub === 80 && series.primary === "80x2" && series.n === 32 &&
    index.fields.join(" ") === "t x y z vx vy vz qw qx qy qz fuel drive cmd engines pressure tilt rate phase gx gy mdot rcs");
  for (const scene of $("scene").options) for (const burn of $("burn").options) {
    const id = scene.value + "/" + burn.value, item = study.cases[id], c = index.cases[id];
    const p = index.paths[c.path], f = item.flight["80"], many = series.cases[id];
    requireData(item.id === id && item.outcome === item.by_resolution[series.primary] &&
      c.end === f.end && c.transfer === f.transfer && p.flightSha256 === f.flight_sha256 &&
      p.file === p.flightSha256 + ".bin" && p.bytes === p.rows * 23 * 8 &&
      p.last[0] === f.terminal.t && many.caught === many.byResolution[series.primary] &&
      Object.values(many.outcomes).reduce((a,b) => a+b, 0) === series.n);
  }
}

function tableRow(parent, values) {
  const row = parent.insertRow();
  for (const [i, value] of values.entries()) {
    const cell = document.createElement(i ? "td" : "th");
    if (!i) cell.scope = "row";
    cell.textContent = value;
    row.append(cell);
  }
}

function describe(item, series) {
  const f = item.flight["80"], c = item.contact[series.primary], many = series.cases[item.id];
  const why = f.failed_checks.map(label).join(", ");
  const end = format(f.terminal.t, 2) + " s";
  let reason;
  if (f.end !== "plane") {
    reason = "Flight stopped at " + end + " (" + why + "). No contact test ran.";
  } else if (!f.transfer) {
    reason = "The booster crossed the plane at " + end + ". Failed checks included " + why + ". No contact test ran.";
  } else {
    reason = "Flight passed the checks at " + end + ". " +
      (c.verdict === "caught" ? "Both pins settled." :
       c.verdict === "missed" ? "The pins missed the moving supports." :
       c.verdict === "undecided" ? "The contact test ended without a verdict." :
       "The contact test ended with " + c.verdict + ".") +
      " Contact ran for " + format(c.duration_s, 2) + " s.";
  }
  const scene = item.scene;
  const centre = key => series.inputs[key].sceneCenters[scene] ?? series.inputs[key].center;
  set("setting", "Starting propellant " + centre("load") / 1000 + " t · Arm delay " +
    format(item.delay_s, 2) + " s · Wind coefficient " + centre("crosswind") + " m/s");
  set("verdict", label(item.outcome));
  set("reason", reason + (item.refinement.same_outcome ? "" : " The label changed at finer time steps."));
  set("score", many.caught);
  set("change", many.disagreed
    ? "The four resolutions disagreed on " + many.disagreed + " of 32 labels. Catch status changed in " +
      many.catchDisagreed + " of 32."
    : "All four resolutions agreed on the outcome labels for these 32 settings.");
  $("counts").replaceChildren();
  for (const [key, count] of Object.entries(many.outcomes).sort((a,b) => b[1] - a[1])) {
    const li = document.createElement("li"), name = document.createElement("span");
    const n = document.createElement("b");
    name.textContent = label(key);
    n.textContent = count;
    li.style.setProperty("--bl-share", count * 100 / series.n + "%");
    li.classList.toggle("bl-caught", key === "caught");
    li.append(name, n);
    $("counts").append(li);
  }
  $("resolutions").replaceChildren();
  for (const key of series.resolutions) {
    const [a,b] = key.split("x");
    tableRow($("resolutions"), [series.clock.flight_dt_s[a] * 1000,
      series.clock.contact_dt_s[b] * 1000, label(item.by_resolution[key]), many.byResolution[key]]);
  }
  set("precision", (item.refinement.same_outcome
    ? "The selected case kept the same outcome at all four resolutions."
    : "The selected case changed outcome across resolutions.") +
    (item.refinement.story_tolerance ? " It passed the flight check." : " It fell outside the flight check tolerance."));
  set("agreement", "All four resolutions counted a catch in " + many.unanimousCaught + " of the 32 variations. " +
    many.refinement.outsideTolerance + " of 32 fell outside the flight check tolerance.");
  const pair = item.burn === "reference" ? many.vsScene : many.vsBurn;
  const other = item.burn === "reference" ? "the studio scene with the same burn" : "the reference burn in this scene";
  set("pair", item.id === nominal ? "Change a scene or burn profile to compare matched settings." :
    "Compared with " + other + ", both cases caught in " + pair.both + " settings. Only the selected case caught in " +
    pair.won + ", only the comparison in " + pair.lost + " and neither in " + pair.neither + ".");
  const failures = Object.entries(many.checks).map(([k,n]) => label(k) + " (" + n + ")");
  set("flags", failures.length ? "Recorded flight stops and failed checks include " + failures.join(", ") +
    "." : "All 32 variations passed the flight checks at the primary resolution.");
  $("inputs").replaceChildren();
  const number = new Intl.NumberFormat("en", {maximumSignificantDigits: 5});
  for (const [key, input] of Object.entries(series.inputs)) {
    const unit = input.unit === "1" ? "" : " (" + input.unit + ")";
    tableRow($("inputs"), [input.definition + unit, ...input.offsetRange.map(v => number.format(centre(key) + v))]);
  }
}

function mount(study, series, index, mountPlot) {
  const scene = $("scene"), burn = $("burn"), time = $("time"), play = $("play");
  const reference = index.cases[nominal].path;
  let path, observer, pending, plot, raf = 0, cursor = 0, previous = -1, start;

  function pause() {
    cancelAnimationFrame(raf);
    raf = 0;
    play.textContent = "Play";
  }
  function seek(t) {
    cursor = Math.max(0, Math.min(t, path.at(-1)[0]));
    let lo = 0, hi = path.length;
    while (lo + 1 < hi) {
      const mid = (lo + hi) >>> 1;
      if (path[mid][0] > cursor) hi = mid;
      else lo = mid;
    }
    plot.seek(cursor);
    time.value = cursor;
    if (lo === previous) return;
    previous = lo;
    const row = path[lo], stop = lo === path.length - 1;
    const stage = stop ? "Stop" : phases[row[18]];
    const stamp = format(row[0], 2) + " s";
    set("clock", stamp);
    time.setAttribute("aria-valuetext", stage + ", " + stamp + ", " +
      format(row[3], 1) + " m above plane, " + format(row[16], 2) + " degrees tilt");
    for (const b of $("jumps").children) {
      if (b.textContent === stage) b.setAttribute("aria-current", "step");
      else b.removeAttribute("aria-current");
    }
    set("fuel", format(row[11] / 1000, 2) + " t");
    set("vertical", format(row[6], 2) + " m/s");
    set("rate", format(row[17], 2) + "°/s");
    set("pressure", format(row[15] / 1000, 2) + " kPa");
  }
  function advance(now) {
    const dt = Math.max(0, now - start) * Number($("speed").value) / 1000;
    start = now;
    seek(cursor + dt);
    if (previous === path.length - 1) pause();
    else raf = requestAnimationFrame(advance);
  }
  play.onclick = () => {
    if (raf) return pause();
    if (previous === path.length - 1) seek(0);
    play.textContent = "Pause";
    start = performance.now();
    raf = requestAnimationFrame(advance);
  };
  document.addEventListener("visibilitychange", () => { if (document.hidden) pause(); });
  time.oninput = () => { pause(); seek(time.valueAsNumber); };
  time.onkeydown = event => {
    const delta = {ArrowLeft:-1, ArrowDown:-1, ArrowRight:1, ArrowUp:1}[event.key];
    if (!delta) return;
    event.preventDefault();
    pause();
    seek(path[Math.min(path.length - 1, Math.max(0, previous + delta))][0]);
  };

  async function choose() {
    observer?.disconnect();
    pause();
    pending?.abort();
    const task = pending = new AbortController();
    const id = scene.value + "/" + burn.value, c = index.cases[id];
    const pair = c.path !== reference;
    const focusRetry = document.activeElement === $("retry");
    $("record").hidden = $("retry").hidden = true;
    set("load", "Loading the recorded flight…");
    path = null;
    const timer = setTimeout(() => task.abort(), 30000);
    try {
      describe(study.cases[id], series);
      const curves = await Promise.all((pair ? [c.path, reference] : [c.path])
        .map(i => readPath(index.paths[i], task.signal)));
      if (task !== pending || id !== scene.value + "/" + burn.value) return;
      requireData(!task.signal.aborted);
      path = curves[0];
      time.max = path.at(-1)[0];
      $("jumps").replaceChildren();
      const cues = [...index.phases.map((p,i) => [phases[i], c.phaseStart[p]]), ["Stop", Number(time.max)]];
      for (const [name, t] of cues) {
        if (!Number.isFinite(t)) continue;
        const b = document.createElement("button");
        b.type = "button";
        b.textContent = name;
        b.onclick = () => { pause(); seek(t); };
        $("jumps").append(b);
      }
      set("compare", pair
        ? "The dashed line shows the studio scene with the reference burn. Markers follow each flight’s latest sample and stay at its stop."
        : id === nominal ? "This is the nominal flight. Change a setting to compare paths."
        : "The free flight matches the nominal path exactly. Arm timing changes only the contact calculation.");
      $("record").hidden = false;
      if (!plot) plot = mountPlot($("plot"));
      plot.setPath(...curves);
      previous = -1;
      seek(0);
      set("load", "");
      if (focusRetry) play.focus({preventScroll:true});
    } catch {
      if (task !== pending) return;
      task.abort();
      $("record").hidden = true;
      set("load", "The recorded path could not be loaded or verified. The outcome counts are still available.");
      $("retry").hidden = false;
      if (focusRetry) $("retry").focus({preventScroll:true});
    } finally {
      clearTimeout(timer);
    }
  }

  scene.onchange = burn.onchange = $("retry").onclick = choose;
  $("reset").onclick = () => { scene.selectedIndex = burn.selectedIndex = 0; choose(); };
  $("body").hidden = false;
  describe(study.cases[scene.value + "/" + burn.value], series);
  // Defer the first binary until the reader approaches the section.
  if ("IntersectionObserver" in window) {
    observer = new IntersectionObserver(items => {
      if (!pending && items.some(i => i.isIntersecting)) choose();
    }, {rootMargin:"300px"});
    observer.observe($("body"));
  } else choose();
}

async function load() {
  const retry = $("reload"), refocus = document.activeElement === retry;
  retry.hidden = true;
  set("status", "Loading 56 recorded cases…");
  const task = new AbortController();
  const timer = setTimeout(() => task.abort(), 30000);
  try {
    requireData(window.crypto?.subtle);
    const [study, series, index, module] = await Promise.all([
      ...files.map(async spec => JSON.parse(new TextDecoder().decode(await checked(...spec, task.signal)))),
      import("./trajectory.js")
    ]);
    requireData(!task.signal.aborted);
    checkIndex(study, series, index);
    mount(study, series, index, module.mountPlot);
    set("status", "");
    if (refocus) $("scene").focus({preventScroll:true});
  } catch {
    task.abort();
    $("body").hidden = true;
    set("status", window.crypto?.subtle
      ? "The study files could not be loaded or verified. You can still use the film above."
      : "This replay needs a secure HTTPS connection and a browser with Web Crypto support.");
    retry.hidden = false;
    if (refocus) retry.focus({preventScroll:true});
  } finally {
    clearTimeout(timer);
  }
}

if (document.getElementById("return-lab")) {
  $("reload").onclick = load;
  load();
}
