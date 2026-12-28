(() => {
  "use strict";
  const el = key => document.getElementById("tt-" + key);
  const clips = [el("lift"), el("open")];
  const playback = el("play"), seek = el("seek"), controls = el("controls");
  const jumps = [...controls.querySelectorAll("[data-event]")];
  const hz = 20, last = 163, end = last / hz;
  let runs, events, frame = -1, running = false, preview = true, failed = false;
  let tick = 0, generation = 0;

  const write = (key, value) => { el(key).textContent = value; };
  const rise = (run, n) => (run.cube[n][2] - run.cube[0][2]) * 1000;
  const position = n => 100 * n / last + "%";
  const y = (run, n) => 108 - rise(run, n) / 2;
  const signed = mm => (Math.abs(mm) < .05 ? "0.0" : (mm < 0 ? "−" : "+") + Math.abs(mm).toFixed(1));

  function valid(run, count) {
    const vector = size => p => Array.isArray(p) && p.length === size && p.every(Number.isFinite);
    return run.t.length === count && run.t.every((t, i) => Math.abs(t - i / hz) < 1e-6)
      && run.cube.length === count && run.cube.every(vector(3))
      && run.fingers.length === count && run.fingers.every(vector(2))
      && run.bilateral.length === count - 1 && run.bilateral.every(b => typeof b === "boolean")
      && run.goal.length === count - 1 && run.goal.every(a => a.length === 3 && a.every(b => typeof b === "boolean"))
      && run.active.length === count - 1 && run.active.every(n => n === .48 || n === 1);
  }

  function plot(run, side) {
    const path = run.t.slice(0, last + 1).map((_, n) =>
      (n ? "L" : "M") + (1000 * n / last).toFixed(3) + " " + y(run, n).toFixed(3)).join("");
    el("line" + side).setAttribute("d", path);
    if (!side) el("fill").setAttribute("d", path + "L1000 108H0Z");
    // Each contact flag belongs at the end of a transition. Center its cell on that sample.
    for (let i = 0; i < last; i++) {
      if (!run.bilateral[i]) continue;
      const start = i + .5;
      while (i + 1 < last && run.bilateral[i + 1]) i++;
      const band = document.createElement("i");
      band.style.left = position(start);
      band.style.width = position(Math.min(last, i + 1.5) - start);
      el("band" + side).append(band);
    }
  }

  function paint(n) {
    if (n === frame) return;
    frame = n;
    const time = runs[0].t[n].toFixed(2);
    seek.value = n;
    write("now", time);
    write("clock", time + " s");
    el("cursor").style.left = position(n);
    el("cursor").style.setProperty("--point", "calc(var(--h) * " + y(runs[0], n) / 115 + ")");
    jumps.forEach(b => b.setAttribute("aria-current", String(events[b.dataset.event] === n)));
    runs.forEach((run, j) => {
      const both = run.bilateral[n - 1];
      write("z" + j, signed(rise(run, n)) + " mm");
      write("touch" + j, !n ? "Reset" : both ? "Both pads loaded" : "No paired load");
      write("y" + j, signed((run.cube[n][1] - run.cube[0][1]) * 1000));
      write("cmd" + j, n ? Math.round(run.active[n - 1] * 100) + "%" : "—");
      write("f" + j, run.fingers[n].map(f => (1000 * f).toFixed(1)).join(" / "));
      write("pads" + j, !n ? "—" : both ? "Yes" : "No");
      for (let g = 0; g < 3; g++) write("g" + j + g, !n ? "—" : run.goal[n - 1][g] ? "Pass" : "No");
    });
    const loads = !n ? "Reset" : runs[0].bilateral[n - 1] ? "A has both contacts" : "A lacks paired contact";
    seek.setAttribute("aria-valuetext", time + " seconds. " + loads + ". Cube rise in A "
      + rise(runs[0], n).toFixed(1) + " millimetres, in B " + rise(runs[1], n).toFixed(1) + " millimetres.");
  }

  function label() {
    playback.querySelector("span").textContent = running ? "Pause" : frame === last ? "Replay" : "Play";
    playback.setAttribute("aria-label", running ? "Pause" : preview || frame === last ? "Play from start" : "Play");
    el("icon").setAttribute("d", running ? "M1 1h4v12H1zM8 1h4v12H8z" : "M1 1v12l11-6z");
  }

  function pause() {
    generation++;
    running = false;
    cancelAnimationFrame(tick);
    clips.forEach(v => v.pause());
    label();
  }

  // Seek slightly inside each encoded frame so a rounded timestamp cannot select its predecessor.
  const at = n => n === last ? end : n ? (n + .08) / hz : 0;
  function locate(n) {
    n = Math.max(0, Math.min(n, last));
    pause();
    preview = false;
    paint(n);
    if (!failed) clips.forEach(v => { v.currentTime = at(n); });
    label();
  }

  function reveal() {
    if (!runs || failed || clips.some(v => v.readyState < 2 || v.seeking)) return;
    el("cover").hidden = true;
    write("status", "");
  }

  function unavailable() {
    pause();
    failed = true;
    playback.disabled = true;
    el("cover").hidden = false;
    write("status", "The paired films could not load. Use the chart to inspect the recorded samples.");
  }

  function clock() {
    if (!running) return;
    const [a, b] = clips;
    const t = a.currentTime;
    if (a.ended || t >= end) return locate(last);
    // Both films run at native speed. Correct a stalled decoder against the transfer clock.
    if (b.currentTime > end || (!b.seeking && Math.abs(t - b.currentTime) > .035))
      b.currentTime = Math.min(t, end);
    paint(Math.floor(t * hz + 1e-5));
    tick = requestAnimationFrame(clock);
  }

  function toggle() {
    if (running) return locate(frame);
    if (failed || controls.disabled) return;
    if (preview || frame === last) locate(0);
    running = true;
    label();
    const id = ++generation;
    Promise.all(clips.map(v => v.play())).then(() => {
      if (generation === id) {
        reveal();
        clock();
      }
    }).catch(() => {
      if (generation !== id) return;
      locate(frame);
      write("status", "Playback was interrupted. Press Play to retry or use the chart.");
    });
  }

  playback.addEventListener("click", toggle);
  el("start").addEventListener("click", () => locate(0));
  jumps.forEach(b => b.addEventListener("click", () => locate(events[b.dataset.event])));
  seek.addEventListener("input", () => locate(seek.valueAsNumber));
  seek.addEventListener("pointerdown", () => { if (running) locate(frame); });
  document.addEventListener("keydown", e => {
    if (!runs || e.altKey || e.ctrlKey || e.metaKey || controls.disabled ||
        (e.target !== document.body && !el("player").contains(e.target))) return;
    if (e.code === "Space" && !e.target.closest("button")) {
      e.preventDefault();
      if (!e.repeat) toggle();
    } else if (["Home","End","ArrowRight","ArrowLeft"].includes(e.key)) {
      e.preventDefault();
      locate(e.key === "Home" ? 0 : e.key === "End" ? last : frame + (e.key === "ArrowRight" ? 1 : -1));
    }
  });
  document.addEventListener("visibilitychange", () => { if (document.hidden && running) locate(frame); });
  clips.forEach(v => {
    v.addEventListener("seeked", reveal);
    v.addEventListener("loadeddata", reveal);
    v.addEventListener("error", unavailable);
  });

  setTimeout(() => {
    if (!el("cover").hidden && !failed && !el("status").textContent)
      write("status", "Preparing the synchronized replays…");
  }, 1200);

  fetch("static/tabletop/traces.json").then(r => {
    if (!r.ok) throw Error("Trace unavailable");
    return r.json();
  }).then(({episode, control}) => {
    if (!valid(episode, 164) || !valid(control, 196)) throw Error("Invalid trace");
    const peak = episode.cube.reduce((n, p, i) => p[2] > episode.cube[n][2] ? i : n, 0);
    const pinch = episode.bilateral.indexOf(true) + 1;
    const release = episode.active.findIndex((x, i) => i > pinch && x === 1) + 1;
    if (!(0 < pinch && pinch < peak && peak < release && release < last)) throw Error("Missing event");
    runs = [episode, control];
    events = {pinch, peak, release, end: last};
    runs.forEach(plot);
    controls.hidden = false;
    controls.disabled = false;
    if (clips.some(v => v.error)) unavailable();
    locate(peak);
    preview = true;
    label();
    reveal();
  }).catch(() => {
    controls.disabled = true;
    write("status", "The synchronized data could not load. Reload the page to retry, or read the results below.");
  });
})();
