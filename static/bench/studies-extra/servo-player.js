(() => {
  "use strict";
  const section = document.getElementById("servo");
  if (!section) return;
  const elem = id => section.querySelector("#lp-" + id);
  const all = attribute => [...section.querySelectorAll("[data-lp-" + attribute + "]")];
  const work = section.querySelector(".lp-work");
  const status = section.querySelector(".lp-status");
  const select = elem("load"), slider = elem("seek"), play = elem("play");
  const chart = elem("chart"), marker = elem("cursor"), car = elem("carriage");
  const frameCount = 64, rate = 12;
  const svg = (parent, tag, attrs, text) => {
    const node = document.createElementNS("http://www.w3.org/2000/svg", tag);
    for (const [key, value] of Object.entries(attrs)) node.setAttribute(key, value);
    if (text != null) node.textContent = text;
    parent.append(node);
    return node;
  };
  const decimal = (x, digits = 3) => {
    const v = x.toFixed(digits);
    return (+v === 0 ? Math.abs(x).toFixed(digits) : v).replace("-", "−");
  };
  const signed = x => (x > .0005 ? "+" : "") + decimal(x);
  const params = {
    q: {title:"Position", min:-1.1, max:1.72, levels:[-1,0,1], center:1, band:.035},
    v: {title:"Velocity", min:-1.36, max:2.54, levels:[-1,0,1,2], center:0, band:.125},
    u: {title:"Drive", min:-4.6, max:4.6, levels:[-4,0,4], center:0, band:0}
  };
  let data, selection = 0, stage = "after", sample, metric = "q", tick = frameCount;
  let trace, drive, x, y, coordinates, running = false, raf = 0, start, startTick;
  const worldToRail = q => 383 + 320 * q;
  const value = i => metric === "u" ? drive[Math.min(15, Math.floor(i/4))] : trace[metric][i];
  const points = i => {
    const end = x(i).toFixed(2), current = y(value(i)).toFixed(2);
    return (metric === "u" && i > 0 && i % 4 === 0 ? "H" + end + "V" : "L" + end + " ") + current;
  };
  function drawRuler() {
    const ruler = elem("ruler");
    const size = Math.min(41, Math.max(16, 12600 / Math.max(1, elem("machine").clientWidth)));
    elem("target").setAttribute("font-size", size * 1.03);
    elem("push").setAttribute("font-size", size * 1.03);
    ruler.setAttribute("font-size", size);
    ruler.replaceChildren();
    for (let step = -22; step <= 37; step++) {
      const q = step / 20, px = worldToRail(q), major = step % 10 === 0;
      const ink = step === 20 ? "#f4d5a5" : "#c3c3b8";
      svg(ruler, "path", {d:"M" + px + " 269v" + (major ? 21 : step % 2 ? 7 : 12),
        stroke:ink, opacity:major ? .85 : .52, "stroke-width":major ? 1.8 : 1.25});
      if (major) svg(ruler, "text", {x:px, y:297+size, fill:ink}, String(q).replace("-", "−"));
    }
  }
  function axes() {
    const {min, max, levels, center, band, title} = params[metric];
    const width = Math.max(chart.clientWidth, 200), height = chart.clientHeight;
    const grid = elem("grid"), left = 25, right = width-8, base = height-28, top = 8;
    x = k => left+(right-left)*k/frameCount;
    y = v => top+(max-v)/(max-min)*(base-top);
    chart.setAttribute("viewBox", "0 0 " + width + " " + height);
    grid.replaceChildren();
    if (band) svg(grid, "rect", {x:left, y:y(center+band), width:right-left,
      height:y(center-band)-y(center+band), fill:"#e7d2ad", opacity:.1});
    for (const v of levels) {
      const highlight = v === center && band;
      svg(grid, "line", {x1:left, x2:right, y1:y(v), y2:y(v),
        stroke:highlight ? "#b79d76" : "#393f40", "stroke-width":1,
        "stroke-dasharray":highlight ? "4 4" : "none"});
      svg(grid, "text", {x:left-8, y:y(v)+4, "text-anchor":"end"}, String(v).replace("-", "−"));
    }
    for (const k of [0,16,32,48,64]) {
      svg(grid, "text", {x:x(k), y:height-5, "text-anchor":k===64?"end":k===0?"start":"middle"},
        k === 64 ? "64 ticks" : k);
    }
    coordinates = ["M" + x(0) + " " + y(value(0))];
    for (let i = 1; i <= frameCount; i++) coordinates.push(points(i));
    elem("full").setAttribute("d", coordinates.join(""));
    marker.querySelector("line").setAttribute("y1", top);
    marker.querySelector("line").setAttribute("y2", base);
    const series = Array.from({length:65}, (_, i) => value(i));
    chart.setAttribute("aria-label", title + " over 64 ticks. Range " + decimal(Math.min(...series))
      + " to " + decimal(Math.max(...series)) + ". Final " + decimal(value(64)) + ".");
  }
  function render(k) {
    tick = k;
    const q = trace.q[k], v = trace.v[k];
    car.setAttribute("transform","translate(" + worldToRail(q).toFixed(4) + " 0)");
    elem("trace").setAttribute("d", coordinates.slice(0,k+1).join(""));
    marker.setAttribute("transform","translate(" + x(k) + " 0)");
    marker.querySelector("circle").setAttribute("cy", y(value(k)));
    elem("value").textContent = metric === "q" ? decimal(q,4) : signed(value(k));
    elem("count").textContent = k + " / 64";
    const message = "Tick " + k + " of 64. Load " + signed(data.samples[sample].load) + ". Position " + decimal(q,4) + ", velocity " + decimal(v,4)
      + ", " + (k===64?"last ":"") + "drive " + signed(drive[Math.min(15, k >> 2)]) + ".";
    slider.value = k;
    slider.style.setProperty("--lp-pct", k/64*100 + "%");
    slider.setAttribute("aria-valuetext", message);
    elem("art-desc").textContent = message + " The gold strip marks the stopping region around position 1.";
    play.textContent = running ? "Pause" : tick===64 ? "Replay" : "Play";
  }
  function summarize() {
    const s = data.samples[sample], q = trace.q[64], speed = Math.abs(trace.v[64]);
    const inPosition = Math.abs(q - 1) <= .035, slow = speed <= .125;
    const title = inPosition ? (slow ? "Within both limits" : "Still moving too fast") :
      (slow ? "Outside the mark" : "Off target and too fast");
    const peak = Math.max(...trace.q);
    const end = 314 + 161 * s.load;
    elem("vector").setAttribute("d","M314 68H" + end.toFixed(3));
    elem("tip").setAttribute("transform","translate(" + end.toFixed(3) + " 68) scale(" + Math.sign(s.load) + " 1)");
    elem("outcome").textContent = title + " at tick 64";
    const lead = peak>1.035 && peak>q+.005 ? "The carriage overshoots to " + decimal(peak) + ". It finishes"
      : "The carriage finishes";
    elem("insight").textContent = lead + " at " + decimal(q,4) + " with a speed of " + decimal(speed,4) + ".";
    const brake = drive.findIndex((u,j) => u < 0 && trace.v[j*4] > 0);
    if (metric === "u" && brake >= 0) {
      elem("insight").textContent = "Command " + (brake+1)
        + " pushes left while the carriage travels right. Final speed " + decimal(speed,4) + ".";
    }
    elem("case").textContent = "Case " + s.case.toLocaleString("en") + " · load rank "
      + s.rank.toLocaleString("en") + " of 8,192. It starts at " + decimal(trace.q[0],4)
      + " with velocity " + decimal(trace.v[0],4) + ".";
    elem("case").hidden = false;
  }
  function speak() {
    elem("live").textContent = "Policy " + (selection+1) + (stage==="before"?", before training":", trained")
      + ", load " + signed(data.samples[sample].load) + ". " + elem("outcome").textContent + ". "
      + elem("insight").textContent;
  }
  function stop() {
    running = false;
    cancelAnimationFrame(raf);
    play.removeAttribute("data-lp-running");
    play.textContent = tick===64 ? "Replay" : "Play";
  }
  function refresh() {
    stop();
    trace = data.policies[selection][stage].traces[sample];
    drive = trace.a.map(a => 4 * Math.tanh(a));
    for (const b of all("policy")) b.setAttribute("aria-pressed", +b.dataset.lpPolicy === selection);
    for (const b of all("stage")) b.setAttribute("aria-pressed", b.dataset.lpStage === stage);
    for (const b of all("plot")) b.setAttribute("aria-pressed", b.dataset.lpPlot === metric);
    axes();
    render(tick);
    summarize();
  }
  function advance(now) {
    if (!running) return;
    const next = Math.min(frameCount, startTick + Math.floor(Math.max(0,now-start)*rate/1000));
    if (next !== tick) render(next);
    if (tick===frameCount) {stop(); speak(); return;}
    raf = requestAnimationFrame(advance);
  }
  function attach() {
    for (const button of all("policy")) {
      button.disabled = false;
      button.addEventListener("click", () => {selection = +button.dataset.lpPolicy; refresh(); speak();});
    }
    for (const button of all("stage")) button.addEventListener("click", () => {
      stage = button.dataset.lpStage;
      refresh(); speak();
    });
    for (const button of all("plot")) button.addEventListener("click", () => {
      metric = button.dataset.lpPlot;
      refresh();
      elem("live").textContent = chart.getAttribute("aria-label");
    });
    select.addEventListener("change", () => {sample = +select.value; refresh(); speak();});
    slider.addEventListener("input", () => {stop(); render(+slider.value);});
    chart.addEventListener("click", e => {
      stop();
      const u = (e.clientX-chart.getBoundingClientRect().left-x(0))/(x(64)-x(0));
      render(Math.max(0, Math.min(64, Math.round(64*u))));
      elem("live").textContent = slider.getAttribute("aria-valuetext");
    });
    play.addEventListener("click", () => {
      if (running) {stop(); return;}
      running = true;
      play.setAttribute("data-lp-running","");
      startTick = tick===64 ? 0 : tick;
      start = performance.now();
      render(startTick);
      raf = requestAnimationFrame(advance);
    });
    document.addEventListener("visibilitychange", () => {if (document.hidden) stop();});
    window.addEventListener("pagehide", stop);
    new IntersectionObserver(entries => {
      if (!entries[entries.length-1].isIntersecting) stop();
    }).observe(work);
    const fit = new ResizeObserver(() => {drawRuler(); axes(); render(tick);});
    fit.observe(chart);
    fit.observe(elem("machine"));
  }
  function valid(d) {
    const sized = (a,n) => Array.isArray(a) && a.length===n;
    const series = (a,n) => sized(a,n) && a.every(Number.isFinite);
    return d && d.version===1 && d.n===8192 && sized(d.samples,13) && sized(d.policies,3)
      && d.samples.some(s => s.p===90)
      && d.samples.every(s => [s.p,s.rank,s.case,s.load].every(Number.isFinite))
      && d.policies.every((p,i) => p.before?.passed===0 && p.after?.passed===[6249,8192,8192][i]
        && [p.before,p.after].every(t => sized(t.traces,13) && t.traces.every(
          r => series(r.q,65) && series(r.v,65) && series(r.a,16))));
  }
  async function load() {
    status.textContent = "Loading the servo replays…";
    try {
      const response = await fetch(document.documentElement.dataset.site+"static/data/learn.json?v=1227n");
      if (!response.ok) throw Error("Replay unavailable");
      const result = await response.json();
      if (!valid(result)) throw Error("Incomplete replay");
      data = result;
      sample = data.samples.findIndex(s => s.p===90);
      select.replaceChildren();
      for (const [i,s] of data.samples.entries()) select.add(new Option(signed(s.load), String(i)));
      select.value = String(sample);
      status.hidden = true;
      work.hidden = false;
      drawRuler();
      refresh();
      attach();
    } catch {
      work.hidden = true;
      status.hidden = false;
      status.textContent = "The replay is unavailable. ";
      const retry = document.createElement("button");
      retry.type = "button";
      retry.textContent = "Try again";
      retry.addEventListener("click", load, {once:true});
      status.append(retry);
    }
  }
  load();
})();
