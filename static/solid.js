(() => {
  "use strict";
  const root = document.getElementById("crystal");
  if (!root) return;
  const pick = name => root.querySelector(".sd-" + name);
  const file = root.querySelector("a[download]").href;
  const status = pick("status");

  async function load() {
    try {
      const response = await fetch(file, {credentials: "omit"});
      if (!response.ok) throw new Error("Missing trajectory");
      const data = await response.json();
      const series = (a, n) => Array.isArray(a) && a.length === n && a.every(Number.isFinite);
      if (data.n !== 32 || data.frames !== 513 || data.dt_ps !== .002 || data.spacing_A !== 3 ||
          ![3, 7].every((m, i) => {
            const row = data.modes[i];
            return row.m === m && series(row.measured_A, 513) && series(row.exact_A, 513) &&
              series([row.frequency_THz, row.fit_THz, row.verlet_frequency_THz], 3) &&
              row.sites_uA.length === 513 && row.sites_uA.every(frame => series(frame, 9));
          })) throw new Error("Incomplete trajectory");
      start(data);
    } catch {
      pick("work").hidden = pick("modes").hidden = true;
      const retry = document.createElement("button");
      retry.type = "button";
      retry.textContent = "Reload frames";
      retry.addEventListener("click", () => {
        status.textContent = "Loading the recorded motion…";
        load();
      }, {once:true});
      status.hidden = false;
      status.replaceChildren("The motion data could not be loaded. ", retry);
    }
  }

  function start(data) {
    const svg = (tag, attrs, parent) => {
      const el = document.createElementNS("http://www.w3.org/2000/svg", tag);
      Object.entries(attrs).forEach(([name, value]) => el.setAttribute(name, value));
      parent.appendChild(el);
      return el;
    };
    const polar = (site, r) => {
      const a = site * Math.PI / 16;
      return [232 + r * Math.sin(a), 232 - r * Math.cos(a)];
    };
    const locate = (dot, [x, y]) => {
      dot.setAttribute("cx", x);
      dot.setAttribute("cy", y);
    };
    const beads = [], points = [];
    for (let site = 0; site < 32; site++) {
      const [x1,y1] = polar(site,216);
      const [x2,y2] = polar(site,site % 8 === 0 ? 227 : 221);
      svg("line",{x1,y1,x2,y2},pick("dashes"));
      beads.push(svg("circle",{r:10.65},pick("atoms")));
      points.push(svg("circle",{r:2.2},pick("points")));
    }
    const reduced = matchMedia("(prefers-reduced-motion: reduce)");
    const plot = pick("plot"), seek = pick("seek"), play = pick("play");
    const modeButtons = [...root.querySelectorAll("[data-mode]")];
    const views = [...root.querySelectorAll("[data-view]")];
    const end = data.frames - 1;
    let mode = data.modes[0], frame = 0, difference = false;
    let signal, X, Y, request = 0, drag = null;
    const signed = (value, digits) => {
      const n = Number(value.toFixed(digits));
      return (n < 0 ? "−" : n > 0 ? "+" : "") + Math.abs(n).toFixed(digits);
    };
    status.hidden = true;
    pick("work").hidden = pick("modes").hidden = false;

    function drawSites() {
      // In both recorded odd cosine modes the other sites repeat by reflection and sign.
      const row = mode.sites_uA[frame];
      const profile = beads.map((bead, j) => {
        const k = Math.min(j, 32 - j);
        const dx = (k > 8 ? -row[16-k] : row[k]) * 1e-6;
        locate(bead, polar(j + 12 * dx / data.spacing_A, 201));
        const xy = polar(j, 145 + 33 * dx / data.amplitude_A);
        locate(points[j],xy);
        return xy.map(n => n.toFixed(2)).join(",");
      });
      const curve = "M" + profile.join("L") + "Z";
      pick("wave").setAttribute("d",curve);
      pick("area").setAttribute("d",curve + "M232 87a145 145 0 1 0 0 290a145 145 0 1 0 0 -290Z");
    }

    function show(index) {
      frame = Math.min(end,Math.max(0,Math.round(index)));
      const time = (frame*data.dt_ps).toFixed(3) + " ps";
      const value = signed(signal[frame],difference ? 1 : 5) + (difference ? " µÅ" : " Å");
      pick("value").textContent = value;
      pick("clock").textContent = time;
      seek.value = frame;
      seek.style.setProperty("--pct",100*frame/end + "%");
      seek.setAttribute("aria-valuetext",time + ", frame " + (frame+1) + " of 513, " + (difference ? "difference " : "amplitude ") + value);
      const marker = pick("marker");
      marker.setAttribute("transform","translate(" + X(frame) + " 0)");
      marker.querySelector("circle").setAttribute("cy",Y(signal[frame]));
      if (!request) play.textContent = frame === end ? "Replay" : "Play";
      drawSites();
    }

    function chart() {
      const width = Math.max(200,plot.clientWidth), h = plot.clientHeight;
      const left = 48, right = width - 9;
      const limit = difference ? (mode.m === 3 ? 40 : 400) : .08;
      X = i => left + (right-left)*i/end;
      Y = y => 13 + (h-45)*(1-y/limit)/2;
      signal = difference ? mode.measured_A.map((q,i) => (q - mode.exact_A[i])*1e6) : mode.measured_A;
      plot.setAttribute("viewBox","0 0 "+width+" "+h);
      plot.setAttribute("aria-label",difference ? "Readback minus the continuous solution in millionths of an angstrom, over 1.024 picoseconds" : "Signed mode amplitude in angstroms over 1.024 picoseconds");
      const grid = pick("grid");
      grid.replaceChildren();
      for (const y of [limit,0,-limit]) {
        svg("line",{x1:left,x2:right,y1:Y(y),y2:Y(y),stroke:y ? "#383e40" : "#666b6b"},grid);
        svg("text",{x:left-9,y:Y(y)+4,"text-anchor":"end"},grid).textContent = y ? signed(y,difference ? 0 : 2) : "0";
      }
      const count = width < 435 ? 2 : 4;
      for (let i=0;i<=count;i++) {
        const x = X(end*i/count);
        svg("line",{x1:x,x2:x,y1:Y(limit),y2:Y(-limit),stroke:"#383e40","stroke-dasharray":"2 5"},grid);
        const align = i === count ? "end" : i === 0 ? "start" : "middle";
        svg("text",{x,y:h-7,"text-anchor":align},grid).textContent = i ? (data.dt_ps*end*i/count).toFixed(3) + (i===count?" ps":"") : "0";
      }
      pick("trace").setAttribute("d","M" + signal.map((q,i)=>X(i).toFixed(2)+","+Y(q).toFixed(2)).join("L"));
      const cursor = pick("marker").querySelector("line");
      cursor.setAttribute("y1",Y(limit)-5);
      cursor.setAttribute("y2",Y(-limit)+5);
      show(frame);
    }

    function choose() {
      modeButtons.forEach(button => button.setAttribute("aria-pressed", Number(button.dataset.mode) === mode.m));
      views.forEach(btn => btn.setAttribute("aria-pressed",btn.dataset.view === (difference ? "error" : "signal")));
      pick("rate").textContent = mode.fit_THz.toFixed(3);
      pick("wave-count").textContent = mode.m + " waves";
      pick("chart-note").textContent = difference
        ? "Readback minus the exact amplitude. One µÅ is a millionth of an angstrom."
        : "Signed amplitude of the selected wave, in angstroms. Drag the graph to scrub.";
      const shift = (1e6*(mode.verlet_frequency_THz/mode.frequency_THz-1)).toFixed(0);
      pick("insight").textContent = "At a 2 fs step, mode " + mode.m + " runs " + shift +
        " parts per million faster than the exact solution. The fitted frequency is " +
        mode.fit_THz.toFixed(6) + " THz, compared with " + mode.frequency_THz.toFixed(6) + " THz.";
      chart();
    }

    function pause() {
      cancelAnimationFrame(request);
      request = 0;
      play.removeAttribute("data-running");
      play.textContent = frame === end ? "Replay" : "Play";
    }

    play.addEventListener("click", () => {
      if (request) return pause();
      if (frame === end) show(0);
      const initial = frame, start = performance.now();
      const stride = reduced.matches ? 8 : 1;
      play.setAttribute("data-running","");
      play.textContent = "Pause";
      const advance = now => {
        const next = initial + stride * Math.floor(Math.max(0,now-start)*.032/stride);
        if (next !== frame) show(next);
        if (frame === end) pause();
        else request = requestAnimationFrame(advance);
      };
      request = requestAnimationFrame(advance);
    });
    modeButtons.forEach((button,i)=>button.addEventListener("click",()=>{pause();mode=data.modes[i];choose();}));
    views.forEach(button=>button.addEventListener("click",()=>{difference=button.dataset.view==="error";choose();}));
    seek.addEventListener("input",()=>{pause();show(+seek.value);});
    seek.addEventListener("pointerdown",pause);
    const scrub = e => {
      if (drag !== e.pointerId) return;
      const x = e.clientX-plot.getBoundingClientRect().left;
      show((x-X(0))*end/(X(end)-X(0)));
    };
    plot.addEventListener("pointerdown",e=>{
      if (e.button !== 0 || drag !== null) return;
      pause();drag=e.pointerId;plot.setPointerCapture(drag);scrub(e);
    });
    plot.addEventListener("pointermove",scrub);
    plot.addEventListener("lostpointercapture",()=>{drag=null;});
    document.addEventListener("visibilitychange",()=>{if(document.hidden)pause();});
    window.addEventListener("pagehide",pause);
    reduced.addEventListener("change",pause);
    choose();
    if ("ResizeObserver" in window) new ResizeObserver(chart).observe(plot);
    else window.addEventListener("resize",chart);
    if ("IntersectionObserver" in window) {
      new IntersectionObserver(entries => {if (!entries[0].isIntersecting) pause();}).observe(root);
    }
  }
  load();
})();
