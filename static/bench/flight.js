// Both clocks are physical. The film's retiming never enters these calculations.
const NS = "http://www.w3.org/2000/svg";
const TAU = Math.PI * 2;
const sigmas = [2.50, 1.35];
const T = .080, peak = 45000, M = 1500, m = 300, V = 19.2, W = 22.8;

function radii(p, h) {
  return sigmas.map(s => s * h * Math.sqrt(-2 * Math.log1p(-p)));
}

function pulse(t) {
  const omega = TAU / T, b = omega * t;
  const f = t <= 0 || t >= T ? 0 : peak * Math.sin(b / 2) ** 2;
  const J = peak / 2 * (t - Math.sin(b) / omega);
  const area = peak / 2 * (t * t / 2 + (Math.cos(b) - 1) / omega ** 2);
  const stroke = t <= 0 || t >= T ? 0 : (W - V) * t - (1 / M + 1 / m) * area;
  return { f, J, stroke, car: V + J / M, cart: W - J / m };
}

function element(parent, tag, cls, attrs, text) {
  const node = document.createElementNS(NS, tag);
  if (cls) node.setAttribute("class", cls);
  for (const [key, val] of Object.entries(attrs)) node.setAttribute(key, val);
  if (text != null) node.textContent = text;
  parent.append(node);
  return node;
}

function plot(svg) {
  const w = svg.clientWidth, h = svg.clientHeight;
  const g = document.createDocumentFragment();
  const line = (cls, x1, y1, x2, y2) => element(g, "line", cls, { x1,y1,x2,y2 });
  const label = (x, y, text, at = "middle") =>
    element(g, "text", "", { x,y,"text-anchor":at },text);
  const dot = (cls, cx, cy, r) => element(g, "circle", cls, { cx,cy,r });
  const complete = () => {
    svg.setAttribute("viewBox", `0 0 ${w} ${h}`);
    svg.replaceChildren(g);
  };
  return { w,h,g,line,label,dot,complete };
}

function wind(svg, horizon, display) {
  const [a,b] = radii(.9,horizon), [u,v] = radii(.5,horizon);
  const fx = a.toFixed(2), fz = b.toFixed(2);
  display({ x:fx, z:fz, half:`${u.toFixed(2)} m, ${v.toFixed(2)} m` },
          horizon.toFixed(3)+" s",
          `At ${horizon.toFixed(3)} seconds the 90 percent ellipse extends ${fx} metres to either side and ${fz} metres up and down. The 50 percent radii are ${u.toFixed(2)} and ${v.toFixed(2)} metres.`);
  const { w,h,g,line,label,dot,complete } = plot(svg);
  if (!w || !h) return;
  // A metre is the same length in both directions at all window widths.
  const scale = Math.min((w-42)/36, (h-58)/20);
  if (scale <= 0) return;
  const x = q => w/2 + 10 + q*scale;
  const y = q => h/2 - 9 - q*scale;
  const left = x(-18), right = x(18), top = y(10), bottom = y(-10);
  label(left-22, top-10, "ΔZ (m)", "start");
  for (let i=-10; i<=10; i+=5) {
    line(i ? "f-grid" : "f-axis",left,y(i),right,y(i));
    label(left-6,y(i)+4,String(i).replace("-","−"),"end");
  }
  for (let i=-15; i<=15; i+=5) {
    line(i ? "f-grid" : "f-axis",x(i),top,x(i),bottom);
    if (scale >= 6 || Math.abs(i)%15 === 0)
      label(x(i),bottom+16,String(i).replace("-","−"));
  }
  label(x(0),bottom+33,"ΔX (m)");
  for (const [rx,ry,classes] of [[a,b,"f-wash f-stroke"],[u,v,"f-deep f-stroke f-dashed"]]) {
    element(g,"ellipse",classes,{cx:x(0),cy:y(0),rx:rx*scale,ry:ry*scale});
  }
  line("f-hair",x(0),y(0),x(a),y(0));
  if (a*scale > 6) dot("f-point",x(a),y(0),3.6);
  dot("f-dot",x(0),y(0),Math.min(3.1,scale*b*.55));
  complete();
  return px => Math.abs(px-x(0)) / (scale*radii(.9,1)[0]);
}

function impact(svg, ms, display) {
  const { f,J,stroke,car,cart } = pulse(ms/1000);
  const paired = (value,n) => (value === 0 ? "" : "±") + value.toFixed(n);
  // Extra precision near the endpoints keeps a small impulse from reading as zero.
  const digits = J < 10 ? 3 : 1;
  const force = paired(f/1000, f < 100 ? 3 : 1);
  const compress = (stroke*1000).toFixed(1);
  display({force, stroke:compress, impulse:paired(J,digits)+" N·s",
           vehicle:car.toFixed(2),cart:cart.toFixed(2)},ms.toFixed(1)+" ms",
          `At ${ms.toFixed(1)} milliseconds the vehicle gains ${J.toFixed(digits)} newton seconds of momentum and the cart loses the same amount. The forces have magnitude ${(f/1000).toFixed(3)} kilonewtons. Compression is ${compress} millimetres.`);
  const { w,h,g,line,label,dot,complete } = plot(svg);
  if (!w || !h) return;
  const left=33, right=w-11, top=20, bottom=h-38;
  const x = t => left + (right-left)*t/80;
  const y = kn => (top+bottom)/2 - (bottom-top)*kn/100;
  label(3,11,"F (kN)"); label(x(40),bottom+33,"Contact time (ms)");
  for (const kn of [-45,0,45]) {
    line(kn ? "f-grid" : "f-axis",left,y(kn),right,y(kn));
    label(left-6,y(kn)+4,kn===0 ? "0" : kn>0 ? "+45" : "−45","end");
  }
  for (let i=0;i<=80;i+=20) {
    line("f-grid",x(i),top,x(i),bottom);
    label(x(i),bottom+16,i);
  }
  // Every slider position is also an exact vertex at the end of both fills.
  for (const sign of [1,-1]) {
    const p = [];
    for (let n=0; n<=160; n++) {
      p.push(`${x(n/2).toFixed(2)},${y(sign*pulse(n/2000).f/1000).toFixed(2)}`);
    }
    const fill = `M${p.slice(0,Math.round(ms*2)+1).join(" L")} L${x(ms)},${y(0)} Z`;
    element(g,"path","f-deep",{ d:fill });
    element(g,"path",sign > 0 ? "f-stroke" : "f-stroke f-dashed",{d:"M"+p.join(" L")});
  }
  line("f-hair",x(ms),top,x(ms),bottom);
  dot("f-point",x(ms),y(f/1000),3.8);
  if (f) dot("f-point",x(ms),y(-f/1000),3.8);
  complete();
  return px => (px-left)*80/(right-left);
}

for (const panel of document.querySelectorAll(".gt13 .gt13-panel")) {
  const svg = panel.querySelector(".gt13-plot");
  const range = panel.querySelector('input[type="range"]');
  const clock = panel.querySelector("output");
  const update = svg.dataset.plot === "wind" ? wind : impact;
  const set = (values, time, description) => {
    for (const el of panel.querySelectorAll("[data-read]")) el.textContent = values[el.dataset.read];
    clock.value = time;
    svg.setAttribute("aria-label",description);
    range.setAttribute("aria-valuetext",description);
    const fraction = (range.valueAsNumber-Number(range.min))/(Number(range.max)-Number(range.min));
    range.style.setProperty("--f-progress", (fraction*100)+"%");
  };
  let hit;
  const draw = () => { hit = update(svg,range.valueAsNumber,set); };
  const seek = e => {
    if (!hit || !e.isPrimary) return;
    const box = svg.getBoundingClientRect();
    const value = hit((e.clientX-box.left)*svg.clientWidth/box.width);
    const step = Number(range.step), lo = Number(range.min);
    range.value = (lo+Math.round((value-lo)/step)*step).toFixed(3);
    draw();
  };
  svg.addEventListener("pointerdown",e => {
    if (!e.isPrimary || e.button !== 0) return;
    svg.setPointerCapture(e.pointerId);
    seek(e);
  });
  svg.addEventListener("pointermove",e => { if (svg.hasPointerCapture(e.pointerId)) seek(e); });
  range.disabled = false;
  range.addEventListener("input",draw);
  if ("ResizeObserver" in window) new ResizeObserver(draw).observe(svg);
  else window.addEventListener("resize",draw);
  window.addEventListener("pageshow",draw);
  draw();
}
