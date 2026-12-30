// The zero-power, two-cell case of contact_heun(). Temperature in K, time in s.
// Follow Network.expressions in stage order so the gap is an independent readout.
const initial = [320, 300];
const capacity = [4, 8];
const h = 1;

function exchange(g) {
  const rates = t => {
    const q = g * (t[1] - t[0]);
    return [q, -q];
  };
  const first = rates(initial);
  const euler = initial.map((t, i) => t + (h / capacity[i]) * first[i]);
  const second = rates(euler);
  const heun = initial.map((t, i) => t + (0.5 * h / capacity[i]) * (first[i] + second[i]));
  const read = t => ({
    gap: t[0] - t[1],
    energy: capacity[0] * (t[0] - initial[0]) + capacity[1] * (t[1] - initial[1])
  });
  const z = h * g * (1 / capacity[0] + 1 / capacity[1]);
  // In the continuous model, C1 T1' + C2 T2' = 0 identically.
  const exact = {gap: (initial[0] - initial[1]) * Math.exp(-z), energy: 0};
  return {
    temperatures: heun, heat: capacity[0] * (initial[0] - heun[0]),
    heun: read(heun), euler: read(euler), exact
  };
}

const fmt = x => String(Number(x.toFixed(5)));

function el(tag, cls, ...children) {
  const element = document.createElement(tag);
  if (cls) element.className = 'hgap-' + cls;
  element.append(...children);
  return element;
}

export function mountGap(root) {
  root.classList.add('hgap');
  const stamp = el('div', 'stamp', 'Browser arithmetic only. No GPU results.');
  const top = el('div', 'top', el('strong', '', 'Heat exchange in one second'), stamp);
  const slider = el('input', 'g');
  // Dyadic increments make the two discrete balances exactly representable here.
  Object.assign(slider, {type:'range', min:'0', max:'2', step:'0.0625', value:'1'});
  slider.setAttribute('aria-label', 'Contact conductance G in watts per kelvin');
  const setting = el('span', 'setting');
  const label = el('label', 'control',
    el('span', 'key', el('span', '', 'Contact conductance ', el('i', '', 'G')), setting),
    el('span', 'scale', '0', slider, '2'));

  const temperatures = initial.map(() => el('strong', 'temperature'));
  const cells = initial.map((t, i) => el('div', 'cell',
    el('span', 'cellname', 'Cell ' + (i + 1) + ' · ' + capacity[i] + ' J/K'),
    el('span', 'start', 'Start ' + t + ' K'),
    temperatures[i]));
  const heat = el('span', 'heat');
  const flow = el('div', 'flow', heat, el('span', 'arrow'));
  const pair = el('div', 'pair', cells[0], flow, cells[1]);
  const demo = el('div', 'demo', label, pair,
    el('div', 'caption', 'Heun temperatures and heat transferred after 1 s. The pair is insulated and receives no external power.'));

  const table = el('table', 'table');
  table.setAttribute('aria-label', 'Temperature gap and change in stored energy after one second');
  const heading = el('tr');
  for (const label of ['Gap factor', 'Gap (K)', 'ΔE (J)']) {
    const th = el('th', '', label);
    th.scope = 'col';
    heading.append(th);
  }
  const body = el('tbody');
  table.append(el('thead', '', heading), body);
  const rows = [
    ['heun', 'Heun', '1 − z + z²/2'],
    ['euler', 'Euler', '1 − z'],
    ['exact', 'Analytic', 'exp(−z)']
  ].map(([key, name, multiplier]) => {
    const label = el('th', '', name, el('span', 'factor', multiplier));
    label.scope = 'row';
    const gap = el('span', 'value');
    const energy = el('span', 'energy');
    const fill = el('span', 'fill');
    const bar = el('span', 'track', fill);
    bar.setAttribute('aria-hidden', 'true');
    body.append(el('tr', key, label, el('td', '', gap, bar), el('td', '', energy)));
    return {key, gap, energy, fill};
  });

  const difference = el('span', 'difference');
  difference.setAttribute('role', 'status');
  difference.setAttribute('aria-atomic', 'true');
  const explanation = el('div', 'explanation',
    'In each method, one cell gains exactly the heat the other loses. Both give ΔE = C₁ΔT₁ + C₂ΔT₂ = 0. ',
    el('strong', '', 'Check the temperature gap T₁ − T₂. '),
    'Multiply its initial 20 K by the factor shown, with z = hG(1/C₁ + 1/C₂) and h = 1 s. ',
    difference);
  root.replaceChildren(top, el('div', 'grid', demo, table), explanation);

  function update() {
    const g = slider.valueAsNumber;
    const result = exchange(g);
    const units = fmt(g) + ' W/K';
    setting.textContent = units;
    slider.setAttribute('aria-valuetext', fmt(g) + ' watts per kelvin');
    temperatures.forEach((t, i) => { t.textContent = fmt(result.temperatures[i]) + ' K'; });
    heat.textContent = fmt(result.heat) + ' J';
    flow.classList.toggle('hgap-zero', g === 0);
    for (const row of rows) {
      const {gap, energy} = result[row.key];
      row.gap.textContent = fmt(gap);
      row.energy.textContent = fmt(energy);
      row.fill.style.width = (100 * gap / (initial[0] - initial[1])) + '%';
    }
    difference.textContent = g === 0
      ? 'At zero conductance every gap stays at 20 K. Increase G to distinguish the steps.'
      : 'Heun leaves a gap ' + fmt(result.heun.gap - result.euler.gap) + ' K larger than Euler.';
  }
  slider.addEventListener('input', update);
  update();
}
