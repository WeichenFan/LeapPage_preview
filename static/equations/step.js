let serial = 0;

// Fixed terminals. The arrow shows conventional flow, not the voltage reference.
export function heater(element) {
  const resistance = 4, duration = 0.25;
  const name = 'pulse-current-' + ++serial;
  const signed = n => n < 0 ? '−' + Math.abs(n) : n > 0 ? '+' + n : '0';
  const root = document.createElement('div');
  root.className = 'pulse';
  root.innerHTML = `
    <div class="pulse-frame">
      <div class="pulse-circuit">
        <div class="pulse-switch" role="radiogroup" aria-label="Current, positive from A to B">
          <span aria-hidden="true">Current</span>
          <div class="pulse-options">
            ${[-3, 0, 3].map(i => `<label>
              <input type="radio" name="${name}" value="${i}" ${i === -3 ? 'checked' : ''}>
              <span>${signed(i)} A</span>
            </label>`).join('')}
          </div>
        </div>
        <svg viewBox="0 0 280 94" aria-hidden="true" focusable="false">
          <g fill="none" stroke="currentColor" stroke-width="1.8" stroke-linejoin="round">
            <path d="M24 48H68l6 -12 12 24 12 -24 12 24 12 -24 12 24 12 -24 12 24 12 -24 12 24 12 -24 12 24 6 -12H256"/>
            <circle cx="20" cy="48" r="4"/><circle cx="260" cy="48" r="4"/>
          </g>
          <g text-anchor="middle" fill="currentColor">
            <text x="20" y="81">A</text><text x="260" y="81">B</text>
            <text x="140" y="86">${resistance} Ω</text>
            <g class="pulse-flow">
              <text class="pulse-a" x="20" y="28"></text>
              <text class="pulse-b" x="260" y="28"></text>
              <path class="pulse-arrow" d="M70 17H114M166 17H210m-7 -5 7 5 -7 5"
                    stroke="currentColor" stroke-width="1.8" stroke-linejoin="round" fill="none"/>
              <text class="pulse-amps" x="140" y="22"></text>
            </g>
          </g>
        </svg>
      </div>
      <div class="pulse-readings">
        <div role="status" aria-atomic="true">
          <span class="pulse-description"></span>
          <dl>
            <div><dt>Voltage</dt><dd data-measure="voltage"></dd><dd>V<sub>A</sub> − V<sub>B</sub></dd></div>
            <div><dt>Power</dt><dd data-measure="power"></dd><dd>V × I</dd></div>
            <div><dt>Work</dt><dd data-measure="work"></dd><dd>P × Δt</dd></div>
          </dl>
        </div>
        <p>Work covers one ${duration} s pulse. Sum pulses separately for a total.</p>
      </div>
    </div>`;

  const find = selector => root.querySelector(selector);
  function draw(i) {
    const v = i * resistance, p = i * v;
    const minus = '−';
    find('.pulse-a').textContent = i > 0 ? '+' : i < 0 ? minus : '';
    find('.pulse-b').textContent = i < 0 ? '+' : i > 0 ? minus : '';
    find('.pulse-arrow').setAttribute('display', i ? 'inline' : 'none');
    find('.pulse-arrow').setAttribute('transform', i < 0 ? 'translate(280 0) scale(-1 1)' : 'translate(0 0)');
    find('.pulse-amps').textContent = i ? Math.abs(i) + ' A' : 'No current';
    find('.pulse-description').textContent = resistance + ' ohms. ' + (i
      ? (i < 0 ? 'B is positive. Current flows from B to A.' : 'A is positive. Current flows from A to B.')
      : 'No current. A and B have equal potential.');
    find('[data-measure=voltage]').textContent = signed(v) + ' V';
    find('[data-measure=power]').textContent = p + ' W';
    find('[data-measure=work]').textContent = p * duration + ' J';
  }
  root.addEventListener('change', e => {
    if (e.target.name === name && e.target.checked) draw(Number(e.target.value));
  });
  draw(Number(find('input:checked').value));
  element.replaceChildren(root);
}
