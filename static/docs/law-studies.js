import {lawData} from './law-data.js?v=series2';
import {details, esc, sample, table} from './shared.js';

const byId = new Map(lawData.map(law => [law.id, law]));
const groups = [...new Set(lawData.map(law => law.group))];
const cases = lawData.flatMap(law => law.cases);
const nRejected = cases.filter(c => c.rejected).length;
const counts = key => cases.filter(c => c.guard === key).length;
const verdict = {
  agreed: 'Decision checks agree',
  disagreed: 'Decision refused · conflicting validity flags',
  ambiguous: 'Decision refused · ambiguous range or branch',
  unsupported: 'Decision refused · exact check unavailable',
  refused: 'Input rejected as expected'
};
const unit = u => u === '1' ? 'unitless' : u.replaceAll('ohm','Ω').replaceAll('*','·')
  .replaceAll('^2','²').replaceAll('^3','³');
const signed = n => String(n).replaceAll('-', '−');
const show = n => signed(Number(n.toPrecision(8)));
const titleCase = text => text.charAt(0).toUpperCase() + text.slice(1);

function options(law, chosen) {
  return Object.keys(verdict).map(guard => {
    const rows = law.cases.map((c,i) => {
      if (c.guard !== guard) return '';
      let name = titleCase(c.name);
      if (/^independent case \d+$/i.test(c.name)) {
        const [key] = Object.keys(law.actions);
        name = 'Example '+(i+1)+' · '+key.replaceAll('_',' ')+' '+show(c.inputs[key])+' '+unit(law.actions[key][0]);
      }
      return '<option value="'+i+'"'+(i===chosen ? ' selected' : '')+'>'+esc(name)+'</option>';
    }).join('');
    return rows ? '<optgroup label="'+esc(verdict[guard])+'">'+rows+'</optgroup>' : '';
  }).join('');
}

function citation(text) {
  // Keep every equation locator and the original order of links. No HTML in data.
  return text.split(/(https:\/\/[^\s,]+)/g).map((part,i) => {
    if (i%2 === 0) return esc(part);
    const url = new URL(part);
    const section = url.pathname.match(/\/pages\/(\d+)-(\d+)-/);
    const caption = section ? 'OpenStax §'+section[1]+'.'+section[2] :
      url.hostname === 'doi.org' ? 'DOI '+url.pathname.slice(1) :
      url.pathname.endsWith('.pdf') ? 'PDF · p. '+url.hash.slice(6) : 'Cambridge DoITPoMS';
    return '<a href="'+esc(part)+'">'+esc(caption)+' ↗</a>';
  }).join('');
}

function equations(law) {
  const constant = Object.entries(law.constants).map(([name,[u,value,why]]) =>
    [field(name,why),'<code>'+esc(signed(value))+' '+esc(unit(u))+'</code>']);
  const terms = law.terms.map(([name,u,formula]) => [field(name,unit(u)), '<code>'+esc(formula)+'</code>']);
  const results = Object.entries(law.outputs).map(([name,[u]]) =>
    [field(name,unit(u)), '<code>'+esc(law.formulas[name])+'</code>']);
  return '<div class="law-terms">'+
    table(['Term','Definition'],[...constant,...terms,...results])+
    '<p class="small law-copy">Read ** as a power. Inputs and results use the units shown.</p></div>';
}

function field(name,description) {
  return '<code>'+esc(name)+'</code><br><small>'+esc(description)+'</small>';
}

function parameters(law,c) {
  const inputs = Object.entries({...law.parameters,...law.actions});
  return table(['Input','Value','Allowed range'],inputs.map(([k,[u,lo,hi,label]]) =>
    [field(k,label), esc(signed(c.inputs[k]))+' '+esc(unit(u)),
     esc(signed(lo))+' to '+esc(signed(hi))]));
}

function warning(law,c) {
  const conflict = c.conflict;
  const reason = {
    invalid: 'The CPU and exact arithmetic disagree on the invalid flag. The rounded range test passes, but the exact binary input falls outside the stated decimal limit.',
    encoded: 'The shortest decimal is inside the stated interval. The encoded minimum rounds upward, so the decimal falls below that minimum. The range tests disagree even though the invalid flags match.',
    branch: 'Both paths reject the negative peak stress. They follow different decision branches. The binary strain also exceeds the upper limit that its shortest decimal spelling meets.',
    unsupported: 'An intermediate value cannot be represented by this rational check. The numerical example alone cannot confirm a decision.',
    refused: 'This is a rejection control. The supplied inputs violate the model conditions.'
  }[conflict?.kind || c.guard];
  const inputs = {...law.parameters,...law.actions};
  const edges = (conflict?.edges || []).map(e => {
    const units = esc(unit(inputs[e.field][0]));
    return '<p class="small"><code>'+esc(e.field)+'</code> · '+esc(e.edge)+' limit '+
      esc(signed(e.decimal))+' '+units+'<br>The binary value is <code>'+esc(signed(e.binary))+
      '</code> '+units+'. Its signed difference from the limit is <code>'+esc(signed(e.difference))+
      '</code> '+units+'.</p>';
  }).join('');
  return '<div class="law-warning" role="note"><strong>'+esc(verdict[c.guard] || 'Decision refused')+
    '</strong><p>'+esc(reason || 'This case has no confirmed decision.')+
    ' The guard returns no state or flags.</p>'+edges+'</div>';
}

function results(law,c) {
  if (c.guard !== 'agreed' || !c.accepted) return warning(law,c);
  return table(['Output','CPU value','Reference'],Object.entries(law.outputs).map(([k,[u,label]]) =>
    [field(k,label),'<b class="law-result">'+esc(show(c.accepted[k]))+'</b> '+esc(unit(u)),
      esc(show(c.diagnostic.expected[k]))+' '+esc(unit(u))]))+
      '<p class="law-copy">'+esc(c.diagnostic.why)+'</p>';
}

function precision(law,c) {
  const d = c.diagnostic;
  const rows = Object.keys(d.expected).map(k => [
    field(k,k === 'invalid' ? 'flag' : unit(law.outputs[k][0])),
    esc(signed(d.values[k])),esc(signed(d.expected[k])),esc(signed(d.tolerance[k]))]);
  const notice = c.guard === 'agreed' ? '' :
    '<p class="law-copy"><strong>Diagnostic only.</strong> These nominal formula values are unguarded. Never use them as a decision or prediction.</p>'+
    '<p>'+esc(d.why)+'</p>';
  return notice+table(['Field','Unguarded CPU','Target','Tolerance'],rows)+
    '<p class="small law-copy">The numerical comparison uses absolute tolerances before display rounding. The separate decision check uses binary64 inputs and tests sensitivity to their shortest decimal spelling.</p>';
}

function limits(law) {
  const conditions = law.require.map(([label,rule]) =>
    '<p>'+esc(titleCase(label))+'<br><code>'+esc(rule)+'</code></p>').join('');
  return '<p>'+esc(law.frame)+'</p><div class="law-terms">'+conditions+'</div>'+
    law.limits.map(limit => '<p>'+esc(limit)+'</p>').join('');
}

function python(law,c) {
  return [
    'from leapsim.agentic import reference, registry',
    '',
    'entry = registry.load('+JSON.stringify(law.id)+')',
    'law = entry.law',
    'name = '+JSON.stringify(c.name),
    'case = next(c for c in reference.cases(law) if c.name == name)',
    'row = {v.name: float(a) for v, a in zip(law.inputs, case.u[0])}',
    'check = entry.guarded(row, backend="cpu")',
    'print(check["status"])',
    'if check["status"] != '+JSON.stringify(c.guard)+':',
    '    raise RuntimeError("This case returned a different decision")',
    ...(c.guard === 'agreed' ? ['if check["ok"]:',
      '    print({k: check["state"][k] for k in case.want})', 'else:', '    raise RuntimeError(check["reason"])'] :
      ['if check["ok"] or check["state"] is not None or check["flags"] is not None:',
       '    raise RuntimeError("Unexpected decision output")','print(check["reason"])'])
  ].join('\n');
}

function readout(law,c) {
  return '<h3>'+esc(law.title)+'</h3><p>'+esc(law.description)+'</p>'+
    results(law,c)+parameters(law,c)+
    '<p class="small law-copy">Exact comparisons concern range and validity decisions at this point. Continuous outputs use floating-point arithmetic.</p>'+
    details('Equations and constants',equations(law))+
    details('Assumptions and limits',limits(law))+
    details(c.guard === 'agreed' ? 'Numerical comparison' : 'Diagnostic only · unguarded comparison',precision(law,c))+
    details('Run this case in Python',
      '<p class="small law-copy">Install the <a href="#setup">source checkout</a> for this version of LeanSim. The CPU guard returns a usable decision only on agreement. Stop on every other status.</p>'+
      sample('LeapSim · CPU',python(law,c),'py'))+
    '<p class="small law-copy"><b>Source</b> · '+citation(law.source)+'</p>';
}

function statusLine(law,c) {
  return esc(law.group)+' · <code>'+esc(law.id)+'</code> · Case '+(law.cases.indexOf(c)+1)+' · '+
    esc(verdict[c.guard] || 'Decision refused');
}

function initialCase(law) {
  return law.cases.findIndex(c => !c.rejected);
}

export function lawStudies(header) {
  const [,key,number,...extra] = location.hash.slice(1).split('/');
  if (extra.length || (key && !byId.has(key)) || (number !== undefined &&
      (!byId.has(key) || !/^[1-9]\d*$/.test(number) || +number > byId.get(key).cases.length))) {
    return header('Physics','Law examples','Unknown reference case','This link does not identify a case in the current collection.')+
      '<p><a href="#law-studies">Browse the law examples</a></p>';
  }
  const law = byId.get(key) || lawData[0];
  const i = byId.has(key) && /^[1-9]\d*$/.test(number) && +number <= law.cases.length ?
    Number(number)-1 : initialCase(law);
  const choices = groups.map(group => '<optgroup label="'+esc(group)+'">'+
    lawData.filter(x => x.group === group).map(x =>
      '<option value="'+esc(x.id)+'"'+(x===law ? ' selected' : '')+'>'+esc(x.label)+'</option>'
    ).join('')+'</optgroup>').join('');
  return header('Physics',lawData.length+' laws · '+groups.length+' subjects','Check a physical law',
    'Choose a law and an input. Compare the calculation with a reference value, then see whether the model accepts the input. This collection covers '+(cases.length-nRejected)+
    ' numerical examples and '+nRejected+' deliberate rejections.')+
    '<section class="law-studies" aria-label="Physical law examples">'+
    '<p class="small"><b>'+counts('agreed')+' of '+cases.length+' cases return a usable guarded result.</b> The guard withholds results for '+
      counts('refused')+' rejected inputs, '+counts('disagreed')+' flag disagreements, '+
      counts('ambiguous')+' ambiguous cases and '+counts('unsupported')+' unsupported calculations.</p>'+
    '<div class="chooser"><label>Law<select id="law-pick" aria-controls="law-case law-readout">'+choices+
    '</select></label><label>Reference case<select id="law-case" aria-controls="law-readout">'+options(law,i)+
    '</select></label></div><div role="status" id="law-status" class="small">'+statusLine(law,law.cases[i])+'</div>'+
    '<div id="law-readout">'+readout(law,law.cases[i])+'</div></section>';
}

export function wireLawStudies() {
  const root = document.querySelector('.law-studies');
  if (!root || root.dataset.wired) return;
  root.dataset.wired = '1';
  const picker = root.querySelector('#law-pick'), menu = root.querySelector('#law-case');
  const panel = root.querySelector('#law-readout'), status = root.querySelector('#law-status');
  const cache = new Map();
  // Scope sample IDs to the current article. The guide clears them on navigation.
  const key = () => picker.value+'/'+(Number(menu.value)+1);
  cache.set(key(),panel.innerHTML);
  function update(changedLaw) {
    const law = byId.get(picker.value);
    if (changedLaw) menu.innerHTML = options(law,initialCase(law));
    const c = law.cases[Number(menu.value)], link = key();
    if (!cache.has(link)) cache.set(link,readout(law,c));
    const expanded = [...panel.querySelectorAll('details')].map(el => el.open);
    panel.innerHTML = cache.get(link);
    // A previous case's open table must not expose a refused case's nominal values.
    panel.querySelectorAll('details').forEach((el,i) => {
      el.open = !!expanded[i] && (i !== 2 || c.guard === 'agreed');
    });
    status.innerHTML = statusLine(law,c);
    history.replaceState(history.state,'','#law-studies/'+link);
  }
  picker.addEventListener('change', () => update(true));
  menu.addEventListener('change', () => update(false));
}
