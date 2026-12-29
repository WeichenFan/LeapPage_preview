import {table} from './benchmarks.js?v=public2';
import {details,esc} from './shared.js';

// Per row: training length, selected RMSE, control RMSE, selected peak, control peak.
// The fourth row is a separate test after refitting. Pooled RMSE uses all validation errors.
const studies = {
  circuit: {
    title: 'Wiener–Hammerstein circuit', unit: 'mV', places: 5,
    question: 'Can a model predict the output voltage from the drive signal alone after 50 initial readings?',
    selected: 'Backprop', control: 'FIR51', count: 8, fold: 15950, test: 78750,
    pooled: [5.610639856946901,42.210748216508854],
    rows: [
      [52000,5.882709541301854,43.168768642995275,61.80084569596178,303.5185699269972],
      [68000,5.31559232426009,41.545854089101475,37.632018270122636,326.86362072217025],
      [84000,5.619256668637478,41.90037251441989,99.949601753764,291.5443934412607],
      [100000,8.404490106793363,43.40223220401915,173.8663439637005,442.51023061605565]
    ],
    lead: 'Backprop had lower error on all three validation windows and on the test. Two filters surround a nonlinear response. The last eight initialization errors supply a correction that decays over time.',
    controlInfo: 'FIR51 fits an intercept and 51 weights for the current drive and 50 prior samples. It ignores measured outputs after copying the initializer. Backprop uses two 96-tap filters, a bounded polynomial and a hyperbolic tangent. The fitted coefficients need not identify the physical circuit.',
    scoring: 'The circuit was sampled at 51,200 Hz. Training used samples 5,200 through 105,199 of the original recording. The next 50 initialized the test. We scored samples 105,250 through 183,999. Indices start at zero.',
    limit: 'Checking nine truncated or altered drive sequences can detect some uses of future inputs. It cannot establish causality for every drive. One correlated recording gives no estimate of variation across circuits.',
    credit: 'J. Schoukens, J. Suykens and L. Ljung, SYSID 2009',
    source: 'https://www.nonlinearbenchmark.org/benchmarks/wiener-hammerstein',
    protocol: 'L120-L139', published: '1.52 mV'
  },
  tanks: {
    title: 'Cascaded tanks', unit: 'V', places: 6,
    question: 'Can a model predict the lower tank’s sensor voltage from the pump drive when the upper tank can overflow?',
    selected: 'Cascade', control: 'ARX22', count: 6, fold: 142, test: 974,
    pooled: [0.552896624919287,0.5041643156618899],
    rows: [
      [448,0.40008338734729637,0.18833217817658268,0.751519306692809,0.4582582164222879],
      [640,0.4125092604452294,0.3688061878747085,0.8549140315070964,0.8942161779976008],
      [832,0.7660635918493057,0.7688029383457471,1.3969116216731052,1.7820825364364055],
      [1024,0.7320783080669754,0.7148809721203377,2.40472053095168,2.252499358058631]
    ],
    lead: 'The fixed ARX22 control had lower pooled validation error and lower test error. Cascade edged ahead on the last validation window. Its test RMSE was 17.2 mV higher than ARX22’s.',
    controlInfo: 'ARX22 fits an intercept and two lags each of pump and sensor voltage. After initialization it feeds its own predictions back. Cascade models two nonnegative stores, square-root flow and drainage, and overflow from the upper tank into the lower one. A linear scale and offset convert lower storage to voltage.',
    scoring: 'Training and testing used separate recordings of 1,024 samples each, four seconds apart. The first 50 sensor readings initialized the test. We scored indices 50 through 1,023, starting from zero.',
    limit: 'The study checked each prediction against a simulation using only the drive through that sample. A voltage match cannot identify water heights or the true overflow path. One test recording cannot establish the ranking on other pump sequences.',
    credit: 'M. Schoukens, P. Mattsson, T. Wigren and J. P. Noël',
    source: 'https://doi.org/10.4121/12960104',
    protocol: 'L96-L119', published: '0.427 V'
  }
};

const n = i => i.toLocaleString('en-US');
const metrics = ['RMSE','Peak absolute error'];
const article = 'https://doi.org/10.1017/dce.2026.10067';
const windows = 'https://github.com/MaartenSchoukens/nonlinear_benchmarks/blob/v1.0/nonlinear_benchmarks/benchmarks.py#';
const ink = 'var(--accent,var(--rose))';
const mark = solid => 'display:block;box-sizing:border-box;height:8px;'+
  (solid ? 'background:'+ink+';' : 'border:1.5px solid currentColor;');

function resultTable(s) {
  const row = (method,i) => {
    const score = values => {
      const v = values[i].toFixed(s.places);
      return values[i] < values[1-i] ? '<b>'+v+'</b>' : v;
    };
    return [method+'<small>'+(i ? 'Fixed control' : 'Selected on training data')+'</small>',
      score(s.pooled), score(s.rows[3].slice(1,3))];
  };
  return table('Table 1. Root mean square error in '+s.unit+'. Lower is better. Bold marks the smaller error in each column.',
    ['Model','Validation · '+n(3*s.fold),'Test · '+n(s.test)],
    [row(s.selected,0),row(s.control,1)],'overview');
}

function plot(s,metric) {
  const offset = metric ? 3 : 1;
  const title = metrics[metric]+' ('+s.unit+')';
  const max = Math.max(...s.rows.flatMap(row => row.slice(offset,offset+2)));
  const step = Math.pow(10,Math.floor(Math.log10(max)));
  const upper = Math.ceil(max/step)*step;
  const fmt = x => x.toFixed(s.unit==='V' ? 4 : 3);
  const name = r => r===3 ? 'Test' : n(s.rows[r][0]);
  const accessible = s.rows.map((row,r) =>
    (r===3 ? 'Test' : 'Training length '+name(r))+', '+s.selected+' '+fmt(row[offset])+', '+
    s.control+' '+fmt(row[offset+1])).join('. ');
  const bars = s.rows.map((row,r) => {
    const single = i => {
      const value = row[offset+i];
      return '<span style="display:block;background:var(--line);height:1px;position:relative;align-self:center">'+
        '<span style="position:absolute;top:-4px;width:'+(100*value/upper)+'%;'+mark(!i)+'"></span></span>'+
        '<span style="text-align:right">'+fmt(value)+'</span>';
    };
    return '<div style="display:grid;grid-template-columns:4.2em minmax(0,1fr) 4.9em;column-gap:9px;align-items:center;line-height:1.4;padding:5px 0;'+
      (r===3 ? 'border-top:1px solid currentColor;margin-top:5px;padding-top:9px' : '')+'">'+
      '<span style="grid-row:span 2">'+name(r)+'</span>'+single(0)+single(1)+'</div>';
  }).join('');
  return '<div role="img" aria-label="'+esc(title+'. '+accessible)+'" style="font-size:13px;font-variant-numeric:tabular-nums">'+
    '<div style="display:flex;flex-wrap:wrap;gap:5px 15px;align-items:center">'+
    [s.selected,s.control].map((label,i) => '<span style="display:inline-flex;gap:6px;align-items:center">'+
      '<i style="width:20px;'+mark(!i)+'"></i>'+label+'</span>').join('')+
    '<span style="margin-left:auto">'+title+' · 0–'+upper+'</span></div>'+bars+'</div>';
}

function summary(s,metric) {
  const [a,b] = s.rows[3].slice(metric ? 3 : 1, metric ? 5 : 3);
  return 'On the test record, '+(a<b ? s.selected : s.control)+' had the lower '+
    (metric ? 'peak absolute error' : 'RMSE')+' by '+Math.abs(a-b).toFixed(s.places)+' '+s.unit+'.';
}

export function nonlinear(header,slug) {
  const s = studies[slug];
  if (!s || !Object.hasOwn(studies,slug)) throw new RangeError('Unknown study');
  return header('Public benchmarks','System identification',s.title,s.question)+
    '<div class="science" id="nonlinear-'+slug+'">'+
    '<p class="small"><a href="'+s.source+'">Original experiment ↗</a> · <a href="'+windows+s.protocol+'">Scoring window ↗</a></p>'+
    '<p>'+s.lead+'</p>'+resultTable(s)+
    '<h3>How does the error change across windows?</h3>'+
    '<p class="small">Each number at left is the training length. The next 50 readings initialize each forecast. We scored the following '+
    n(s.fold)+' samples in each validation window. The final row shows the separate test after refitting.</p>'+
    '<div class="bench-controls"><fieldset><legend class="bench-hidden">Select error measure</legend>'+
    metrics.map((label,i)=>'<button type="button" data-metric="'+i+'" aria-controls="'+slug+'-errors" aria-pressed="'+(i===0)+'">'+label+'</button>').join('')+
    '</fieldset></div><figure style="margin:0"><div id="'+slug+'-errors">'+plot(s,0)+'</div>'+
    '<figcaption class="small" aria-live="polite">'+summary(s,0)+'</figcaption></figure>'+
    '<p>For context, Schoukens et al. report an OLSTM test RMSE of '+s.published+
    ' in <a href="'+article+'">Table 6</a>. They used ten random initializations and validation to select the network settings. We did not rerun OLSTM. The figures above compare only the two local models.</p>'+
    details('How we chose and tested the models',
      '<p>We ranked '+s.count+' candidates by one RMSE over all '+n(3*s.fold)+
      ' validation errors. The scoring windows are disjoint, though the training prefixes overlap. All candidates completed all three folds. The fixed control stayed outside selection.</p>'+
      '<p>'+s.scoring+' Both models received drive inputs through the current sample and no further measured outputs after initialization.</p>'+
      '<p>'+s.controlInfo+'</p><p>'+s.limit+'</p>'+
      '<p class="small">Experiment by <a href="'+s.source+'">'+s.credit+'</a>.</p>')+'</div>';
}

export function wireNonlinear(slug) {
  const root = document.getElementById('nonlinear-'+slug);
  if (!root || root.dataset.wired) return;
  root.dataset.wired='1';
  const buttons = root.querySelectorAll('button[data-metric]');
  const chart = document.getElementById(slug+'-errors');
  const caption = root.querySelector('figcaption');
  buttons.forEach(b => b.addEventListener('click', () => {
    const metric = Number(b.dataset.metric);
    buttons.forEach(el => el.setAttribute('aria-pressed',String(el===b)));
    chart.innerHTML=plot(studies[slug],metric);
    caption.textContent=summary(studies[slug],metric);
  }));
}
