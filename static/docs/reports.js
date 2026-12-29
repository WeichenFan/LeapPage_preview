import {emps} from './emps-data.js?v=public5';
import {heat} from './heat-data.js?v=public4';
import {scores,seconds,exportError} from './steel-data.js?v=public3';
import {table} from './benchmarks.js?v=public2';
import {details} from './shared.js';
import {published as molecules,wirePublished} from './s66.js?v=public2';

const links=key=>'<nav class="action-links" aria-label="Public benchmark datasets">'+
 [['','Overview'],['s66','S66'],['steels','Matbench steels'],['heat','TCLab'],['emps','EMPS']].map(([id,label])=>
  id===key?'<strong aria-current="page">'+label+'</strong>':'<a href="#benchmarks'+(id?'/'+id:'')+'">'+label+'</a>').join('')+'</nav>';
const lead='https://github.com/materialsproject/matbench/blob/102cff4f2765abf6222348b98e65f65957b6e77e/docs/Leaderboards%20Per-Task/matbench_v0.1_matbench_steels/index.html';
const methods=[['extra_trees','Extra Trees'],['blend','Ensemble'],['relu','Neural map'],['ridge','Ridge regression'],['median','Training median']];
const fmt=n=>n.toFixed(2);
function overview(header){
 return header('Public benchmarks','Overview','Physics benchmarks','Compare predictions with published data. Each experiment has its own units, controls and error measure.')+
 '<div class="science" id="public-index">'+
 table('Table 1. Lowest error among the methods we tested. Open a row for the preselected model, comparison methods and predictions.',
 ['Public test','Scope','Method','Error'],
 [['<a href="#benchmarks/s66">S66 ↗</a>','66 molecular pairs','ωB97M-V · QZVP','<b>0.140 kcal/mol</b> MAE'],
 ['<a href="#benchmarks/steels">Matbench steels ↗</a>','312 measured alloys','Extra Trees','<b>'+fmt(scores.extra_trees.mean_fold_mae)+' MPa</b> MAE'],
 ['<a href="#benchmarks/heat">TCLab ↗</a>','1,198 sensor readings','Variable heat loss','<b>'+heat.learned.rmse_K.toFixed(3)+' K</b> RMSE'],
 ['<a href="#benchmarks/emps">EMPS ↗</a>','24,821 motor positions','Symmetric drag','<b>'+fmt(emps.tied.rmse_mm)+' mm</b> RMSE']],'overview')+
 '<h3>What did LeanCore change?</h3>'+
 '<p><a href="#benchmarks/s66">Molecular binding.</a> Starting the GPU4PySCF calculation from two isolated electron densities cut summed solver time from 475.8 to 434.1 seconds at the larger basis. The choice of basis accounted for the improvement in accuracy.</p>'+
 '<p><a href="#benchmarks/steels">Steel strength.</a> The Extra Trees baseline predicted the onset of plastic deformation more accurately than the preselected ensemble. The neural map ran inside KernelIR. The experiment measures yield strength from composition alone.</p>'+
 '<p><a href="#benchmarks/heat">Heat transfer.</a> We fitted a temperature-dependent heat loss to a two-heater experiment. On the separate validation run, this term slightly reduced the error across the two sensors.</p>'+
 '<p><a href="#benchmarks/emps">Motor friction.</a> Learning how drag varies with speed reduced position error from 9.61 to 5.33 mm. On the held-out pulses, a simpler fit reached 4.70 mm.</p>'+
 '<p class="small">These are our measurements, with no official leaderboard submission. The separate <a href="#checks">formula checks</a> cover numerical agreement and batching for 36 teaching examples.</p></div>';
}
function materials(header){
 const rows=methods.map(([id,name])=>{
   const r=scores[id];
   return [name,(id==='extra_trees'?'<b>'+fmt(r.mean_fold_mae)+'</b>':fmt(r.mean_fold_mae)),fmt(r.mean_fold_rmse),fmt(r.largest)];
 });
 return header('Public benchmarks','Materials science','Matbench · Steel strength','How closely can a model predict the stress at which a steel starts to deform permanently, given only its composition?')+
 '<div class="science" id="steel-results">'+links('steels')+
 '<p class="small"><a href="https://github.com/materialsproject/matbench/tree/102cff4f2765abf6222348b98e65f65957b6e77e/matbench">Official splits ↗</a> &nbsp; · &nbsp; <a href="static/docs/steel-folds.csv" download>Fold scores ↓</a> &nbsp; · &nbsp; <a href="static/docs/steel-predictions.csv" download>Predictions ↓</a></p>'+
 table('Table 1. Five official folds, 312 experimental yield strengths. Errors in MPa. MAE and RMSE are means across folds. Largest is the maximum error on any alloy.',
 ['Method','MAE','RMSE','Largest'],rows,'overview')+
 '<p>Extra Trees had the lowest error in this comparison. The preselected ensemble averaged 82.87 MPa. The <a href="'+lead+'">reference leaderboard</a> lists TabPFN-MatSelect-HYD at 75.38 MPa, 4.15 MPa below our strongest run. That value comes from the benchmark authors’ records.</p>'+
 '<h3>Where did the models struggle?</h3>'+
 table('Table 2. Mean absolute error by test fold, in MPa. Each alloy is tested once.',
 ['Fold','Alloys','Extra Trees','Ensemble','Neural map'],
 scores.blend.folds.map((f,i)=>[String(i),String(f.n),...methods.slice(0,3).map(([k])=>fmt(scores[k].folds[i].mae))]))+
 '<p>Composition leaves out heat treatment and grain size. A yield estimate can set the stress limit in a simple plasticity model. The data do not test the full stress–strain curve, unloading or fatigue.</p>'+
 '<h3>What did we verify?</h3>'+
 '<p>We fitted the neural map separately on each training fold. For all 312 withheld inputs, the KernelIR graph on CPU and direct evaluation agreed within '+exportError.toExponential(2).replace('e-',' × 10<sup>−')+'</sup> MPa. This numerical agreement coexists with a prediction error of 115.85 MPa against measurements.</p>'+
 '<p>For a separate uniaxial model, Lean checks that the returned stress stays within the yield limit, leaves elastic inputs unchanged and gives nonnegative plastic work for a positive elastic modulus. These statements hold for the stated return rule over real numbers. The strength model can still mispredict the yield point.</p>'+
 '<p>The H100 neural predictions matched the direct evaluator within 2.73 × 10<sup>−12</sup> MPa. We also froze each forest for inference. It reproduced all 312 Extra Trees predictions exactly. LeanCore reused each predicted strength over 96 loading steps. The point calculation matched the reference, and the computed ranges included both endpoints at each step. The ranges were up to 5 MPa wider than necessary. This checks an idealized stress update.</p>'+
 details('Data, training and timing',
 '<p>We used Matbench v0.1, task <code>matbench_steels</code>. The features are 14 elemental fractions. The official test folds contain 63, 63, 62, 62 and 62 alloys. Each fold received its own fit. Independent decimal arithmetic reproduced the mean absolute errors.</p>'+
 '<p>Extra Trees used 400 trees and seed 924. We also fitted a ridge regressor and a 384-unit ReLU map with fixed random projections and a ridge readout. We chose ensemble weights on four inner training folds. Its candidates included the controls and two types of kernel regression on three concentration scales. The public test targets played no role in fitting.</p>'+
 '<p>The five jobs took '+seconds.toFixed(2)+' CPU wall seconds summed across folds. This includes inner fits, prediction, neural export and its numerical check. Data loading and scoring are excluded. Each job used a single thread with NumPy 2.4.6, SciPy 1.17.1 and scikit-learn 1.7.2.</p>')+
 '<h3>Data and software</h3><p class="small"><a href="https://doi.org/10.1038/s41524-020-00406-3">Dunn et al., Matbench (2020)</a>. Experimental steel data via <a href="https://hackingmaterials.lbl.gov/matminer/dataset_summary.html#matbench-steels">matminer</a>. We used <a href="https://scikit-learn.org/stable/modules/generated/sklearn.ensemble.ExtraTreesRegressor.html">scikit-learn</a> for the tree baseline. The CSV files contain our predictions and aggregate errors.</p>'+
 '<div class="action-links"><a href="#benchmarks">All public benchmarks ↗</a><a href="#checks">Internal formula checks ↗</a></div></div>';
}
const heaterMethods=[['learned','Variable heat loss'],['published','Published coefficients'],['constant','Constant coefficient'],['linear','Linear model']];
function heating(header){
 const row=([key,name])=>{
  const s=heat[key];
  return [name,key==='learned'?'<b>'+s.rmse_K.toFixed(3)+'</b>':s.rmse_K.toFixed(3),...s.per_sensor_K.map(x=>x.toFixed(3)),s.max_K.toFixed(3)];
 };
 return header('Public benchmarks','Heat transfer','TCLab · Two heaters','Can one temperature reading from each sensor and a record of heater power predict the next ten minutes?')+
 '<div class="science" id="heater-results">'+links('heat')+
 '<p class="small"><a href="https://scholarsarchive.byu.edu/facpub/4166/">Original experiment ↗</a> &nbsp; · &nbsp; <a href="static/docs/heat-scores.csv" download>Scores ↓</a> &nbsp; · &nbsp; <a href="static/docs/heat-predictions.csv" download>Predictions ↓</a></p>'+
 table('Table 1. Prediction errors in kelvin. The first three columns of numbers show root mean square error. Peak is the largest absolute error.',
 ['Method','Both','Sensor 1','Sensor 2','Peak'],heaterMethods.map(row),'overview')+
 '<p>We selected the constant coefficient on the training run. On the separate validation run, letting heat loss increase with temperature reduced error by 0.035 K. The two sensors gave different answers. Compared with the published coefficients, the change helped sensor 2 and slightly worsened sensor 1.</p>'+
 '<h3>When does the prediction drift?</h3>'+
 '<div class="bench-controls"><label><span class="bench-hidden">Comparison model</span><select id="heat-model">'+
 heaterMethods.slice(1).map(([key,label])=>'<option value="'+key+'">'+label+'</option>').join('')+'</select></label>'+
 '<fieldset><legend class="bench-hidden">Temperature sensor</legend><button type="button" data-probe="0" aria-pressed="false">Sensor 1</button><button type="button" data-probe="1" aria-pressed="true">Sensor 2</button></fieldset></div>'+
 '<figure style="margin:0"><div id="heat-chart"></div><figcaption class="small" id="heat-summary" aria-live="polite"></figcaption></figure>'+
 '<p>Each point averages ten seconds of predicted minus measured temperature. The last interval has nine readings. Positive values mean the forecast was too hot. The table uses all 599 scored seconds per sensor.</p>'+
 details('Model and validation',
 '<p>We fitted the two-heater balance to <code>initial_models.csv</code>. The model includes electrical heating, exchange between the heaters, radiation to the surroundings and a first-order sensor lag. The extra term adds 0.190 W/(m² K) to the fitted transfer coefficient for every 40 K above ambient. This slope came from the training record.</p>'+
 '<p>We tested on <code>validation.csv</code> using only the first sensor pair and the heater inputs. We held each input for one second and advanced both heaters and sensors with a fourth-order Runge–Kutta step. We used the same integrator for the coefficients reported by the authors. A separate linear model used lagged heater inputs.</p>'+
 '<p>We chose between constant and variable heat loss using three training prefixes of 320, 400 and 520 samples. The variable model needed to reduce the worst remaining error by more than 2%. The two models were nearly tied, so we kept the constant model as primary.</p>'+
 '<p>LeanCore on H100 reproduced all three energy-model forecasts to within 2.2 × 10<sup>−14</sup> K. One validation run cannot establish whether the small difference came from convection, sensor behavior or another unmeasured effect.</p>')+
 '<h3>Data and software</h3><p class="small"><a href="https://doi.org/10.1016/j.compchemeng.2020.106736">Park et al., Benchmark temperature microcontroller for process dynamics and control (2020)</a>. The <a href="https://github.com/APMonitor/arduino/blob/f36e65a70dd7122d1829883899e40e56bf6c4279/CACE_2020_source.zip">source archive</a> contains the measurements and equations in <code>1_Model/2_Heaters</code>. We defined the scoring rule above.</p>'+
 '<div class="action-links"><a href="#benchmarks">All public benchmarks ↗</a><a href="#checks">Internal formula checks ↗</a></div></div>';
}
function wireHeat(){
 const root=document.getElementById('heater-results');
 const menu=root.querySelector('#heat-model'), where=root.querySelector('#heat-chart');
 const buttons=root.querySelectorAll('[data-probe]');
 let sensor=1;
 function draw(){
  const key=menu.value;
  const label=heaterMethods.find(m=>m[0]===key)[1];
  const wide=where.clientWidth>520;
  const w=wide?640:348,h=wide?196:174;
  const x=s=>38+(w-58)*s/600,y=k=>22+(h-56)*(.5-k/8);
  const path=(list,ink,dash)=>'<polyline stroke="'+ink+'" fill="none" stroke-width="2.1" stroke-linejoin="round" stroke-dasharray="'+dash+'" points="'+list.map((v,i)=>x(i===59?595:5.5+10*i).toFixed(2)+','+y(v).toFixed(2)).join(' ')+'"/>';
  const text=(a,b,label,anchor='end')=>'<text x="'+a+'" y="'+b+'" text-anchor="'+anchor+'" font-size="12" fill="currentColor">'+label+'</text>';
  const series=heat.learned.trace[sensor],control=heat[key].trace[sensor];
  where.innerHTML='<svg viewBox="0 0 '+w+' '+h+'" style="display:block;width:100%" role="img" aria-label="Signed error in kelvin on sensor '+(sensor+1)+' over the validation run">'+
    [-4,-2,0,2,4].map(k=>'<path d="M38 '+y(k)+'H'+(w-20)+'" stroke="currentColor" opacity="'+(k===0 ? .6 : .16)+'"/>'+text(31,y(k)+4,k>0?'+'+k:k)).join('')+
    [0,150,300,450,600].map(s=>text(x(s),h-12,s===600?'600 s':s,'middle')).join('')+text(5,14,'K','start')+
    path(control,'currentColor','5 4')+path(series,'var(--accent)','none')+'</svg>';
  root.querySelector('#heat-summary').innerHTML='<b style="color:var(--accent)">Variable heat loss</b> · '+heat.learned.per_sensor_K[sensor].toFixed(3)+' K RMSE. Dashed line · '+label+' · '+heat[key].per_sensor_K[sensor].toFixed(3)+' K RMSE.';
 }
 menu.addEventListener('change',draw);
 buttons.forEach(b=>b.addEventListener('click',()=>{
  sensor=Number(b.dataset.probe);
  buttons.forEach(el=>el.setAttribute('aria-pressed',String(el===b)));
  draw();
 }));
 draw();
}
const motorMethods=[
 ['refined','Directional drag'],['source_coefficients','Fixed coefficients'],['tied','Symmetric drag'],
 ['independent','Directional start'],['single','One transition'],['smooth','Smooth friction'],
 ['impulse','Impulse · directional'],['shared','Impulse · symmetric'],['one_knee','Impulse · one transition']
];
function motor(header){
 const row=([key,name])=>{
  const s=emps[key], rms=s.rmse_mm.toFixed(2);
  return [name,key==='refined'?'<b>'+rms+'</b>':rms,s.mae_mm.toFixed(2),s.peak_mm.toFixed(2)];
 };
 return header('Public benchmarks','Motor friction','EMPS · Motor position','Can a motor model follow a new sequence of pulses after its position sensor goes silent?')+
 '<div class="science" id="motor-results">'+links('emps')+
 '<p class="small"><a href="https://www.nonlinearbenchmark.org/benchmarks/emps">Original experiment ↗</a> &nbsp; · &nbsp; <a href="static/docs/emps-scores.csv" download>Scores ↓</a> &nbsp; · &nbsp; <a href="static/docs/emps-predictions.csv" download>Predictions ↓</a></p>'+
 '<p>We gave each model the first 20 positions and the drive signal. The model we chose before testing reduced the root mean square error by <b>44.5%</b> over the next 24,821 positions, from 9.61 to 5.33 mm. A simpler model with the same friction in both directions reached 4.70 mm.</p>'+
 '<h3>Where does the motor drift?</h3>'+
 '<div class="bench-controls"><label><span class="bench-hidden">Compare directional drag with</span><select id="motor-model">'+
 motorMethods.slice(1).map(([key,label])=>'<option value="'+key+'">'+label+'</option>').join('')+'</select></label></div>'+
 '<figure style="margin:0"><div id="motor-chart"></div><figcaption class="small" id="motor-summary" aria-live="polite"></figcaption></figure>'+
 '<p>Each point averages predicted minus measured position over 250 ms. The final window spans 71 ms. A positive error means the model placed the carriage too far along the positive axis.</p>'+
 table('Table 1. Errors in millimetres at every scored millisecond. Bold marks the preselected model. Peak is the largest absolute error.',
 ['Friction model','RMSE','MAE','Peak'],motorMethods.map(row),'overview')+
 '<p>For context, a <a href="https://pure.tue.nl/ws/portalfiles/portal/342768133/1-s2.0-S2405896324013545-main.pdf#page=6">published comparison</a> reports 5.17 mm for polynomial NARX and 4.61 mm for CT-SUBNET (Tables 3 and 4). Both figures come from other studies.</p>'+
 details('How we fitted and tested the models',
 '<p>We fitted drag as a piecewise linear function of speed on <code>DATA_EMPS.mat</code>. The slope stays nonnegative. At each millisecond we apply the drive force, solve for velocity with friction and advance the carriage. Inverting the segments in advance lets LeanCore run this implicit step without a root search.</p>'+
 '<p>The impulse models fit changes in momentum over short windows. We refined four models by reducing position errors across entire trajectories. Directional drag starts from a symmetric fit and then allows the two directions to differ. Directional start fits the two sides separately from the beginning. We also tested symmetric drag and a simpler curve with one transition on each side.</p>'+
 '<p>We selected directional drag using the worst remaining error after fitting 10,000, 15,000 or 20,000 training samples. These intervals overlap. We then fitted the full training record and froze the models. We used the <a href="https://github.com/MaartenSchoukens/nonlinear_benchmarks/blob/f9fb3883086870a27b31917ccde1f78c95d53cb2/submission_examples/EMPS.py">EMPS scoring protocol</a> on <code>DATA_EMPS_PULSES.mat</code>. Each prediction uses the recorded drive signal scaled by the training calibration. No later measurement corrects the forecast.</p>'+
 '<p>The fixed control uses the authors’ coefficients in our open-loop integrator. Their example uses feedback. Our seven piecewise linear models agreed with CPU forecasts within 1.8 × 10<sup>−14</sup> m on an H100. That checks the implementation. A single pulse experiment cannot establish a unique mechanism for friction.</p>')+
 '<h3>Data and software</h3><p class="small">A. Janot, M. Gautier and M. Brunot, <a href="https://www.nonlinearbenchmark.org/benchmarks/emps">Electro-Mechanical Positioning System</a> (2019). The prediction file uses zero-based sample indices and metres.</p>'+
 '<div class="action-links"><a href="#benchmarks">All public benchmarks ↗</a><a href="#checks">Internal formula checks ↗</a></div></div>';
}
function wireMotor(){
 const root=document.getElementById('motor-results');
 const menu=root.querySelector('#motor-model'), where=root.querySelector('#motor-chart');
 function draw(){
  const key=menu.value;
  const label=motorMethods.find(m=>m[0]===key)[1];
  const wide=where.clientWidth>520;
  const w=wide?640:348,h=wide?206:180;
  const x=s=>38+(w-60)*s/25, y=k=>22+(h-56)*(.5-k/60);
  const path=(list,ink,dash)=>'<polyline stroke="'+ink+'" fill="none" stroke-width="2.1" stroke-linejoin="round" stroke-dasharray="'+dash+'" points="'+list.map((v,i)=>x(i===99?24.805:.1445+.25*i).toFixed(2)+','+y(v).toFixed(2)).join(' ')+'"/>';
  const text=(a,b,label,anchor='end')=>'<text x="'+a+'" y="'+b+'" text-anchor="'+anchor+'" font-size="12" fill="currentColor">'+label+'</text>';
  where.innerHTML='<svg viewBox="0 0 '+w+' '+h+'" style="display:block;width:100%" role="img" aria-label="Signed motor position errors in millimetres over the pulse experiment">'+
    [-30,-15,0,15,30].map(k=>'<path d="M38 '+y(k)+'H'+(w-22)+'" stroke="currentColor" opacity="'+(k===0 ? .6 : .16)+'"/>'+text(31,y(k)+4,k>0?'+'+k:k)).join('')+
    [0,5,10,15,20,25].map(s=>text(x(s),h-12,s===25?'25 s':s,'middle')).join('')+text(5,14,'mm','start')+
    path(emps[key].trace,'currentColor','5 4')+path(emps.refined.trace,'var(--accent)','none')+'</svg>';
  root.querySelector('#motor-summary').innerHTML='<b style="color:var(--accent)">Directional drag</b> · '+fmt(emps.refined.rmse_mm)+' mm RMSE. Dashed line · '+label+' · '+fmt(emps[key].rmse_mm)+' mm RMSE.';
 }
 menu.addEventListener('change',draw);
 draw();
}
export function reportPage(header,slug){
 if(slug==='emps')return motor(header);
 if(slug==='heat')return heating(header);
 if(slug==='steels')return materials(header);
 if(slug==='s66')return molecules((...args)=>header(...args)+links('s66'));
 return overview(header);
}
export function wireReports(slug){if(slug==='emps')wireMotor();if(slug==='heat')wireHeat();if(slug==='s66')wirePublished();}
