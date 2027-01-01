import {measurements,studyCount,wireMeasurements} from './measurements.js?v=1';
import {comparisons as compare} from './head-to-head.js?v=public7';
import {emps} from './emps-data.js?v=public5';
import {heat} from './heat-data.js?v=public4';
import {scores,seconds,exportError} from './steel-data.js?v=public3';
import {table} from './benchmarks.js?v=public2';
import {details} from './shared.js';
import {published as molecules,wirePublished,molpro} from './s66.js?v=modules1';

import {nonlinear,wireNonlinear} from './nonlinear.js?v=systems1';

const links=key=>'<nav class="action-links" aria-label="Public benchmark datasets">'+
 [['','Overview'],['measurements','Measurements ('+studyCount+')'],['s66','S66'],['water','Water clusters'],['steels','Matbench steels'],['heat','TCLab'],['emps','EMPS'],['circuit','Circuit'],['tanks','Tanks']].map(([id,label])=>
  id===key?'<strong aria-current="page">'+label+'</strong>':'<a href="#benchmarks'+(id?'/'+id:'')+'">'+label+'</a>').join('')+'</nav>';
const lead='https://github.com/materialsproject/matbench/blob/102cff4f2765abf6222348b98e65f65957b6e77e/docs/Leaderboards%20Per-Task/matbench_v0.1_matbench_steels/index.html#L2510-L2530';
const ds3m='https://arxiv.org/pdf/2611.25274#page=7';
const methods=[['extra_trees','Extra Trees'],['blend','Ensemble'],['relu','Neural map'],['ridge','Ridge regression'],['median','Training median']];
const fmt=n=>n.toFixed(2);
function overview(header){
 const {fragment,native}=compare.s66;
 const water=compare.water[5];
 const test=(id,name,subject)=>'<a href="#benchmarks/'+id+'">'+name+' ↗<small>['+subject+']</small></a>';
 const result=(value,method,mark='')=>'<span class="score">'+value+'</span><small>('+method+')'+mark+'</small>';
 return header('Public benchmarks','Overview','LeanSim and baselines','Compare solver time and prediction error, or explore '+studyCount+' studies that test models against measurements.')+
 '<div class="science" id="public-index">'+links('')+
 table('Table 1. Lower is better. Each baseline uses the method shown. An asterisk marks a result chosen after seeing the test errors.',
 ['Benchmark [subject]','LeanSim','Baseline'],
 [[test('s66','S66 · total time','Quantum chemistry'),result(fragment.total.toFixed(1)+' s','Fragment guess'),result(native.total.toFixed(1)+' s','GPU4PySCF')],
 [test('water','128 waters · median time','Electronic structure'),result(water.lean.toFixed(3)+' s','Monomer guess'),result(water.stock.toFixed(3)+' s','GPU4PySCF')],
 [test('s66','S66 · MAE','Quantum chemistry'),result(fragment.mae.toFixed(3)+' kcal/mol','ωB97M-V / QZVP'),result('0.012 kcal/mol','PNO-LCCSD(T*)-F12','<sup>1</sup>')],
 [test('steels','Matbench steels · MAE','Materials science'),result(fmt(scores.extra_trees.mean_fold_mae)+' MPa','Extra Trees','*'),result('75.3841 MPa','TabPFN-MatSelect-HYD','<sup>2</sup>')],
 [test('heat','TCLab · RMSE','Heat transfer'),result(heat.learned.rmse_K.toFixed(3)+' K','Variable heat loss','*'),result(heat.published.rmse_K.toFixed(3)+' K','Park et al.')],
 [test('emps','EMPS · RMSE','Motor friction'),result(fmt(emps.tied.rmse_mm)+' mm','Symmetric drag','*'),result('1.8 mm','DS3M','<sup>3</sup>')],
 [test('circuit','Wiener–Hammerstein · RMSE','Circuit dynamics'),result('8.40449 mV','Nonlinear filter'),result('1.52 mV','OLSTM','<sup>4</sup>')],
 [test('tanks','Cascaded tanks · RMSE','Fluid dynamics'),result('0.732078 V','Cascade'),result('0.427 V','OLSTM','<sup>4</sup>')]],'overview scorecard')+
 '<div class="score-notes small">'+
 '<p><strong>Local comparisons.</strong> Both timing tests use GPU4PySCF on H100 with different starting densities. S66 sums 198 solves. The water median covers eight pairs. We reran the Park equations on the same heater inputs and scored both sensors together.</p>'+
 '<p><strong>* Model selection.</strong> These are the lowest errors in the linked runs. Before testing we chose the steel ensemble ('+fmt(scores.blend.mean_fold_mae)+' MPa), constant heat loss ('+heat.constant.rmse_K.toFixed(3)+' K) and directional drag ('+fmt(emps.refined.rmse_mm)+' mm).</p>'+
 '<p><strong>Published comparisons.</strong> <sup>1</sup> <a href="'+molpro+'">S66, Table V</a> uses a different method on the same 14k-GOLD reference set. <sup>3</sup> The <a href="'+ds3m+'">DS3M paper, Tables 2 and 4</a>, reports a 20-sample history. <sup>4</sup> <a href="https://doi.org/10.1017/dce.2026.10067">Schoukens et al., Table 6</a>, report validation-selected OLSTM results. We did not rerun these published models. The circuit and tank pages compare LeanSim with controls on the same records.</p>'+
 '<p><strong>Leaderboard.</strong> <sup>2</sup> TabPFN-MatSelect-HYD ranks first in the linked <a href="'+lead+'">Matbench v0.1 steel task snapshot</a>. We have made no leaderboard submission.</p>'+
 '<p>MAE is mean absolute error. RMSE is root mean square error. <a href="#checks">Formula checks ↗</a> cover 36 separate teaching examples.</p></div>'+measurements()+'</div>';
}
function waterClusters(header){
 const rows=compare.water;
 const seconds=s=>s.toFixed(3);
 const recipes=rows.map(r=>({r2scan:'r²SCAN','wb97m-v':'ωB97M-V',b3lyp:'B3LYP'})[r.xc]+' / '+r.basis_set.split('-')[1].toUpperCase());
 const tag=r=>r.n===64?(r.basis===1536?'64a':'64b'):r.n;
 const total=rows.reduce((s,r)=>s+r.pairs,0);
 const last=rows.at(-1);
 const drop=100*(1-last.lean/last.stock);
 const github='https://github.com/guoqing-chem/adaqc/tree/19696eda43b4c6470e592467a3d70aefadc31012';
 const wins=rows.reduce((s,r)=>s+r.faster,0);
 const gap=Math.max(...rows.map(r=>r.gap));
 return header('Public benchmarks','Electronic structure','Water clusters','Can the electron density of a single water molecule help solve an entire cluster?')+
 '<div class="science" id="water-results">'+links('water')+
 '<p>LeanSim finished first in <b>'+wins+' of '+total+'</b> paired runs with GPU4PySCF. For 128 waters, the median time fell from '+seconds(last.stock)+' to '+seconds(last.lean)+' seconds, a <b>'+drop.toFixed(1)+'% reduction</b>.</p>'+
 '<p class="small"><a href="'+github+'/tasks">AdaQC geometries ↗</a> &nbsp; · &nbsp; <a href="static/docs/water-pairs.csv?v=public7" download="water-pairs.csv">All 48 pairs ↓</a> &nbsp; · &nbsp; <a href="static/docs/water-protocol.csv" download>Separate package runs ↓</a></p>'+
 table('Table 1. Median wall time in seconds on H100. Each case has eight pairs. Wins count shorter LeanSim times. Cases 64a and 64b use the same geometry with different bases.',
 ['Waters','LeanSim','GPU4PySCF','Wins'],rows.map(r=>[tag(r),'<b>'+seconds(r.lean)+'</b>',seconds(r.stock),r.faster+' / 8']),'overview')+
 '<h3>One molecule as a starting point</h3>'+
 '<p>LeanSim solves one water molecule. LeapCore rotates its electron density into the frame of each neighbour and combines the copies. GPU4PySCF then solves the full cluster to convergence. The standard path starts with the solver’s default guess.</p>'+
 table('Table 2. All basis sets belong to the def2 family. The final column gives full-cluster iterations in the standard and LeanSim runs. The one-molecule solve adds its own iterations.',
 ['Waters','Method','Functions','Cycles'],rows.map((r,i)=>[tag(r),recipes[i],r.basis.toLocaleString('en-US'),r.nc+' → <b>'+r.lc+'</b>']),'overview')+
 '<p>LeanSim saved at least one cluster iteration in every pair. The initial density costs seven or eight single-molecule iterations. At 32 waters the median saving was only '+Math.round((rows[1].stock-rows[1].lean)*1000)+' ms. The largest difference in final energy was '+(gap*1e10).toFixed(2)+' × 10⁻¹⁰ hartree. This measures agreement between calculations. Physical accuracy requires a separate reference.</p>'+
 '<h3>Timing protocol</h3>'+
 '<p>We timed both paths with PySCF 2.15.1 and GPU4PySCF 1.9.3. Each run warmed both paths and alternated the order of four pairs. The second run started in reverse order. LeanSim finished sooner in 23 of 24 pairs when it ran first and 20 of 24 when it ran second. The synchronized timer includes the single-molecule solve and rotation. Both paths requested a level 3 integration grid and an SCF energy tolerance of 10⁻⁹ hartree.</p>'+
 table('Table 3. Separate runs with the AdaQC 1.0 package on the first three cases. Each row gives one steady time per path in seconds. This clock has a different scope from Table 1.',
 ['Waters','AdaQC','Stock path'],rows.slice(0,3).map(r=>[tag(r),seconds(r.aq),seconds(r.baseline)]),'overview')+
 '<p class="small">We ran the package on H100. Its reported time and the outer call time, including setup and warm-up, appear separately in the CSV. The <a href="'+github+'/output/benchmark/A100">authors’ A100 measurements ↗</a> used another device. The timings above do not establish a LeanSim speedup over AdaQC.</p>'+
 '<p class="small">We credit <a href="'+github+'">AdaQC</a> for the benchmark, <a href="https://pyscf.org/">PySCF</a> and <a href="https://github.com/pyscf/gpu4pyscf">GPU4PySCF</a> for the electronic structure calculation. LeanSim supplies the density transfer and the paired timing procedure.</p></div>';
}
function materials(header){
 const rows=methods.map(([id,name])=>{
   const r=scores[id];
   return [name,(id==='extra_trees'?'<b>'+fmt(r.mean_fold_mae)+'</b>':fmt(r.mean_fold_mae)),fmt(r.mean_fold_rmse),fmt(r.largest)];
 });
 return header('Public benchmarks','Materials science','Matbench · Steel strength','How closely can a model predict the stress at which a steel starts to deform permanently, given only its composition?')+
 '<div class="science" id="steel-results">'+links('steels')+
 '<p class="small"><a href="https://github.com/materialsproject/matbench/tree/102cff4f2765abf6222348b98e65f65957b6e77e/matbench">Official splits ↗</a> &nbsp; · &nbsp; <a href="static/docs/steel-folds.csv" download>Fold scores ↓</a> &nbsp; · &nbsp; <a href="static/docs/steel-predictions.csv" download>Predictions ↓</a> &nbsp; · &nbsp; <a href="static/docs/steel-models.csv" download>Additional models ↓</a></p>'+
 table('Table 1. Five official folds, 312 experimental yield strengths. Errors in MPa. MAE and RMSE are means across folds. Largest is the maximum error on any alloy.',
 ['Method','MAE','RMSE','Largest'],rows,'overview')+
 '<p>Extra Trees had the lowest error among our runs. The preselected ensemble averaged 82.87 MPa. TabPFN-MatSelect-HYD leads the linked <a href="'+lead+'">Matbench v0.1 steel task leaderboard</a> at 75.3841 MPa, 4.15 MPa below Extra Trees. We use the published score.</p>'+
 '<h3>Where did the models struggle?</h3>'+
 table('Table 2. Mean absolute error by test fold, in MPa. Each alloy is tested once.',
 ['Fold','Alloys','Extra Trees','Ensemble','Neural map'],
 scores.blend.folds.map((f,i)=>[String(i),String(f.n),...methods.slice(0,3).map(([k])=>fmt(scores[k].folds[i].mae))]))+
 '<p>Composition leaves out heat treatment and grain size. A yield estimate can set the stress limit in a simple plasticity model. The data do not test the full stress–strain curve, unloading or fatigue.</p>'+
 '<h3>What did we verify?</h3>'+
 '<p>We fitted the neural map separately on each training fold. For all 312 withheld inputs, the KernelIR graph on CPU and direct evaluation agreed within '+exportError.toExponential(2).replace('e-',' × 10<sup>−')+'</sup> MPa. This numerical agreement coexists with a prediction error of 115.85 MPa against measurements.</p>'+
 '<p>For a separate uniaxial model, Lean checks that the returned stress stays within the yield limit, leaves elastic inputs unchanged and gives nonnegative plastic work for a positive elastic modulus. These statements hold for the stated return rule over real numbers. The strength model can still mispredict the yield point.</p>'+
 '<p>The H100 neural predictions matched the direct evaluator within 2.73 × 10<sup>−12</sup> MPa. We also froze each forest for inference. It reproduced all 312 Extra Trees predictions exactly. LeapCore reused each predicted strength over 96 loading steps. The point calculation matched the reference, and the computed ranges included both endpoints at each step. The ranges were up to 5 MPa wider than necessary. This checks an idealized stress update.</p>'+
 details('Data, training and timing',
 '<p>We used Matbench v0.1, task <code>matbench_steels</code>. The features are 14 elemental fractions. The official test folds contain 63, 63, 62, 62 and 62 alloys. Each fold received its own fit. Independent decimal arithmetic reproduced the mean absolute errors.</p>'+
 '<p>Extra Trees used 400 trees and seed 924. We also fitted a ridge regressor and a 384-unit ReLU map with fixed random projections and a ridge readout. We chose ensemble weights on four inner training folds. Its candidates included the controls and two types of kernel regression on three concentration scales. The public test targets played no role in fitting.</p>'+
 '<p>The LeanSim forest uses scikit-learn for fitting and LeapCore for prediction. Across all five test folds, prediction took 38.84 ms in LeapCore and 64.72 ms in scikit-learn. Both used one CPU thread. Each value is the median of 30 in-memory passes after six warm-ups. We alternated call order and excluded fitting and export.</p>'+
 '<p>In a follow-up with eight additional predictors, the blend fitted on inner folds averaged 80.38 MPa. Selecting a single predictor on the inner folds chose Extra Trees five times. The blend did not improve on it.</p>'+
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
 '<p>Prediction took 4.46 ms for variable heat loss and 4.37 ms for the published coefficients across 599 steps. These are one-thread CPU medians of 30 passes after six warm-ups, excluding fitting. The 0.014 K advantage over the published coefficients changes sign when one block of measurements is left out of the score. The variable model still improves on the fitted constant.</p>'+
 '<p>We chose between constant and variable heat loss using three training prefixes of 320, 400 and 520 samples. The variable model needed to reduce the worst remaining error by more than 2%. The two models were nearly tied, so we kept the constant model as primary.</p>'+
 '<p>LeapCore on H100 reproduced all three energy-model forecasts to within 2.2 × 10<sup>−14</sup> K. One validation run cannot establish whether the small difference came from convection, sensor behavior or another unmeasured effect.</p>')+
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
 '<p>Roschkowski and Gernandt report <a href="'+ds3m+'">1.8 mm for DS3M</a> on EMPS. Table 2 gives a history length of 20 samples and Table 4 gives the RMSE. We could not verify identical scoring windows. The <a href="https://doi.org/10.1017/dce.2026.10067">public benchmark study, Table 6</a>, reports 2.65 mm for polynomial NARX and 5.20 mm for a linear state-space model. These are the authors’ results. We did not rerun their models.</p>'+
 '<p>The symmetric model took 7.16 ms for all 24,821 predictions, compared with 7.34 ms for fixed coefficients using the same input representation. Both are one-thread CPU medians of 30 runs after six warm-ups, excluding fitting. Changing only the input representation increased the latter time to 16.20 ms.</p>'+
 details('How we fitted and tested the models',
 '<p>We fitted drag as a piecewise linear function of speed on <code>DATA_EMPS.mat</code>. The slope stays nonnegative. At each millisecond we apply the drive force, solve for velocity with friction and advance the carriage. Inverting the segments in advance lets LeapCore run this implicit step without a root search.</p>'+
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
 if(slug==='measurements')return header('Public benchmarks','Measurements','Tests against measurements','Find a physical prediction and check where it holds.')+'<div class="science">'+links(slug)+measurements(false)+'</div>';
 if(slug==='circuit'||slug==='tanks')return nonlinear((...args)=>header(...args)+links(slug),slug);
 if(slug==='emps')return motor(header);
 if(slug==='heat')return heating(header);
 if(slug==='steels')return materials(header);
 if(slug==='water')return waterClusters(header);
 if(slug==='s66')return molecules((...args)=>header(...args)+links('s66'));
 return overview(header);
}
export function wireReports(slug){wireMeasurements();if(slug==='circuit'||slug==='tanks')wireNonlinear(slug);if(slug==='emps')wireMotor();if(slug==='heat')wireHeat();if(slug==='s66')wirePublished();}
