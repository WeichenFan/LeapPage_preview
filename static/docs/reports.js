import {scores,seconds,exportError} from './steel-data.js?v=public3';
import {table} from './benchmarks.js?v=public2';
import {details} from './shared.js';
import {published as molecules,wirePublished} from './s66.js?v=public2';

const links=key=>'<nav class="action-links" aria-label="Public benchmark datasets">'+
 [['','Overview'],['s66','S66'],['steels','Matbench steels']].map(([id,label])=>
  id===key?'<strong aria-current="page">'+label+'</strong>':'<a href="#benchmarks'+(id?'/'+id:'')+'">'+label+'</a>').join('')+'</nav>';
const lead='https://github.com/materialsproject/matbench/blob/102cff4f2765abf6222348b98e65f65957b6e77e/docs/Leaderboards%20Per-Task/matbench_v0.1_matbench_steels/index.html';
const methods=[['extra_trees','Extra Trees'],['blend','Ensemble'],['relu','Neural map'],['ridge','Ridge regression'],['median','Training median']];
const fmt=n=>n.toFixed(2);
function overview(header){
 return header('Public benchmarks','Overview','Physics benchmarks','Each row uses the published inputs and scoring rules for one task. The errors have different physical units.')+
 '<div class="science" id="public-index">'+
 table('Table 1. Lowest mean absolute error in our runs on each dataset. Open a row for controls, timings and downloadable predictions.',
 ['Public test','Scope','Method','Error'],
 [['<a href="#benchmarks/s66">S66 ↗</a>','66 molecular pairs','ωB97M-V · QZVP','<b>0.140 kcal/mol</b>'],
 ['<a href="#benchmarks/steels">Matbench steels ↗</a>','312 measured alloys','Extra Trees','<b>'+fmt(scores.extra_trees.mean_fold_mae)+' MPa</b>']],'overview')+
 '<h3>What did LeanCore change?</h3>'+
 '<p><a href="#benchmarks/s66">Molecular binding.</a> Starting the GPU4PySCF calculation from two isolated electron densities cut summed solver time from 475.8 to 434.1 seconds at the larger basis. The choice of basis accounted for the improvement in accuracy.</p>'+
 '<p><a href="#benchmarks/steels">Steel strength.</a> The Extra Trees baseline predicted the onset of plastic deformation more accurately than the preselected ensemble. The neural map ran inside KernelIR. The experiment measures yield strength from composition alone.</p>'+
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
 '<p>For a separate uniaxial model, Lean checks that the returned stress stays within the yield limit, leaves elastic inputs unchanged and gives nonnegative plastic work for a positive elastic modulus. These statements hold for the stated return rule over real numbers. The yield prediction still needs experimental validation.</p>'+
 details('Data, training and timing',
 '<p>We used Matbench v0.1, task <code>matbench_steels</code>. The features are 14 elemental fractions. The official test folds contain 63, 63, 62, 62 and 62 alloys. Each fold received its own fit. Independent decimal arithmetic reproduced the mean absolute errors.</p>'+
 '<p>Extra Trees used 400 trees and seed 924. We also fitted a ridge regressor and a 384-unit ReLU map with fixed random projections and a ridge readout. We chose ensemble weights on four inner training folds. Its candidates included the controls and two types of kernel regression on three concentration scales. The public test targets played no role in fitting.</p>'+
 '<p>The five jobs took '+seconds.toFixed(2)+' CPU wall seconds summed across folds. This includes inner fits, prediction, neural export and its numerical check. Data loading and scoring are excluded. Each job used a single thread with NumPy 2.4.6, SciPy 1.17.1 and scikit-learn 1.7.2.</p>')+
 '<h3>Data and software</h3><p class="small"><a href="https://doi.org/10.1038/s41524-020-00406-3">Dunn et al., Matbench (2020)</a>. Experimental steel data via <a href="https://hackingmaterials.lbl.gov/matminer/dataset_summary.html#matbench-steels">matminer</a>. We used <a href="https://scikit-learn.org/stable/modules/generated/sklearn.ensemble.ExtraTreesRegressor.html">scikit-learn</a> for the tree baseline. The CSV files contain our predictions and aggregate errors.</p>'+
 '<div class="action-links"><a href="#benchmarks">All public benchmarks ↗</a><a href="#checks">Internal formula checks ↗</a></div></div>';
}
export function reportPage(header,slug){
 if(slug==='steels')return materials(header);
 if(slug==='s66')return molecules((...args)=>header(...args)+links('s66'));
 return overview(header);
}
export function wireReports(slug){if(slug==='s66')wirePublished();}
