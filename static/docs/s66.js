import {esc,details} from './shared.js';
import {facts} from './s66-data.js?v=public2';
import {table} from './benchmarks.js?v=public2';
export const molpro='https://www.molpro.net/resources/Molpro-2026.pdf#page=15';
const targets='https://github.com/grimme-lab/GMTKN55/blob/ccabc16c8c4677fc60c19870ae96ac25405844a2/REFERENCE_UPDATES.md';

const captions={
  all:'All 66 pairs. Mean absolute error (MAE), root mean square error (RMSE) and largest absolute error in kcal/mol. Lower is better.',
  'H-bonds':'Hydrogen bonds · 23 pairs. Absolute errors in kcal/mol.',
  dispersion:'Dispersion · 23 pairs. Absolute errors in kcal/mol.',
  others:'Mixed interactions · 20 pairs. Absolute errors in kcal/mol.'
};
const value=n=>n.toFixed(3);
const seconds=n=>n.toFixed(1);
const members=['ωB97M-V · QZVP','ωB97M-V','r²SCAN-D4','B3LYP-D4','PBE-D4','GFN2-xTB','GFN1-xTB'];
const label=t=>'<span>'+esc(t.label)+'</span>';
const mainTable=(scope,expanded)=>{
  const selected=facts.metrics.filter(t=>expanded||members.includes(t.label)).map(t=>({...t,...(scope==='all'?{}:t.groups[scope])})).sort((a,b)=>a.mae-b.mae);
  return table('Table 1. '+captions[scope],
    ['Method','MAE','RMSE','Largest','Pair ID'],
    selected.map((t,i)=>[label(t),i?value(t.mae):'<b>'+value(t.mae)+'</b>',value(t.rmse),value(t.maximum),String(t.worst_id).padStart(2,'0')]),'overview');
};
const timingTable=onlyDimer=>{
  const times=facts.times.map(t=>({label:t.label,base:onlyDimer?t.baseD:t.base,lean:onlyDimer?t.leanD:t.lean}));
  const caption=onlyDimer?'Dimer only, assuming the two isolated densities are already available.':'Both isolated molecules and the dimer. Shared monomer time counts on each side.';
  return table('Table 2. '+caption+' Summed solver time on H100 GPUs in seconds.',
    ['Functional','GPU4PySCF','LeanSim','Speedup'],
    times.map(t=>[label(t),seconds(t.base),seconds(t.lean),(t.base/t.lean).toFixed(2)+'×']));
};
export function published(header){
  const maximum=Math.max(...facts.times.map(t=>t.diff));
  return header('Public benchmarks','Quantum chemistry','S66 · Molecular binding','How much energy does it take to separate a pair of molecules? We tested every pair in the S66 subset of GMTKN55 v2.')+
  '<div class="science s66">'+
  '<p class="small"><a href="https://github.com/grimme-lab/GMTKN55/tree/ccabc16c8c4677fc60c19870ae96ac25405844a2/S66">Original inputs and targets ↗</a> &nbsp; · &nbsp; <a href="static/docs/s66-energies.csv" download>Pair errors ↓</a> &nbsp; · &nbsp; <a href="static/docs/s66-times.csv" download>Solver timings ↓</a></p>'+
  '<div class="bench-controls"><label><span class="bench-hidden">Interaction class</span><select id="s66-group"><option value="all">All 66 pairs</option><option value="H-bonds">Hydrogen bonds</option><option value="dispersion">Dispersion</option><option value="others">Mixed interactions</option></select></label>'+
  '<fieldset><legend class="bench-hidden">Methods</legend><button type="button" data-expanded="false" aria-pressed="true">Summary</button><button type="button" data-expanded="true" aria-pressed="false">All methods</button></fieldset></div>'+
  '<div id="s66-errors">'+mainTable('all',false)+'</div>'+
  '<p>Increasing the basis from def2-TZVPP to def2-QZVP lowered the mean absolute error of ωB97M-V from 0.360 to 0.140 kcal/mol. With r²SCAN, adding D4 reduced it from 0.923 to 0.392 kcal/mol. Choose All methods to see the uncorrected, D3(BJ) and D4 results side by side.</p>'+
  '<p class="small">The density functional calculations use GPU4PySCF and def2-TZVPP unless marked QZVP. GFN1-xTB and GFN2-xTB are independent tight-binding baselines from tblite. The scores cover S66 only. They are our measurements on the public dataset.</p>'+
  '<h3>How accurate is the full S66 calculation?</h3>'+
  '<p>Across all 66 pairs, ωB97M-V with def2-QZVP gave 0.140 kcal/mol MAE. <a href="'+molpro+'">Werner et al., Table V</a>, report 0.012 kcal/mol for PNO-LCCSD(T*)-F12 with tight/tight+/avqz′ and no counterpoise correction. With that correction the same row gives 0.028 kcal/mol. We did not time the published method.</p>'+
  '<p class="small">The <a href="'+targets+'">GMTKN55 update</a> and Table V both use <a href="https://doi.org/10.1080/00268976.2022.2109526">Nagy et al.’s 14k-GOLD reference</a>. Interaction and dissociation energies have opposite signs. Reversing both signs leaves the absolute error unchanged. These published scores always refer to the full set.</p>'+
  '<h3>Does a better starting density save time?</h3>'+
  '<p>LeanCore aligns the two isolated electron densities and uses them to start the pair calculation. Both paths run the same solver to convergence. At ωB97M-V with def2-QZVP, both reached 0.140 kcal/mol MAE. Across both passes, the largest difference in final pair energies was '+maximum.toExponential(2).replace('e-',' × 10<sup>−')+'</sup> hartree.</p>'+
  '<div class="bench-controls"><fieldset><legend class="bench-hidden">Timing scope</legend><button type="button" data-dimers="false" aria-pressed="true">All 198 solves</button><button type="button" data-dimers="true" aria-pressed="false">66 dimers</button></fieldset></div>'+
  '<div id="s66-speed">'+timingTable(false)+'</div>'+
  '<p class="small">The GPU4PySCF column uses its standard initial guess. The LeanSim column uses the same GPU4PySCF backend with fragment initialization. '+(facts.repeats===2?'Times average two complete passes with opposite run orders.':'This first pass alternates which method runs first over 66 pairs.')+' The sum excludes startup, data loading and the separate D3 and D4 corrections. Parallel jobs can finish in less elapsed time.</p>'+
  details('Scoring and solver settings',
  '<p>We use the published coordinates for A, B and AB without relaxing them. For each pair, the predicted dissociation energy is E(A) + E(B) − E(AB), converted to kcal/mol. Each pair has equal weight. The error CSV uses prediction minus reference. The summary shows D4 for PBE, B3LYP and r²SCAN, the built-in nonlocal correlation for ωB97M-V, and both tight-binding methods.</p>'+
  '<p>Neutral, closed-shell calculations use PySCF 2.15.1, GPU4PySCF 1.9.4, CuPy 14.0.1, density fitting with def2-universal-JKFIT, spherical basis functions, level 3 grids and an SCF energy threshold of 10<sup>−10</sup> hartree. We keep all grid points at initialization. The stopping threshold describes convergence of the iterations. It does not bound the error against published values.</p>'+
  '<p>For the combined calculation, the timer covers solver setup, density initialization, SCF and density readout. Each pair uses a fresh solver. The second path includes the time to rotate and assemble the starting density. The two paths share the isolated-molecule solutions. The first pass supplies the energies in Table 1. We report all 66 pairs, including those where the native guess was faster.</p>'+
  '<p>We use <a href="https://github.com/dftd3/simple-dftd3">simple-dftd3</a> 1.7.0 for D3(BJ) without the three-body term, <a href="https://github.com/dftd4/dftd4">dftd4</a> 4.3.1 with its functional parameters and <a href="https://github.com/tblite/tblite">tblite</a> 0.8.0 with accuracy 0.01. The two tight-binding baselines each use a single CPU thread.</p>')+
  '<h3>Data and software</h3><p class="small"><a href="https://doi.org/10.1021/ct2002946">Řezáč, Riley and Hobza, S66 (2011)</a>. Data from <a href="https://doi.org/10.1039/C7CP04913G">Goerigk et al., GMTKN55 (2017)</a>, revision <a href="https://github.com/grimme-lab/GMTKN55/tree/ccabc16c8c4677fc60c19870ae96ac25405844a2/S66">ccabc16</a>, <a href="https://creativecommons.org/licenses/by/4.0/">CC BY 4.0</a>. We converted the reference table to CSV and added predictions, errors and timings. Calculations use <a href="https://pyscf.org/about.html">PySCF</a> and <a href="https://doi.org/10.1021/acs.jpca.4c05876">GPU4PySCF</a>.</p>'+
  '<div class="action-links"><a href="#checks">Internal formula checks ↗</a><a href="#subjects">Worked subject examples ↗</a></div></div>';
}
export function wirePublished(){
  const root=document.querySelector('#article .s66');
  const group=root.querySelector('#s66-group'),errors=root.querySelector('#s66-errors');
  const draw=()=>{errors.innerHTML=mainTable(group.value,root.querySelector('[data-expanded="true"]').getAttribute('aria-pressed')==='true');};
  group.onchange=draw;
  for(const btn of root.querySelectorAll('button[data-expanded],button[data-dimers]'))btn.onclick=()=>{
    for(const b of btn.parentNode.querySelectorAll('button'))b.setAttribute('aria-pressed',String(b===btn));
    if(btn.dataset.dimers!=null)root.querySelector('#s66-speed').innerHTML=timingTable(btn.dataset.dimers==='true');
    else draw();
  };
}
