import {esc} from './shared.js';
import {table} from './benchmarks.js?v=public2';

// Each entry links to a published study with its own data, controls and limits.
const studies = [
  ['solar','Energy','Solar module power','400 scans over four days','Using a measured reference shape reduced the average error from 21.40 to 5.61 W. The correction hurt on one day.'],
  ['liquid','Molecular physics','Liquid argon','Neutron scattering at a 5.14 Å cutoff','The simulation gave 12.04 neighbours per atom against 11.97 from scattering. A count alone misses the shape of the distribution.'],
  ['granite','Materials','Waves in granite','Four later loading sweeps','Reusing the latest readings cut the P-wave MAE from 77.9 to 41.0 m/s and the S-wave MAE from 20.7 to 10.9 m/s.'],
  ['pushing','Robotics','Planar pushing','500 held-out endpoints per surface','A circle targeting 90% coverage enclosed 3 of 500 endpoints on ABS and 479 on Delrin.'],
  ['wetting','Fluids','Water on tilted paper','Three inclined sheets','The downhill spreading exponent exceeded the uphill exponent on all three sheets. The exponent alone does not give the speed.'],
  ['freezing','Thermal physics','Ice growth','64 late comparisons','A conduction model overpredicted ice in every comparison, even with the recorded plate temperatures.'],
  ['sapphire','Thermal physics','Energy in sapphire','Six temperatures for fitting and five for testing','Interpolation between neighbours reduced the mean error from 3,271 to 74 J/mol.'],
  ['chrysoberyl','Thermal physics','Heat capacity of chrysoberyl','Fit to the 16 coldest readings','A power law was closest at 45–80 K. The full Debye model did better above 150 K.'],
  ['monel','Thermal physics','Thermal expansion of Monel','Five readings above 400 °C on one rod','A curve fitted to six cooler readings reduced MAE from 848.8 to 22.1 ppm against a generic coefficient.'],
  ['transfer','Thermal physics','Expansion across rods','Hot-rolled to annealed Monel','The quadratic fit gave 38.7 ppm MAE on first heating and 31.4 ppm on reheating.'],
  ['acoustic','Acoustics','Sound absorption','Humidity from 40% to 100%','At 100% humidity, 69 of 108 band averages fell inside the pooled margin.'],
  ['wires','Electrical physics','Wire resistivity','Align at 273 K and predict at 195 K','The correction helped copper and hurt aluminum.'],
  ['dielectric','Electrical physics','Dielectric response','Eight held sweeps','Copying the first sweep at matching frequencies beat the fitted Debye model on all eight sweeps.'],
  ['impact','Mechanics','Ball rebound','Nine balls at the 25 m/s setting','The 20 m/s mean beat a line fitted to slower impacts for eight of nine balls.'],
  ['rocking','Mechanics','Rocking blocks','Six smaller blocks','A larger block’s first swing beat the ideal pivot for the first 0.5 s. Predicting zero rotation worked best later.'],
  ['lead','Mechanics','Pencil fracture','Five shorter spans of 0.5 mm lead','The bending model missed by 0.270 N on average, compared with 0.894 N for a constant.'],
  ['abrasion','Mechanics','Impact abrasion','Two drop heights with equal weight','A quadratic model reduced MAE from 0.0751 to 0.0645 mm³ per collision.'],
  ['steel','Materials','Residual steel indentation','Five original scans and three test loads','The line through zero missed by 1.95 µm on average at the three test loads.'],
  ['stiffness','Materials','Hot steel stiffness','18 stainless steel specimens','A linear temperature trend gave lower MAE than a constant on every specimen.'],
  ['bendingmodes','Materials','Alloy resonance','Transfer to new bars at 800 °C','All eight IN718 predictions for new bars missed the one-point tolerance.'],
  ['ceramics','Materials','Ceramic strength','Hold out one of eight laboratories','Direct counting gave the smallest average absolute gap across laboratories.'],
  ['elastomer','Materials','Stress relaxation','Ten traces after the first 30 minutes','A two-term model beat the last reading on only three traces. Its MAE was 1.0593 versus 0.9785 percentage points.'],
  ['memory','Materials','Silicone compression','Three unaged traces','A smooth relaxation spectrum gave 0.138 percentage points of average absolute error, compared with 1.647 for the last reading.'],
  ['spectra','Materials','Polymer response','12 tensile curves at 29–37 °C','Six modes beat one on every curve. Interpolation did better still.'],
  ['retention','Fluids','Soil water retention','1,390 readings','The Brooks–Corey lower limit exceeded 1,147 readings by more than 0.03 cm³/cm³.'],
  ['rheology','Fluids','Stress on the return sweep','1,479 readings at decreasing shear rates','Reusing the ascending curve gave the lowest MAE. The ranking depends on the first reading after reversal.'],
  ['viscosity','Fluids','Glycerol and water','100 published mixture readings','The published equation and table give opposite signs for viscosity deviation in every case.']
];

export const studyCount = studies.length;

export function measurements(overview=true){
  const fields = [...new Set(studies.map(row=>row[1]))].sort();
  return `<section class="measured" id="measured">
    ${overview?'<h3>Tests against measurements</h3>':''}
    <p>Explore ${studyCount} studies by subject or observable. Each link opens the measurements, comparison method and limitations. Several studies share data. Scores across studies use different units and test conditions.</p>
    <div class="measurement-filters">
      <label>Search studies<input type="search" placeholder="Try argon, steel or humidity"></label>
      <label>Subject<select><option value="">All subjects</option>${fields.map(f=>'<option>'+esc(f)+'</option>').join('')}</select></label>
      <output aria-live="polite"></output>
    </div>
    ${table('MAE means mean absolute error.',['Study','Test conditions','Result'],studies.map(([id,field,name,test,result])=>[
      '<a href="'+id+'.html">'+esc(name)+' ↗</a><small>'+esc(field)+'</small>',esc(test),esc(result)
    ]),'study-table')}
    <p class="no-studies" hidden>No matches. Try a shorter term or choose all subjects.</p>
  </section>`;
}

export function wireMeasurements(){
  const section=document.getElementById('measured');
  if(!section)return;
  const input=section.querySelector('input'), select=section.querySelector('select');
  const rows=section.querySelectorAll('tbody tr');
  function filter(){
    const terms=input.value.trim().toLowerCase().split(/\s+/);
    let count=0;
    rows.forEach((row,i)=>{
      const [,field,...values]=studies[i];
      const text=[field,...values].join(' ').toLowerCase();
      row.hidden=!!(select.value && field!==select.value) || !terms.every(t=>text.includes(t));
      if(!row.hidden)count++;
    });
    section.querySelector('output').textContent=count+' of '+studyCount+' studies';
    section.querySelector('.no-studies').hidden=count>0;
  }
  input.addEventListener('input',filter);
  select.addEventListener('change',filter);
  filter();
}
