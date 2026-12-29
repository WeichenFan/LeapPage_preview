import {facts} from './s66-data.js?v=public2';
import {study} from './subject-data.js?v=subjects1';
import {esc,details} from './shared.js';

const percent = x => x===0 ? '0%' : x < 0.00001 ? '<0.001%' : (100*x).toFixed(x<0.01?3:1)+'%';
const number = x => x===0 ? '0' : (x<0.0001 || x>=1e5) ? x.toExponential(2).replace('e-', 'e−') : String(+x.toPrecision(4));
const millis = x => (x/1e6).toFixed(3);
const factor = (a,b) => (a/b).toFixed(1)+'×';
export const table = (caption,heads,rows,extra='') =>
  '<table class="science-table '+extra+'"><caption>'+caption+'</caption><thead><tr>'+heads.map(h=>'<th scope="col">'+h+'</th>').join('')+
  '</tr></thead><tbody>'+rows.map(row=>'<tr>'+row.map((cell,i)=>i ? '<td data-th="'+esc(heads[i])+'">'+cell+'</td>' : '<th scope="row">'+cell+'</th>').join('')+'</tr>').join('')+'</tbody></table>';
function summary(){
  const columns=[0,1,2,3].map(j=>study.rows.reduce((total,r)=>total+r.ns[j],0));
  return table('Table 1. Time for 36 batches of 4,096 inputs each. Lower is faster.',
    ['Batch backend','Checks','CPU loop','Batch','Speedup'],
    [['CPU · NumPy','180 / 180',millis(columns[0])+' ms','<b>'+millis(columns[1])+' ms</b>','<b>'+factor(...columns.slice(0,2))+'</b>'],
     ['H100 · CuPy','180 / 180',millis(columns[2])+' ms',millis(columns[3])+' ms',factor(...columns.slice(2))]],'overview');
}
const subjectLink = s => '<a href="#subjects/'+s.id+'">'+esc(s.name)+'</a>';
function refinement(subjects){
  return table('Table 3. Largest absolute difference over five reference inputs. Only the numerical reference grid changes.',
    ['Subject','Cells','Original grid','Finer grid'],
    study.refinement.map(r=>{
      const u=r.unit?' '+esc(r.unit):'';
      return [subjectLink(subjects.get(r.id)),r.cells+' → '+(2*r.cells),number(r.original)+u,number(r.finer)+u];
    }));
}
export function benchmarks(header,subjects){
  return header('Internal checks','36 subjects','Formula checks','These tests measure how LeanSim evaluates its teaching examples. For comparisons on an external dataset, see the public benchmarks.')+
  '<div class="science"><p><a href="#benchmarks">Public benchmarks ↗</a></p>'+summary()+
  '<p>For 147,456 evaluations, one CPU batch per subject was the fastest option. Both backends passed the same 180 reference checks. The H100 timings include moving inputs to the GPU and returning the answers.</p>'+
  '<p class="small">These measurements cover individual formulas in the <a href="#subjects">subject guide</a>. A full simulation also has to advance the state, handle interactions and record results.</p>'+
  '<h3>Results by subject</h3>'+
  '<div class="bench-controls"><fieldset><legend class="bench-hidden">Result view</legend><button type="button" aria-pressed="true" data-view="time">Time</button><button type="button" aria-pressed="false" data-view="error">Accuracy</button></fieldset>'+
  '<label><span class="bench-hidden">Filter by subject or quantity</span><input type="search" placeholder="Find a subject" id="bench-search"></label>'+
  '<label><span class="bench-hidden">Sort results</span><select id="bench-sort"><option value="catalog">Guide order</option><option value="name">Subject A–Z</option><option value="time">Longest CPU batch</option><option value="ratio">Largest CPU speedup</option><option value="error">Closest to tolerance</option></select></label></div>'+
  '<div id="bench-table"></div>'+
  '<div class="action-links"><a download href="static/docs/subject-timings.csv">Timing trials ↓</a><a download href="static/docs/subject-checks.csv">Reference checks ↓</a></div>'+
  '<h3>What sets the accuracy limit?</h3>'+
  '<p>For the eighth vibration mode of a string, the formula gives 400 Hz. A numerical model with 1,024 cells gives 399.98996 Hz. Doubling the resolution brings it to 399.99749 Hz. The gap shrinks by a factor of four while the formula stays fixed.</p>'+
  refinement(new Map(subjects.map(s=>[s.id,s])))+

  '<h3>When does the GPU help?</h3><p>At 65,536 inputs per subject, the H100 only wins when the arrays already reside on the device. At 262,144 inputs, it also wins with host transfers.</p>'+
  table('Table 4. Total milliseconds for all 36 formulas. The device column keeps inputs and outputs on the GPU.',
  ['Inputs per subject','CPU','GPU + transfers','On device'], facts.scale.map(([n,...values])=>[n.toLocaleString('en-US'),...values.map(x=>x.toFixed(3))]))+
  '<p class="small">This separate size sweep used NumPy 2.4.6 and CuPy 14.0.1 in the same process. We ran six timing orders per size and subject on each of three machines with a Xeon Platinum 8462Y+ and an H100. The table shows the median of the three sums of per-subject medians.</p>'+
  details('How we checked the numbers',
    '<p>Each subject has three control inputs and two held-out inputs. Each backend evaluates those five inputs individually. We compare the answers to numerical solutions, algebraic checks, identities or definitions, depending on the subject. The CSV identifies the reference method and tolerance for every input.</p>'+
    '<p>For each timing run, we cover the input range with 4,096 evenly spaced values, round discrete settings and insert the five test values. Some inputs repeat. We compare all batched outputs with the scalar function using the same absolute and relative tolerance rule. These checks test numerical agreement. They do not establish agreement with a physical measurement.</p>'+
    '<p>We warm each path once, alternate the order of scalar and batched calls for eight trials and take the median time per subject. Table 1 sums the medians. Each row uses the CPU loop measured in its own environment. Timings include input validation, output allocation and host transfers. They exclude startup and reference generation.</p>'+
    '<p>CPU run · Intel Xeon Platinum 8462Y+, one thread, NumPy 2.2.6. GPU run · NVIDIA H100 80 GB HBM3, CuPy 14.0.1, NumPy 2.4.6. Both used Python 3.11.18 and 64-bit floating point.</p>')+
  '</div>';
}
export function wireBenchmarks(subjects){
  const root=document.querySelector('#article .science');
  const search=root.querySelector('#bench-search'),sort=root.querySelector('#bench-sort'),area=root.querySelector('#bench-table');
  const lookup=new Map(subjects.map(s=>[s.id,s]));
  const value={time:r=>r.ns[1],ratio:r=>r.ns[0]/r.ns[1],error:r=>r.peak};
  let view='time';
  function render(){
    const q=search.value.toLowerCase().trim();
    const rows=study.rows.filter(r=>{
      const s=lookup.get(r.id);
      return [s.id,s.name,s.division,s.result.label,r.method].join(' ').toLowerCase().includes(q);
    });
    const key=sort.value;
    if(key==='name') rows.sort((a,b)=>lookup.get(a.id).name.localeCompare(lookup.get(b.id).name,'en'));
    if(key in value) rows.sort((a,b)=>value[key](b)-value[key](a));
    const count=rows.length+' / '+study.rows.length;
    if(!rows.length){area.innerHTML='<p>No matching subject. Clear the search to show all 36.</p>';return;}
    const label='Table 2. '+count+' subjects · ';
    if(view==='time'){
      area.innerHTML=table(label+'Median milliseconds per 4,096 evaluations. CPU speedup compares the loop with the NumPy batch.',
        ['Subject','CPU loop','CPU batch','H100 batch','CPU speedup'],rows.map(r=>{
          const s=lookup.get(r.id);
          return [subjectLink(s),millis(r.ns[0]),millis(r.ns[1]),millis(r.ns[3]),factor(r.ns[0],r.ns[1])];
        }));
    } else {
      area.innerHTML=table(label+'The case closest to its limit across both backends. A value of 100% would use the full tolerance. Each backend passed five checks per subject.',
        ['Subject','Input','Abs. error','Limit','Limit used'],rows.map(r=>{
          const s=lookup.get(r.id),u=r.unit?' '+esc(r.unit):'';
          return [subjectLink(s)+'<small>'+esc(r.method)+'</small>',esc(r.input)+' '+esc(s.parameter.unit),number(r.error)+u,number(r.limit)+u,'<span class="budget">'+esc(percent(r.peak))+'<i style="width:'+Math.min(100,100*r.peak)+'%"></i></span>'];
        }),'accuracy');
    }
  }
  for(const btn of root.querySelectorAll('[data-view]'))btn.onclick=()=>{
    view=btn.dataset.view;
    for(const b of root.querySelectorAll('[data-view]'))b.setAttribute('aria-pressed',String(b===btn));
    render();
  };
  search.oninput=sort.onchange=render;
  render();
}
