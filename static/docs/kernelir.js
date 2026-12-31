import {sample,table,details} from './shared.js';

const example="from leapcore.kernelir import Exit, default_registry\nfrom leapcore.compiler import ir\n\nregistry = default_registry()\nloop = registry.loop(\"exchange.euler\", lambda s, p, a: ir.absf(s[0] - s[1]))\nrows = [[304., 300.], [316., 300.]]\n\nfor limit, bound in [(3, 0.), (4, 0.), (3, 0.0625)]:\n    ans = loop.run(rows, tolerance=1., limit=limit, error_bound=bound)\n    print([Exit(x).name for x in ans.status],\n          ans.steps.tolist(), ans.residual.tolist())";

export function kernelir(header){
 return header('KernelIR','Heat exchange','When should a solver stop?',
   'Two pairs of insulated cells exchange heat. One pair reaches a 1 K temperature gap in two updates. The other takes four. What should the solver return if it can only take three?')+
 `<p>KernelIR is the numerical language of LeapCore. A <b>region</b> names inputs, operations and ordered outputs. Each operation reads earlier values. A <b>loop</b> connects a test region to an update region and records the order of the decisions. LeapCore uses that description to generate CUDA source and a statement to check in Lean.</p>
 <figure><div class="sheet" id="heat-steps"></div>
 <label class="scrubber">Update limit <input type="range" id="heat-cap" min="0" max="4" step="1" value="3"><output for="heat-cap" id="heat-n"></output></label>
 <label><input id="heat-error" type="checkbox"> Allow a residual error of 0.0625 K</label>
 <figcaption id="heat-answer" class="figure-note" aria-live="polite"></figcaption></figure>
 <p class="small">This diagram replays the two Euler trajectories below. Each cell has a heat capacity of 1 J/K. The contact conducts 1 W/K. With a 0.25 s step the temperature gap halves at each update.</p>
 <h3>1. Inspect a single update</h3>
 <p>Use a fresh checkout with Python 3.11. The example runs on a CPU. You need repository access to install the code.</p>`+
 sample('Set up on Linux','git clone https://github.com/WeichenFan/LeanSim.git\ncd LeanSim\ngit checkout --detach 6167da213dc04e00780484cd9db774b1718f5318\npython -m venv .venv\n. .venv/bin/activate\npython -m pip install -e .')+
 sample('Inspect the Heun step','python -m leapcore.kernelir list\npython -m leapcore.kernelir show exchange.heun --view kernelir\npython -m leapcore.kernelir show exchange.heun --view cuda\npython -m leapcore.kernelir show exchange.heun --view lean')+
 `<p>Start at 400 K and 300 K. Both methods conserve energy. Their answers differ because <a href="equations.html#method.exchange.euler">Euler</a> uses the initial heat flow and <a href="equations.html#method.exchange.heun">Heun</a> averages it with the predicted flow.</p>`+
 table(['Method','Heat transferred','Hot cell','Cold cell'],[
   ['Euler','25 J','375 K','325 K'],['Heun','18.75 J','381.25 K','318.75 K']
 ],1,'One update of 0.25 s')+
 `<h3>2. Give each row its own stopping time</h3>
 <p>For the smaller initial gaps in the figure, use Euler as the update. The residual is the absolute temperature difference. The loop tests it before the first update and after each completed update, including the last allowed one.</p>`+
 sample('Python · run the two rows',example,'py')+
 table(['Limit','Error bound','4 K initial gap','16 K initial gap'],[
   ['3','0 K','Converged · 1 K','Exhausted · 2 K'],
   ['4','0 K','Converged · 1 K','Converged · 1 K'],
   ['3','0.0625 K','Uncertain · 1 K','Exhausted · 2 K']
 ],2,'Expected results')+
 `<p>At a reported 1 K, the example error bound admits values from 0.9375 to 1.0625 K. Another update would assume the test had failed. The loop therefore stops with <code>UNCERTAIN</code>. In a real calculation, justify the bound at every test, including accumulated state error.</p>
 <h3>3. Check the loop you ran</h3>
 <p>Continue in the same Python session. The step views above describe only one update. These two files also include the loop control.</p>`+
 sample('Export the loop','from pathlib import Path\nPath("Exchange.lean").write_text(loop.lean_control())\nPath("Exchange.cu").write_text(loop.cuda_source())','py')+
 details('Check the control theorem in Lean',
   `<p>Prepare the <a href="https://github.com/WeichenFan/LeanSim/blob/6167da213dc04e00780484cd9db774b1718f5318/lean/README.md">Lean dependencies</a> first. The check binds the two regions, branch order, first exit and emitted CUDA source. It stops at source generation. Compiler behavior, numerical error bounds and device execution need separate evidence.</p>`+
   sample('Lean check','report = loop.verify_control()\nprint(report.axioms["requestedControl"])','py'))+
 details('Compare every CPU and GPU field',
   `<p>Use a <a href="https://github.com/WeichenFan/LeanSim/blob/6167da213dc04e00780484cd9db774b1718f5318/docs/install.md">CUDA installation with CuPy</a>. Compare temperatures, update counts, final residuals and status codes for the two rows. Exact agreement on these inputs is a finite check.</p>`+
   sample('CUDA replay','import cupy as cp\nfor bound in (0., 0.0625):\n    for limit in range(5):\n        opts = dict(tolerance=1., limit=limit, error_bound=bound)\n        cpu = loop.run(rows, **opts)\n        gpu = loop.run_gpu(rows, **opts)\n        for a, b in zip(cpu, gpu):\n            assert a.dtype == b.dtype and a.shape == b.shape\n            assert a.tobytes() == cp.asnumpy(b).tobytes()','py'))+
 `<p class="small">A proof of a single update covers that update. A solver claim must also account for every decision that can change the answer, including retries, fallback paths and exhausted budgets.</p>
 <div class="action-links"><a href="equations.html#verification">How verification works ↗</a><a href="https://github.com/WeichenFan/LeanSim/blob/main/docs/kernelir.md">KernelIR reference ↗</a></div>`;
}

export function wireKernelir(){
 const cap=document.getElementById('heat-cap'), error=document.getElementById('heat-error');
 function draw(){
   const lim=Number(cap.value);
   document.getElementById('heat-n').value=String(lim);
   const rows=[[4,2],[16,4]].map(([start,hit])=>{
     const steps=Math.min(lim,hit);
     const state=lim<hit?'Exhausted':error.checked?'Uncertain':'Converged';
     return {start,steps,state,gap:start/2**steps};
   });
   const marks=rows.map(({start,steps,state},r)=>{
     const y=68+r*76;
     let s=`<text x="18" y="${y-13}" font-size="14" font-weight="650">${state}</text>`;
     for(let i=0;i<=steps;i++){
       const x=36+i*95,last=i===steps,c=last?'#a33438':'#343739';
       if(i)s+=`<path d="M${x-94} ${y}h93" stroke="#868887" stroke-width="1.3"/>`;
       s+=`<circle cx="${x}" cy="${y}" r="${last?5:3}" fill="${c}"/><text x="${x}" y="${y+23}" fill="${c}" text-anchor="middle" font-weight="${last?700:400}">${start/2**i} K</text>`;
     }
     return s;
   }).join('');
   const label=rows.map(q=>q.start+' K start. '+q.state+' after '+q.steps+(q.steps===1?' update at ':' updates at ')+q.gap+' K.').join(' ');
   document.getElementById('heat-steps').innerHTML=`<svg viewBox="0 0 452 184" role="img" aria-label="${label}" fill="#232628" font-size="15">
     ${[0,1,2,3,4].map(i=>`<text x="${36+95*i}" y="23" text-anchor="middle" fill="#505354" font-size="13">${i?'Step '+i:'Start'}</text>`).join('')}
     <path d="M18 34H434M18 106H434" stroke="#c6c6c1"/>${marks}</svg>`;
   document.getElementById('heat-answer').textContent=label;
 }
 cap.addEventListener('input',draw);
 error.addEventListener('change',draw);
 draw();
}
