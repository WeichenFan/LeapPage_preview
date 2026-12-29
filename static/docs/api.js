import {$,esc,load,uri,sample,table,apiLink,linkButton,details,fresh,unavailable,number} from './shared.js';
const [api,recipes]=await Promise.all(['api.json?v=exports2','recipes.json?v=modules1'].map(load)).catch(e=>{unavailable(e);return []});
const article=$('article'),results=$('hits'),input=$('query'),pack=$('pkg'),scope=$('area'),kind=$('kind');
const narrow=matchMedia('(max-width:760px)');
const featured=['leapcore.refinement.Budget','leapsim.examples.observe_plate.run','leapsim.examples.wing_wake.trace','leapsim.examples.seat_pulse.run','leapsim.research.subjects.observe','leapsim.make','leapsim.Goal.lifted','leapsim.rollout.session.RolloutSession.reach','leapcore.sets.reach_tube.ReachTube.probability','leapcore.compiler.torch_step.TorchStep','leapsim.rl.first_order.action_window','leapsim.agentic.crystal.simulate','leapcore.thermal.Body','lap.differentiable.graph.Problem.variable','leapharness.adapters.isaac.setups.workcell_arm_names'];
const hints={'leansim[crystal]':"Crystal extra · MDAnalysis 2.11.0",'leansim[first-order]':"First-order extra · PyTorch",'lap[g4]':"LEAP · separate lap[g4] package"};
const kinds={class:'Class',constant:'Constant',function:'Function',method:'Method',module:'Module',property:'Property',type:'Type'};
const paramTypes={keyword_only:'keyword only',var_positional:'extra positional',var_keyword:'extra keywords',positional_only:'positional only'};
const normalize=s=>String(s||'').normalize('NFKC').toLowerCase().replace(/\blean(sim|core)\b/g,'leap$1').replace(/[_./-]+/g,' ').replace(/\s+/g,' ').trim();
const identity=new Map(),groups=new Map(),titles=new Map(),examples=new Map(),list=[];
// A saved link may use the former package name. Only real imports belong in the index.
const canonicalRoute=value=>value.replace(/^lean(sim|core)(?=\.|$)/,'leap$1');
const hash=()=>canonicalRoute(uri(location.hash.slice(1)));
let selected=null,filtered=[],visible=0;
const shorthand=v=>v.includes('.')?v.split('.').at(-1):v;
const option=(value,title)=>`<option value="${esc(value)}">${esc(title)}</option>`;
function domains(keep){
 const value=scope.value;
 scope.innerHTML=option('','All subdomains')+api.domains.filter(d=>!pack.value||pack.value===d.package).map(d=>option(d.id,d.title+' ('+d.count+')')).join('');
 if(keep&&Array.from(scope.options).some(x=>x.value===value))scope.value=value;
}
function indexData(){
 for(const p of api.packages){titles.set(p.id,p.title);pack.add(new Option(p.title+' ('+p.count+')',p.id))}
 for(const d of api.domains)groups.set(d.id,d.title);
 domains(false);
 for(const [id,title] of Object.entries(kinds))kind.add(new Option(title,id));
 kind.add(new Option('Interface only','contract'));
 for(const r of recipes){
   for(const id of r.apis){
     if(!examples.has(id))examples.set(id,[]);
     examples.get(id).push(r);
   }
 }
 for(const x of api.items){
   x.aliases=x.aliases.filter(a=>canonicalRoute(a)===a);
   for(const alias of [x.id,...x.aliases])identity.set(alias,x);
   const primary=normalize(x.id),name=normalize(x.name),short=normalize(shorthand(x.name)),aliases=x.aliases.map(normalize);
   const body=normalize([x.summary,groups.get(x.domain),titles.get(x.package),...x.requires,x.status,x.kind,x.signature,x.params.map(p=>p.doc).join(' '),x.returns?.doc,(examples.get(x.id)||[]).map(r=>r.title+' '+r.domain).join(' ')].join(' '));
   const n=featured.indexOf(x.id);list.push({x,primary,name,short,aliases,body,rank:n<0?1e4:n});
 }
 list.sort((a,b)=>a.rank-b.rank||a.primary.localeCompare(b.primary,'en'));
}
function score(x,key,words){
 if(!key)return 1;
 if(x.primary===key||x.aliases.includes(key))return 700;
 if(x.name===key)return 670;
 if(x.short===key)return 655;
 let v=0;
 for(const w of words){
  if(x.short===w)v+=60;
  else if(x.short.startsWith(w))v+=44;
  else if(x.name.includes(w))v+=30;
  else if(x.primary.includes(w)||x.aliases.some(a=>a.includes(w)))v+=14;
  else if(x.body.includes(w))v+=4;
  else return 0;
 }
 return (x.name.startsWith(key)?70:0)+v/words.length;
}
function matches(){
 const raw=input.value.trim(),q=normalize(raw),tokens=q.split(' ');
 return list.filter(a=>(!pack.value||a.x.package===pack.value)&&(!scope.value||a.x.domain===scope.value)&&
   (!kind.value||a.x.kind===kind.value||a.x.status===kind.value))
 .map(a=>[a,score(a,q,tokens)]).filter(([,s])=>s>0)
 .sort((a,b)=>b[1]-a[1]).map(([v])=>v.x);
}
function toggle(on){
 on=Boolean(on&&filtered.length);
 $('toggle-list').disabled=filtered.length===0;
 $('toggle-list').setAttribute('aria-expanded',String(on));
 $('toggle-list').textContent=on?'Hide ↑':'Browse ↓';
 results.classList.toggle('expanded',on);
}
function makeURL(x){
 const u=new URL('api.html',location.href);
 for(const [key,val] of [['q',input.value.trim()],['pkg',pack.value],['domain',scope.value],['kind',kind.value]])if(val)u.searchParams.set(key,val);
 if(x)u.hash=encodeURIComponent(x.id);
 return u.pathname+u.search+u.hash;
}
function hit(x){
 return `<a class="hit" href="${esc(makeURL(x))}" data-result="${esc(x.id)}" ${x===selected?'aria-current="true"':''}><span class="hit-top"><code>${esc(x.name)}</code><small>${x.status==='contract'?'Interface':kinds[x.kind]}</small></span><span class="hit-path">${esc(x.module)}</span></a>`;
}
function drawHits(n){
 visible=Math.min(n,filtered.length);
 results.innerHTML=filtered.slice(0,visible).map(hit).join('')+
   (visible<filtered.length?`<button id="more" type="button">Show ${Math.min(filtered.length-visible,80)} more ↓</button>`:'');
 const m=$('more');
 if(m)m.onclick=()=>{const k=visible;drawHits(k+80);results.children[k]?.focus()};
}
function parameter(p){
 const kindNote=paramTypes[p.kind],needed=p.default==null&&!p.kind.startsWith('var_');
 const name=(p.kind==='var_positional'?'*':p.kind==='var_keyword'?'**':'')+p.name;
 return [`<code>${esc(name)}</code>${kindNote?'<small>'+kindNote+'</small>':''}`,p.type?`<code>${esc(p.type)}</code>`:'<span class="missing">—</span>',needed?'<span class="required">required</span>':p.default==null?'—':`<code>${esc(p.default)}</code>`,esc(p.doc||'')];
}
function params(x){
 if(x.params.length===0)return '';
 const docs=x.params.some(p=>p.doc);
 const heads=['Argument','Type','Default'];if(docs)heads.push('Description');
 return `<section class="param-table"><h3>Parameters</h3>${table(heads,x.params.map(p=>parameter(p).slice(0,heads.length)))}</section>`;
}
function members(x){
 const id=x.kind==='class'?x.id:x.id.slice(0,x.id.lastIndexOf('.'));
 const routes=api.items.filter(y=>y!==x&&(y.id===id||y.id.startsWith(id+'.'))&&y.module===x.module);
 if(!routes.length)return '';
 const elm=routes.map(y=>apiLink(y.id,y.name)).join('');
 return details((x.kind==='class'?'Members':'Related entries')+' ('+routes.length+')',`<div class="mini-nav">${elm}</div>`);
}
function result(x){
 const ret=x.returns||{},hasRet=ret.type||ret.doc||x.kind==='class';
 const desc=ret.type?`<code>${esc(ret.type)}</code> `:x.kind==='class'?`<code>${esc(x.name)}</code> `:'';
 const errors=x.raises.map(e=>`<li><code>${esc(e.type)}</code>${e.doc?' '+esc(e.doc):''}</li>`).join('');
 return (hasRet||errors)?`<div class="interpret">${hasRet?`<section><h3>${['constant','type','property'].includes(x.kind)?'Value':'Returns'}</h3><p>${desc}${esc(ret.doc||'')}</p></section>`:''}${errors?`<section><h3>Raises</h3><ul class="errors">${errors}</ul></section>`:''}</div>`:'';
}
function examplesFor(x){
 const direct=examples.get(x.id)||[];
 const a=direct.map(r=>`<a href="guide.html#${r.id}">${esc(r.title)} ↗</a>`);
 if(x.id==='leapsim.agentic.coverage.audit')a.push('<a href="guide.html#materials/radius">Calibrate a prediction radius ↗</a>','<a href="pushing.html">Compare four surfaces ↗</a>');
 if(x.id.startsWith('leapsim.agentic.forecast.'))a.push('<a href="guide.html#materials/forecast">Check a fixed forecast ↗</a>','<a href="retention.html">Test a dry soil sample ↗</a>');
 if(x.id.startsWith('leapsim.research.rocking.'))a.push('<a href="guide.html#materials/rocking">Run the pivot model ↗</a>','<a href="rocking.html">Compare six blocks ↗</a>');
 if(x.id.startsWith('leapsim.research.subjects.'))a.push('<a href="guide.html#subjects">Explore 36 subjects ↗</a>');
 if(/ReachTube|GuardPlane|ProbZonotope|RolloutSession/.test(x.name))a.push('<a href="guide.html#start">Reproduce the servo example ↗</a>');
 if(!a.length)return '';
 return `<section><h3>Examples</h3><div class="action-links">${a.join('')}</div></section>`+
 (direct[0]?details('Preview the Python example',sample('Python',direct[0].code,'py',direct[0].id)+sample('Expected output',direct[0].expected.trimEnd(),'out')+`<p>${esc(direct[0].caveat)}</p>`):'');
}
function detail(x){
 if(!x){
   article.innerHTML=`<h2>No matching entries</h2><p class="intro">Try a shorter name or remove a filter. For a physical experiment, start in the <a href="guide.html#subjects">subject guide</a>.</p><button id="clear-empty" class="reset-empty">Clear search and filters</button>`;
   $('clear-empty').onclick=()=>{$('reset').click();input.focus()};document.title='Search · LeanSim API';return;
 }
 fresh();document.title=x.name+' · LeanSim API';
 const {path,line,end}=x.source;
 const target=x.name.split('.')[0];
 const imp=x.kind==='module'?'import '+x.id:'from '+x.module+' import '+target;
 const url=`https://github.com/WeichenFan/LeanSim/blob/${api.revision||'main'}/${path.split('/').map(encodeURIComponent).join('/')}#L${line}${end>line?'-L'+end:''}`;
 const sig=['constant','type','module','property'].includes(x.kind)?'Declaration':'Signature';
 const alert=x.status==='contract'?'<p class="status-contract">Interface only. This declaration needs a concrete implementation.</p>':'';
 article.innerHTML=`<div class="kicker"><p class="eyebrow"><span class="number">${esc(titles.get(x.package))}</span><span class="divider">/</span>${esc(groups.get(x.domain))}<span class="divider">/</span>${kinds[x.kind]}</p>${linkButton()}</div><h2 class="symbol">${esc(x.name)}</h2>
   <p class="intro">${esc(x.summary)}</p>${alert}
   ${x.requires.length?'<p class="small">'+x.requires.map(t=>esc(hints[t]||t)).join(' · ')+' &nbsp; <a href="guide.html#setup">Setup ↗</a></p>':''}
   <div class="import-line"><code>${esc(imp)}</code><button class="paste" data-import type="button" aria-label="Copy import">Copy</button></div>
   ${sample(sig,x.signature,'signature')}${x.call?sample('Calling an instance',x.call,'signature'):''}
   ${params(x)}${result(x)}${examplesFor(x)}${members(x)}
   ${x.aliases.length?details('Also exported as',`<div class="mini-nav">${x.aliases.map(a=>'<code>'+esc(a)+'</code>').join('')}</div>`):''}
   <p class="definition small">Source &nbsp; <a href="${esc(url)}"><code>${esc(path)}#L${line}${end>line?'–'+end:''}</code> ↗</a> &nbsp; · &nbsp; Repository access required.</p>
   ${details('About this reference',`<p>Indexed from <a href="https://github.com/WeichenFan/LeanSim/tree/${api.revision}">LeanSim ${esc(api.revision?.slice(0,7))}</a>. Import <code>leapsim</code> and <code>leapcore</code> in the <a href="guide.html#setup">current checkout</a>. Earlier API links still resolve. Source links retain the indexed paths. This reference includes declared exports and selected public entry points used by the guides. An entry records a definition. Linked tutorials specify the tested paths.</p><p>Signatures omit implicit receivers. A dash means that the source does not specify a value. Exceptions include documented and explicit branches and can vary by backend. Member and result descriptions may use the implementation to clarify an unannotated return.</p><p>${api.items.filter(r=>r.status==='contract').length} interface-only definitions have a separate label. The LEAP planner lives inside LeapHarness and installs as <code>lap</code>. <a href="guide.html#setup">Installation guide</a></p>`)}`;
 article.querySelector('[data-import]').onclick=async e=>{const b=e.currentTarget;const {copy}=await import('./shared.js');if(await copy(imp)){b.textContent='Copied';setTimeout(()=>b.textContent='Copy',1500)}};
}
function render(preferred=null,update=true){
 filtered=matches();
 const idx=preferred?filtered.indexOf(preferred):-1;
 selected=idx<0?filtered[0]:preferred;
 $('hit-count').textContent=number(filtered.length)+(filtered.length===1?' entry':' entries');
 drawHits(Math.max(80,idx+8));results.scrollTop=0;
 if(idx>=0&&!narrow.matches){const curr=results.querySelector('[aria-current]');if(curr)results.scrollTop=Math.max(0,curr.offsetTop-64)}
 detail(selected);
 if(update)history.replaceState(null,'',makeURL(selected));
}
function route(){
 const url=new URL(location.href);
 const val=(key,control)=>{const v=url.searchParams.get(key)||'';control.value=(key==='pkg'||key==='domain')?canonicalRoute(v):v;if(control.selectedIndex<0)control.selectedIndex=0};
 input.value=url.searchParams.get('q')||'';val('pkg',pack);domains(false);val('domain',scope);val('kind',kind);
 const item=identity.get(hash());
 if(item&&!matches().includes(item)){input.value='';pack.value='';domains(false);kind.value=''}
 render(item,false);toggle(false);
 if(hash()&&!item&&hash()!=='content'){
    article.innerHTML=`<h2>Entry unavailable</h2><p class="intro">That name does not appear in this revision. Search by symbol or choose a result from the index.</p>`;
    results.querySelector('[aria-current]')?.removeAttribute('aria-current');
 }
 if(url.searchParams.get('find'))input.focus();
}
if(api){
 indexData();route();
 document.addEventListener('click',e=>{
   const target=e.target.closest('a[data-result],.reference .mini-nav a[href^="api.html#"]');
   if(!target||e.metaKey||e.ctrlKey||e.altKey||e.shiftKey||e.button!==0)return;
   e.preventDefault();const x=identity.get(target.dataset.result||uri(target.hash.slice(1)));if(!x)return;
   if(!target.dataset.result){history.pushState(null,'',target.href);route()}
   else {
     results.querySelector('[aria-current]')?.removeAttribute('aria-current');target.setAttribute('aria-current','true');
     if(hash()!==x.id)history.pushState(null,'',makeURL(x));
     selected=x;detail(x);toggle(false)
   }
   if(article.getBoundingClientRect().top<0||narrow.matches)article.scrollIntoView({block:'start',behavior:'instant'});
   article.focus({preventScroll:true});
 });
 $('toggle-list').onclick=()=>toggle(!results.classList.contains('expanded'));
 input.oninput=()=>{render();toggle(true)};
 for(const f of [kind,pack,scope])f.onchange=()=>{if(f===pack)domains(true);render();toggle(true)};
 $('tools').onreset=e=>{e.preventDefault();input.value=pack.value=kind.value='';domains(false);render();toggle(false)};
 $('tools').onsubmit=e=>{e.preventDefault();toggle(false);article.focus({preventScroll:true});if(narrow.matches)article.scrollIntoView()};
 window.addEventListener('popstate',route);
 document.addEventListener('keydown',e=>{
   if(e.key==='/'&&!e.altKey&&!e.ctrlKey&&!e.metaKey&&!e.target.closest('input,textarea,select')){e.preventDefault();input.focus();input.select()}
   if(e.key==='Escape'&&(e.target===input||results.contains(e.target))){e.preventDefault();input.value='';input.focus();render();toggle(false)}
   if(e.key==='ArrowDown'&&e.target===input){e.preventDefault();toggle(true);results.querySelector('.hit')?.focus()}
   else if(['ArrowDown','ArrowUp'].includes(e.key)&&results.contains(e.target)){
    e.preventDefault();(e.key==='ArrowDown'?e.target.nextElementSibling:e.target.previousElementSibling||input)?.focus();
   }
 });
}
