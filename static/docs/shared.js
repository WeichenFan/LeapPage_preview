export const $ = id => document.getElementById(id);
export function esc(x) {
  return String(x ?? '').replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
}
export const load = async file => {
  const resp=await fetch(new URL(file,import.meta.url));
  if(!resp.ok) throw new Error('Missing '+file);
  return resp.json();
};
export function uri(name){
  try {return decodeURIComponent(name)}catch{return ''}
}
export const number=n=>n.toLocaleString('en-US');
export const apiLink=(id,label=id)=>`<a href="api.html#${encodeURIComponent(id)}">${esc(label)}</a>`;
export const linked=ids=>ids.map(id=>apiLink(id)).join('');
export const linkButton=()=>'<button class="copy-link" type="button" data-link>Copy link</button>';
export function keyword(text){
  const pattern=/(#[^\n]*|'(?:[^'\\]|\\.)*'|"(?:[^"\\]|\\.)*"|\b(?:from|import|return|def|class|lambda|for|print|in|as|and|or|if|assert|with|True|False|None|elif|else|raise|yield)\b|\b\d+(?:\.\d+)?(?:e[+-]?\d+)?\b)/g;
  return text.split(pattern).map((s,i)=>{
    if(i%2===0)return esc(s);
    return `<span class="t-${s[0]==='#'?'comment':/['"]/.test(s[0])?'str':/^\d/.test(s)?'num':'key'}">${esc(s)}</span>`;
  }).join('');
}
const saved=new Map();
let count=0;
export function sample(label,text,kind='',download=null){
  const id='sample'+(++count);
  saved.set(id,text);
  const dl=download?`<a href="static/docs/examples/${esc(download)}.py" download>Download .py ↓</a>`:'';
  return `<div class="sample ${kind}"><div class="sample-label"><span>${esc(label)}</span><span class="actions">${dl}<button type="button" data-copy="${id}" aria-label="Copy ${esc(label)}">Copy</button></span></div><pre tabindex="0"><code>${kind==='py'||kind==='signature'?keyword(text):esc(text)}</code></pre></div>`;
}
export function fresh(){saved.clear()}
export function note(msg) {
  const el=$('notice');
  el.textContent=msg; clearTimeout(el.timer); el.timer=setTimeout(()=>{el.textContent=''},2400);
}
export async function copy(text){
  try{
    await navigator.clipboard.writeText(text);
  } catch {
    const pad=document.createElement('textarea');
    pad.value=text;pad.style.cssText='position:fixed;inset:0;width:1px;height:1px;opacity:.01';
    document.body.appendChild(pad);pad.select();
    const ok=document.execCommand('copy');pad.remove();
    if(!ok){note('Select the text and use your device’s copy command.');return false}
  }
  note('Copied to clipboard');return true;
}
document.addEventListener('click',async e=>{
  const b=e.target.closest('button[data-link],button[data-copy]');
  if(!b)return;
  const text=b.hasAttribute('data-link')?location.href:saved.get(b.dataset.copy);
  if(text===undefined || !(await copy(text)))return;
  const label=b.textContent;b.textContent='Copied';b.disabled=true;
  setTimeout(()=>{b.textContent=label;b.disabled=false},1500);
});
export function table(labels,rows,em=-1,caption=''){
  return `<div class="table-wrap"><table>${caption?'<caption>'+esc(caption)+'</caption>':''}<thead><tr>${labels.map(l=>'<th scope="col">'+esc(l)+'</th>').join('')}</tr></thead><tbody>${rows.map((row,i)=>`<tr${i===em?' class="em"':''}>${row.map(v=>'<td>'+v+'</td>').join('')}</tr>`).join('')}</tbody></table></div>`;
}
export const details=(name,html)=>`<details><summary>${esc(name)}</summary>${html}</details>`;
export function unavailable(err){
  $('article').innerHTML=`<h2>Documentation unavailable</h2><p>Reload this page with a network connection or open the <a href="llms.txt">text guide</a>. For offline examples, use the <a href="leansim-examples.zip" download>downloadable kit</a>.</p>`;
  const bar=$('hit-count');if(bar)bar.textContent='Index unavailable';
  console.error(err);
}
