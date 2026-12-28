import '../bench/projection.js?v=9';
const section=document.getElementById('scales');
const tabs=Array.from(section.querySelectorAll('.m-scales-nav button'));
function choose(button){
  for(const b of tabs){
    const panel=document.getElementById(b.getAttribute('aria-controls'));
    const selected=b===button;
    b.setAttribute('aria-pressed',String(selected));
    panel.hidden=!selected;
    if(!selected){for(const v of panel.querySelectorAll('video'))v.pause()}
  }
}
for(const b of tabs)b.addEventListener('click',()=>choose(b));
