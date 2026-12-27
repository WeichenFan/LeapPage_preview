const $=id=>document.getElementById('flake-'+id);
const video=$('movie'),index=$('index'),force=$('force');
function show(i,poster=false){
  const x=i/143, length=6000*1.6*x/143, time=1000*1.6*x/24;
  $('frame').textContent=i+' / 143';
  $('position').textContent=(poster?'Poster · ':'')+time.toFixed(2)+' ms   /   '+length.toFixed(2)+' μm';
  index.value=i;
  index.setAttribute('aria-valuetext',i+' of 143, '+length.toFixed(2)+' micrometres');
}
let target=null,animation=null;
function refresh(){
  if (target!==null||!video.readyState)return;
  show(Math.min(143,Math.floor(video.currentTime*24+1e-6)));
}
function follow(){
  refresh();if(!video.paused)animation=requestAnimationFrame(follow);
}
function seek(){
  if(target!==null&&video.readyState>=1)video.currentTime=(target+.01)/24;
}
index.addEventListener('input',()=>{
  video.pause();target=+index.value;show(target);
  if(!video.readyState){
    if(video.networkState!==video.NETWORK_LOADING){video.preload='auto';video.load()}
  }else seek();
});
video.addEventListener('loadedmetadata',seek);
video.addEventListener('seeked',()=>{
  if(target!==null&&Math.abs(video.currentTime*24-target)>.55){seek();return}
  target=null;refresh()
});
video.addEventListener('play',()=>{target=null;cancelAnimationFrame(animation);follow()});
for(const event of ['pause','timeupdate','ended'])video.addEventListener(event,refresh);
show(72,true);
const steps=[[0.3600000000000001, 0.19094400000000009, 0.05385600000000001, 0.11519999999999998, 7.0897621245128395], [0.9000000000000001, 0.4773600000000001, 0.13464, 0.288, 14.684162193125951], [1.4400000000000004, 0.7637760000000003, 0.21542400000000003, 0.46079999999999993, 21.205981111673648]];
function update(){
 const [total,fine,trapped,loose,take]=steps[+force.value];
 $('total').textContent=total.toFixed(3)+' nL';
 [...$('fractions').querySelectorAll('dd')].forEach((v,i)=>v.textContent=i===3?take.toFixed(2)+' μm':[fine,trapped,loose][i].toFixed(5)+' nL');
}
force.onchange=update;update();
