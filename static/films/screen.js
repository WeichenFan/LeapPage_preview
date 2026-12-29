(()=>{
 const el=id=>document.getElementById(id);
 const all=JSON.parse(el('catalog').textContent), v=el('watch');
 let film, generation=0;
 async function transcript(f,stamp){
   el('transcript').replaceChildren();
   try{
     const response=await fetch(f.caption+'?v=jupiter2');
     if(!response.ok)throw new Error();
     const text=await response.text();
     if(stamp!==generation)return;
     for(const block of text.trim().split(/\r?\n\r?\n/)){
       const lines=block.split(/\r?\n/),i=lines.findIndex(x=>x.includes('-->'));
       if(i<0)continue;
       const li=document.createElement('li'),at=document.createElement('time');
       at.textContent=lines[i].slice(3,8);
       li.append(at,document.createTextNode(lines.slice(i+1).join(' ')));el('transcript').append(li);
     }
   }catch{if(stamp===generation)el('transcript').textContent=f.body}
 }
 function source(vertical,preserve=false){
   const old=preserve?v.currentTime:0;
   const row=film;
   ++generation;
   v.pause();
   v.classList.toggle('vertical',vertical);
   el('versions').hidden=!row.portrait;
   el('wide').setAttribute('aria-pressed',!vertical);el('upright').setAttribute('aria-pressed',vertical);
   const path=vertical?row.portrait:row.file;
   el('direct').href=path;v.poster=vertical?row.vertical:row.image;
   el('media-status').hidden=true;
   const caption=document.createElement('track');
   Object.assign(caption,{kind:'captions',label:'English descriptions',srclang:'en',src:row.caption+'?v=jupiter2'});
   v.replaceChildren(caption);
   v.src=path;v.load();
   if(old>0)v.currentTime=old;
   transcript(row,generation)
 }
 function route(move=true){
   const item=all.find(x=>x.id===location.hash.slice(1));
   if(move&&!item)return;
   const row=film=item||all[0];
   el('count').textContent=String(1+all.indexOf(row)).padStart(2,'0')+' of '+String(all.length).padStart(2,'0');
   el('title').textContent=row.title;document.title=row.title+' · LeanSim films';
   el('question').textContent=row.question;el('summary').textContent=row.body;
   el('runtime').textContent=row.duration+' seconds';
   el('study').textContent=row.experiment+' ↗';el('study').href=row.href;
   el('second').hidden=row.id!=='control';
   document.querySelector('.film-notes').open=false;
   for(const tile of document.querySelectorAll('[data-film]')){
     if(tile.dataset.film===row.id)tile.setAttribute('aria-current','true');
     else tile.removeAttribute('aria-current');
   }
   source(!!row.portrait&&matchMedia('(max-width:600px) and (orientation:portrait)').matches);
   if(move){el('screen').scrollIntoView({behavior:'instant'});el('screen').focus({preventScroll:true})}
 }
 el('wide').onclick=()=>{if(v.classList.contains('vertical'))source(false,true)};
 el('upright').onclick=()=>{if(!v.classList.contains('vertical'))source(true,true)};
 v.addEventListener('error',()=>{if(v.error)el('media-status').hidden=false});
 window.addEventListener('hashchange',()=>route());
 for(const link of document.querySelectorAll('[data-film]'))link.onclick=()=>{if(location.hash===link.hash)route()};
 route(false);
})();
