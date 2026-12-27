const $ = id => document.getElementById(id);
(() => {
  const v = document.querySelector('.stage video');
  const reduced = matchMedia('(prefers-reduced-motion: reduce)');
  let visible = false;
  function play() {
    if (visible && !document.hidden && !reduced.matches && !document.documentElement.classList.contains('in-terminal')) {
      v.play().catch(()=>{});
    } else v.pause();
  }
  new IntersectionObserver(entries=>{ visible=entries.at(-1).isIntersecting; play(); }).observe(v);
  new MutationObserver(play).observe(document.documentElement,{attributes:true,attributeFilter:['class']});
  document.addEventListener('visibilitychange',play);
  reduced.addEventListener('change',play);
})();
