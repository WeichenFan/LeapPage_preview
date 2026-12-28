(() => {
  const scenes = [
    ['gate', 'Gate', 'Enter the|simulation.', 'Follow a spacecraft past Jupiter. How far can a small error push it off course?', 'Follow Voyager', '#voyager', 'Light pours through a circular doorway onto the dark floor of a vast hall.', 'An architectural illustration of the gateway.'],
    ['worlds', 'Worlds', 'One law.|Many worlds.', 'Test a robot’s next move across thousands of simulated worlds with LeanSim.', 'Explore subjects', '#subjects', 'A backlit robot arm stands in a hall filled with other arms.', 'The open grippers show different moments in a simulated retraction.'],
    ['grains', 'Grains', 'When grains|collide.', 'A falling stream changes shape as each grain meets its neighbors. Explore how models describe contact.', 'Browse the laws', '#archive', 'A stream of grains scatters light as it lands on a slope.', 'The grain positions come from a simulation. Their facets and lighting are illustrative.'],
    ['dawn', 'Dawn', 'What can|we prove?', 'Follow a physical law from an equation to the instructions that run on a GPU.', 'Trace the checks', '#pipeline', 'A small quadruped is silhouetted against a tall opening filled with light.', 'A rendered scene of a robot at the threshold.']
  ];
  const get = id => document.getElementById(id);
  const hero = document.querySelector('.feature');
  const strip = document.querySelector('.reel');
  const menu = get('nav-toggle');
  const modal = get('stills');
  const buttons = Array.from(strip.querySelectorAll('button'));
  const path = (key, size) => 'static/img/' + key + '-' + size + '.jpg';
  let index = 1, trigger = null;
  function present() {
    const [key,name,,,,,alt,caption] = scenes[index];
    get('frame-title').textContent = name;
    get('frame-description').textContent = caption;
    for (const [id,shape] of [['wide-shot','wide'],['tall-shot','portrait']]) {
      get(id).src = path(key,shape);
      get(id).alt = (shape === 'wide' ? 'Landscape. ' : 'Portrait. ') + alt;
    }
  }
  function select(next) {
    index = (next + scenes.length) % scenes.length;
    const [key,name,title,copy,link,href,alt] = scenes[index];
    const [line1,line2] = title.split('|');
    get('headline').replaceChildren(line1,document.createElement('br'),line2);
    get('hero-line').textContent = copy;
    get('hero-action').firstChild.textContent = link + ' ';
    get('hero-action').href = href;
    get('enlarge').setAttribute('aria-label','View both compositions of ' + name);
    hero.querySelector('source').srcset = path(key,'portrait');
    get('hero-still').src = path(key,'wide');
    get('hero-still').alt = alt;
    hero.dataset.scene = key;
    buttons.forEach((button,i) => button.setAttribute('aria-pressed',String(index === i)));
    if (modal.open) present();
  }
  buttons.forEach((button,i) => {
    button.addEventListener('click', () => select(i));
    button.addEventListener('keydown', e => {
      if (!['ArrowLeft','ArrowRight','Home','End'].includes(e.key)) return;
      e.preventDefault();
      select(e.key === 'Home' ? 0 : e.key === 'End' ? 3 : i + (e.key === 'ArrowLeft' ? -1 : 1));
      buttons[index].focus({preventScroll:true});
    });
  });
  strip.hidden = false;
  if (typeof modal.showModal === 'function') {
    get('enlarge').hidden = false;
    get('enlarge').addEventListener('click',e => {
      trigger = e.currentTarget;
      present();
      modal.showModal();
    });
    modal.querySelector('.close').addEventListener('click',()=>modal.close());
    modal.addEventListener('close',()=>trigger?.focus({preventScroll:true}));
    modal.addEventListener('click',e=>{if(e.target===modal)modal.close()});
    get('next-shot').addEventListener('click',()=>select(index+1));
    get('prev-shot').addEventListener('click',()=>select(index-1));
    modal.addEventListener('keydown',e=>{
      if(e.key==='ArrowLeft') select(index-1);
      if(e.key==='ArrowRight') select(index+1);
    });
  }
  menu.hidden=false;
  const mast=menu.closest('header');
  const fold=open=>{
    menu.setAttribute('aria-expanded',String(open));
    menu.lastElementChild.textContent=open?'−':'+';
    mast.classList.toggle('expanded',open);
  };
  menu.addEventListener('click',()=>fold(!mast.classList.contains('expanded')));
  document.addEventListener('click',e=>{if(!menu.contains(e.target))fold(false)});
  mast.addEventListener('keydown',e=>{if(e.key==='Escape'){fold(false);menu.focus()}});
})();
