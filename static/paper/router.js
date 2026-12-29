const $ = id => document.getElementById(id);
// The original experiment links are still valid, including saved timeline links.
const archiveRoutes = new Map(Object.entries({"back":"#study/missions","begin":"#overview","cinema":"#overview","crystal":"#study/crystal","enlarge":"#overview","frame-description":"#overview","frame-title":"#overview","g1-keys":"#study/learning","g1-title":"#study/learning","glass":"#study/missions","gt-help":"#study/gt-history","gt-history":"#study/gt-history","gt-title":"#study/gt-history","headline":"#overview","hero-action":"#overview","hero-line":"#overview","hero-still":"#overview","limits":"#study/limits","lp-art-desc":"#study/servo","lp-art-title":"#study/servo","lp-beam":"#study/servo","lp-bore":"#study/servo","lp-brush":"#study/servo","lp-carriage":"#study/servo","lp-case":"#study/servo","lp-chart":"#study/servo","lp-count":"#study/servo","lp-cursor":"#study/servo","lp-deck":"#study/servo","lp-edge":"#study/servo","lp-fastener":"#study/servo","lp-fixtures":"#study/servo","lp-front":"#study/servo","lp-full":"#study/servo","lp-grid":"#study/servo","lp-groove":"#study/servo","lp-insight":"#study/servo","lp-lathe":"#study/servo","lp-live":"#study/servo","lp-load":"#study/servo","lp-machine":"#study/servo","lp-night":"#study/servo","lp-outcome":"#study/servo","lp-penumbra":"#study/servo","lp-play":"#study/servo","lp-push":"#study/servo","lp-ruler":"#study/servo","lp-screw":"#study/servo","lp-seek":"#study/servo","lp-steel":"#study/servo","lp-sun":"#study/servo","lp-target":"#study/servo","lp-tip":"#study/servo","lp-title":"#study/servo","lp-trace":"#study/servo","lp-value":"#study/servo","lp-vector":"#study/servo","lp-vignette":"#study/servo","mainnav":"#top","mission-label":"#study/missions","missions":"#study/missions","missions-title":"#study/missions","nav-toggle":"#overview","next-shot":"#overview","policy-speed":"#study/policy-speed","prev-shot":"#overview","projection":"#study/missions","ps-a":"#study/policy-speed","ps-b":"#study/policy-speed","ps-chart-title":"#study/policy-speed","ps-clock":"#study/policy-speed","ps-data":"#study/policy-speed","ps-time":"#study/policy-speed","ps-title":"#study/policy-speed","say":"#study/missions","sd-bead":"#study/crystal","sd-halo":"#study/crystal","sd-ring-desc":"#study/crystal","sd-ring-title":"#study/crystal","servo":"#study/servo","solid-title":"#study/crystal","stills":"#overview","tall-shot":"#overview","vision":"#study/missions","wide-shot":"#overview","writing":"#study/writing","writing-title":"#study/writing"}));
function restoreSection(){
  const key = location.hash.slice(1);
  if (!key) return;
  if (['voyager','flight','hour','hour-now','law/flyby'].includes(key)){
    location.replace('project-voyager.html'+location.search+'#voyager');
    return;
  }
  const next=archiveRoutes.get(key);
  if (next && next!==location.hash) location.replace(next);
}
restoreSection();
window.addEventListener('hashchange',restoreSection);
