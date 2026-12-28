import {mount} from "./microscope.js";
const take=id=>document.getElementById(id);
async function openCell(){
  const request=await fetch(new URL("points.json",import.meta.url));
  if (!request.ok) throw new Error("Pressure data unavailable");
  const [knots, held]=await request.json();
  const view=await mount(take("atoms"),new URL("argon.bin",import.meta.url));
  take("loading").remove();
  const range=take("rho");
  const mapX=x=>37+(x-.10)*730, top=Math.ceil(Math.max(...knots.map(p=>p[1]))*2)/2;
  const mapY=y=>207-193*y/top;
  function redraw(){
    const rho=Number(range.value)/100;
    const k=knots.find(([x])=>Math.abs(x-rho)<.0001);
    const fit=k[1],ideal=rho*1.8;
    view.setDensity(rho);range.setAttribute("aria-valuetext",rho.toFixed(2));
    for (const [id,v,n] of [["density",rho,2],["pressure",fit,4],["ideal",ideal,4]])take(id).textContent=v.toFixed(n);
    take("compare").textContent="Simulated pressure is "+(100*Math.abs(1-fit/ideal)).toFixed(1)+"% "+(fit<ideal?"below":"above")+" the ideal gas estimate.";
    const svg=take("plot");
    const draw=(name,attrs,str="")=>{let el=document.createElementNS(svg.namespaceURI,name);for(let [n,v] of Object.entries(attrs))el.setAttribute(n,String(v));el.textContent=str;svg.append(el)};
    svg.replaceChildren();
    const line=(x,y,a,b,stroke,dash="")=>draw('line',{x1:x,y1:y,x2:a,y2:b,stroke,"stroke-dasharray":dash});
    const tx=(x,y,label,anchor="middle")=>draw("text",{x,y,"font-size":"12",fill:"#595953","text-anchor":anchor},label);
    for(const v of [0,.25,.5,.75,1]){line(37,mapY(top*v),365,mapY(top*v),"#d9d7cf");tx(30,mapY(top*v)+4,(top*v).toFixed(2),"end")}
    for(const v of [.1,.2,.3,.4,.5,.55])tx(mapX(v),225,v.toFixed(2));
    line(mapX(.1),mapY(.18),mapX(.55),mapY(.99),"#222","5 4");
    line(mapX(rho),mapY(fit),mapX(rho),207,"#a32c30","2 3");
    draw('polyline',{points:knots.map(([x,p])=>mapX(x)+','+mapY(p)).join(' '),stroke:'#a32c30',fill:'none','stroke-width':2});
    for(const [data,fill,stroke] of [[knots,'#a32c30','#a32c30'],[held,'#faf9f6','#333']]){
      for(const [x,p] of data)draw('circle',{cx:mapX(x),cy:mapY(p),r:3,fill,stroke});
    }
    draw('circle',{cx:mapX(rho),cy:mapY(fit),r:7,fill:"none",stroke:"#a32c30","stroke-width":1.3});
  }
  range.disabled=false;
  range.addEventListener("input",redraw); redraw();
}
openCell().catch(e=>{const a=take("loading")||take("atoms");a.textContent="The trajectory could not be loaded. Refresh to try again."; console.error(e)});
