// Unitless z'' = z + u. Only the sampled controllers apply a delayed observation.
export const limit=.4, dt=.05, horizon=3;
export function hold(z,v,u,t){
  const c=Math.cosh(t),s=Math.sinh(t),b=2*Math.sinh(t/2)**2;
  return [z*c+v*s+b*u, v*c+(z+u)*s];
}
export function first(z,v,u,h){
  if(Math.abs(z)>=limit)return 0;
  // The half-angle coordinate resolves contacts very close to a tick boundary.
  let time=Infinity;
  for(const wall of [-limit,limit]){
    const a=z+wall+2*u,c=z-wall,disc=v*v-a*c;
    if(disc < -8*Number.EPSILON*(v*v+Math.abs(a*c)))continue;
    const q=-v+(v<0?1:-1)*Math.sqrt(Math.max(0,disc));
    if(q===0)continue;
    for(const w of (a===0?[c/q]:[q/a,c/q])){
      if(w>0&&w<1){
        const t=2*Math.atanh(w);
        if(t<=h*(1+4*Number.EPSILON))time=Math.min(time,h,t)
      }
    }
  }
  return time;
}
export function trajectory(mode,delay,record,z0=.05,v0=.30){
  if(mode==='pd'){
    const b=v0+2*z0;
    return {end:horizon,hit:false,at:t=>[(z0+b*t)*Math.exp(-2*t),(v0-2*b*t)*Math.exp(-2*t)]};
  }
  if(mode==='open'){
    const touch=first(z0,v0,0,horizon),end=Math.min(horizon,touch);
    return {end,hit:touch<=horizon,at:t=>hold(z0,v0,0,Math.min(t,end))};
  }
  const [p,q]=record[mode].training.gain,segments=[];
  let z=z0,v=v0,end=horizon,hit=false;
  for(let i=0;i<60;i++){
    segments.push([z,v,0]);
    const prev=segments[i-delay],u=prev?-p*prev[0]-q*prev[1]:0;
    segments[i][2]=u;
    const tau=first(z,v,u,dt);
    if(tau<=dt){end=i*dt+tau;hit=true;break}
    [z,v]=hold(z,v,u,dt);
  }
  return {end,hit,at:t=>{
    t=Math.min(end,Math.max(0,t));
    const i=Math.min(Math.floor(t/dt),segments.length-1);
    return hold(...segments[i],t-i*dt);
  }};
}
