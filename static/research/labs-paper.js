// LeanSim · one control per experiment. Time changes the illustration only.
// drawLab expects a DPR-scaled two-dimensional context and CSS dimensions.
const {sin,cos,sqrt,abs,exp,log,pow,PI,atan2,min,max,floor,ceil}=Math;
const TAU=2*PI,DEG=PI/180;
const W='#f4f0e8',A='#ed8683',B='#c1ccd2',S='#b9bdbe',Q='#abb0b1',G='#52595c',D='#111416';
const clamp=(x,l,h)=>max(l,min(h,x)),lerp=(x,y,f)=>x+(y-x)*f,fract=x=>x-floor(x);
const sq=x=>x*x,gauss=(x,s)=>exp(-.5*sq(x/s));
const rgba=(hex,a)=>hex+Math.round(clamp(a,0,1)*255).toString(16).padStart(2,'0');
const fmt=n=>Math.abs(n)<1e-10?'0':String(Number(n.toPrecision(3))).replace('-','−');
const noise=i=>fract(sin(i*73.243+2.591)*13482.439);
const interp=(a,b,t)=>[lerp(a[0],b[0],t),lerp(a[1],b[1],t)];
const arcPt=(x,y,r,a)=>[x+r*cos(a),y+r*sin(a)];
const seq=(n,f)=>Array.from({length:n+1},(_,i)=>f(i/n,i));
const labs=Object.create(null);

function drawing(c,t,w,h){
  const s=min(w,h),p=clamp(.065*s,16,38),cx=w/2,cy=h/2;
  const fs=clamp(min(.040*h,.037*w),11,14.5),th=clamp(s/240,1.15,2.0);
  const landscape=w>h*1.34;
  function gradient(x0,y0,x1,y1,stops){
    const g=c.createLinearGradient(x0,y0,x1,y1);
    stops.forEach((color,i)=>g.addColorStop(i/(stops.length-1),color));return g;
  }
  function path(points,stroke=W,width=th,fill=null,close=false,dash=null){
    if(points.length<2)return;
    c.beginPath();c.moveTo(...points[0]);
    for(let i=1;i<points.length;i++)c.lineTo(...points[i]);
    if(close)c.closePath();
    if(fill){c.fillStyle=fill;c.fill()}
    if(stroke){c.strokeStyle=stroke;c.lineWidth=width;if(dash)c.setLineDash(dash);c.stroke();if(dash)c.setLineDash([])}
  }
  function line(x1,y1,x2,y2,col=W,width=th,dash=null){path([[x1,y1],[x2,y2]],col,width,null,false,dash)}
  function rect(x,y,b,l,color){c.fillStyle=color;c.fillRect(x,y,b,l)}
  function arc(x,y,r,a0,a1,col,width=th,fill=null,reverse=false){
    if(r<=0)return;
    c.beginPath();c.arc(x,y,r,a0,a1,reverse);
    if(fill){c.fillStyle=fill;c.fill()}
    if(col){c.strokeStyle=col;c.lineWidth=width;c.stroke()}
  }
  function circle(x,y,r,fill=W,stroke=null,width=1){arc(x,y,r,0,TAU,stroke,width,fill)}
  function ellipse(x,y,rx,ry,stroke=G,width=1,fill=null,rot=0){
    c.beginPath();c.ellipse(x,y,max(0,rx),max(0,ry),rot,0,TAU);
    if(fill){c.fillStyle=fill;c.fill()}
    if(stroke){c.strokeStyle=stroke;c.lineWidth=width;c.stroke()}
  }
  function glow(x,y,r,color=A,intensity=.38){
    if(r<=0)return;const g=c.createRadialGradient(x,y,0,x,y,r);
    g.addColorStop(0,rgba(color,intensity));g.addColorStop(.36,rgba(color,intensity*.42));g.addColorStop(1,rgba(color,0));
    circle(x,y,r,g);
  }
  function pin(x,y,r=4,col=A){
    glow(x,y,r*4.7,col,.43);circle(x,y,r+1.2,D);circle(x,y,r,col);circle(x-r*.12,y-r*.15,r*.44,W);
  }
  function bead(x,y,r,col=S){
    if(r<1.8){circle(x,y,r,col);return}
    const g=c.createRadialGradient(x-.32*r,y-.46*r,0,x,y,r*1.03);
    for(const [stop,color] of [[0,W],[.21,col],[.47,rgba(col,.78)],[.86,'#263035'],[1,'#555a5d']])g.addColorStop(stop,color);
    circle(x,y,r,D);circle(x,y,r,g,rgba(col,.64),.72);arc(x,y,r*.96,-2.79,-.91,rgba(W,.72),.68);
  }
  function rod(x,y,a,b,width,col=S){
    const angle=atan2(b-y,a-x),dx=sin(angle)*width*.5,dy=-cos(angle)*width*.5;
    const g=gradient(x-dx,y-dy,x+dx,y+dy,['#303538',rgba(col,.59),D,rgba(col,.65),col,W,'#41474a']);
    line(x,y,a,b,'#080b0c',width+2);line(x,y,a,b,g,width);
  }
  function arrow(x,y,a,b,col=A,width=th,head=7){
    const len=Math.hypot(a-x,b-y);if(len<1)return;
    const u=atan2(b-y,a-x);head=min(head,len*.55);
    const pt=arcPt(a,b,head*.58,u+PI);
    line(x,y,...pt,col,width);
    path([[a,b],arcPt(a,b,head,u+PI+.46),arcPt(a,b,head,u+PI-.46)],null,0,col,true);
  }
  function label(x,y,str,col=Q,align='left',size=fs){
    c.fillStyle=col;c.font='400 '+size+'px -apple-system,BlinkMacSystemFont,"Segoe UI",sans-serif';
    const width=c.measureText(str).width;
    const offset=align==='center'?width/2:align==='right'?width:0;
    c.textAlign='left';c.textBaseline='middle';
    c.fillText(str,clamp(x-offset,5,max(5,w-width-5)),clamp(y,size*.65+1,h-size*.65-1),w-10);
  }
  function plot({x=[0,1],y=[0,1],xt,yt,xname='',yname='',area=[0,0,w,h],xformat=fmt,yformat=fmt}={}){
    const [a,b,c,d]=area;
    const left=a+min(c*.19,fs*3.82),right=a+c-min(c*.06,fs*1.8);
    const top=b+(yname?fs*2.45:fs*1.40),bottom=b+d-(xname?fs*3.30:fs*2.08);
    const X=v=>lerp(left,right,(v-x[0])/(x[1]-x[0])),Y=v=>lerp(bottom,top,(v-y[0])/(y[1]-y[0]));
    for(const value of (yt||[y[0],(y[0]+y[1])/2,y[1]])){
      const hh=Y(value);line(left,hh,right,hh,value===0?'#6c7375':'#343b3e',.8);
      label(left-7,hh,yformat(value),Q,'right',fs*.93);
    }
    for(const value of (xt||[x[0],(x[0]+x[1])/2,x[1]])){
      line(X(value),top,X(value),bottom,'#373d40',.65,[2,5]);
      label(X(value),bottom+fs*1.17,xformat(value),Q,'center',fs*.93);
    }
    if(yname)label(left,b+fs*.97,yname,S);
    if(xname)label(.5*(left+right),bottom+fs*2.53,xname,Q,'center');
    function curve(fn,color=W,width=th,lo=x[0],hi=x[1],dash=null,count=200){
      path(seq(count,f=>{const u=lerp(lo,hi,f);return [X(u),Y(fn(u))]}),color,width,null,false,dash);
    }
    function fill(fn,col=A,lo=x[0],hi=x[1],base=y[0]){
      const g=gradient(0,top,0,bottom,[rgba(col,.26),rgba(col,.03)]);
      path([[X(lo),Y(base)],...seq(180,f=>{const v=lerp(lo,hi,f);return [X(v),Y(fn(v))]}),[X(hi),Y(base)]],null,0,g,true);
    }
    return {X,Y,left,right,top,bottom,curve,fill};
  }
  function coil(x1,y1,x2,y2,amp=6,loops=12){
    const dir=atan2(y2-y1,x2-x1);
    const points=seq(loops*12,f=>{const k=amp*sin(TAU*loops*f)*clamp(min(f,1-f)*18,0,1);
      return [lerp(x1,x2,f)-sin(dir)*k,lerp(y1,y2,f)+cos(dir)*k]});
    path(points,'#34383b',th+2);path(points,S,th);
  }
  function trail(fn,u,len,col=A,count=32,width=th){
    for(let i=0;i<count;i++){
      const f=i/count;path([fn(u+(f-1)*len),fn(u+((i+1)/count-1)*len)],rgba(col,.1+.85*f*f),width);
    }
  }
  function key(left,right,col=A,other=B){
    label(p,fs*1.14,left,col);label(w-p,fs*1.14,right,other,'right');
  }
  function beam(x1,y1,x2,y2,color){
    line(x1,y1,x2,y2,rgba(color,.055),th*12);line(x1,y1,x2,y2,rgba(color,.14),th*5);
    line(x1,y1,x2,y2,color,th*1.4);line(x1,y1,x2,y2,rgba(W,.8),th*.45);
  }
  c.lineCap='round';c.lineJoin='round';rect(0,0,w,h,D);
  const haze=c.createRadialGradient(cx,.35*h,0,cx,.42*h,max(w*.60,h*.76));
  haze.addColorStop(0,'#202629');haze.addColorStop(.65,'#15191b');haze.addColorStop(1,D);
  rect(0,0,w,h,haze);
  return {c,t,w,h,s,p,cx,cy,fs,th,landscape,gradient,path,line,rect,arc,circle,ellipse,glow,pin,bead,rod,arrow,label,plot,coil,trail,key,beam};
}

function pendulumPeriod(degrees){
  let a=1,b=cos(.5*degrees*DEG);
  for(let i=0;i<10;i++)[a,b]=[(a+b)/2,sqrt(a*b)];
  return TAU/(sqrt(9.81)*a);
}
const chainMode=x=>sqrt(25/4.64950938648e-26)*sin(PI*x/32)/PI*1e-12;
function erfc(x){
  let sum=0,term=x;
  for(let i=0;i<46;i++){sum+=term/(2*i+1);term*=-x*x/(i+1)}
  return 1-2*sum/sqrt(PI);
}
const optical=x=>{
  const a=x*DEG,s=1.5*sin(a),v=1.5*cos(a),u=sqrt(max(0,1-s*s));
  return 100*sq((v-u)/(v+u));
};
const result={
  mechanics:pendulumPeriod,astronomy:e=>PI*sqrt(1-e*e),vibrations:x=>1/x,
  waves:n=>50*n,acoustics:n=>(2*n-1)*343/2,chaos:r=>log(abs(2-r)),
  molecular:chainMode,materials:x=>-.3*x*5,contact:x=>4/3*1e9*.1*pow(x*1e-6,1.5),
  thermo:t=>10*exp(-1e-5*PI*PI*t/.25),fluids:p=>PI*1e-12*p/(8*.001)*1e6,
  granular:x=>25*PI/sin(x*DEG),plasma:k=>1-k,electrical:x=>-5*Math.expm1(-x/10),
  magnetism:b=>1/b,optics:optical,photonics:u=>u===0?100:Number.isInteger(u)?0:100*sq(sin(PI*u)/(PI*u)),
  energy:t=>100*(1-300/t),robotics:x=>sqrt(1+.75*.75+1.5*cos(x*DEG)),
  control:x=>x>=1?0:100*exp(-PI*x/sqrt(1-x*x)),dynamics:k=>sqrt(9.81+2*k),
  geometry:x=>(1+8*cos(x*DEG))/3,estimation:r=>sqrt(4*r/(4+r)),learning:k=>sq(1-.1*k)+.0004,
  probability:x=>100*erfc(1/sqrt(2*x)),computation:n=>pow(1.04,n),
  optimization:a=>max(abs(1-2*a),abs(1-5*a)),differential:x=>exp(-.1*x),
  signals:f=>abs(f-1000*floor(f/1000+.5)),verification:n=>2*pow(.5,n),quantum:n=>n*n,
  solidstate:x=>chainMode(x*16),statmech:t=>sqrt(2*1.380649e-23*t/6.64e-26),
  relativity:b=>1/sqrt(1-b*b),earth:r=>r*(1/3.5-1/6),
  climate:a=>pow((1-a)*1361/(4*5.670374419e-8),.25)
};

// Motion
labs.mechanics=(d,deg,T)=>{
  const {w,h,t,p,fs,th,landscape:wide,circle,line,arc,label,rod,bead,pin,path}=d;
  const a=deg*DEG,width=wide?w*.47:w,height=wide?h:h*.55,x=width*.5;
  const r=min((width-p*2)/2,(height-3*fs)*.47);
  const y=height*.5+fs*.4;
  const dt=(t%T)/192;
  let q=a,v=0;
  // Fixed-step fourth order phase illustration. The reported period uses AGM.
  for(let i=0;i<192;i++){
    const acc=b=>-9.81*sin(b),k=acc(q),v2=v+k*dt/2,k2=acc(q+v*dt/2);
    const v3=v+k2*dt/2,k3=acc(q+v2*dt/2),v4=v+k3*dt,k4=acc(q+v3*dt);
    q+=dt*(v+2*v2+2*v3+v4)/6;v+=dt*(k+2*k2+2*k3+k4)/6;
  }
  const tip=[x+r*sin(q),y+r*cos(q)];
  circle(x,y,r,null,'#41484a');arc(x,y,r,PI/2-a,PI/2+a,rgba(A,.69),1.2);
  line(x,y,x,y+r,G,1,[3,5]);line(x,y,x+r*sin(a),y+r*cos(a),G,1,[3,5]);
  rod(x,y,...tip,th*2.2);bead(x,y,th*3.75);bead(...tip,max(5,r*.105),A);
  const x0=wide?w*.736:w/2,y0=wide?h*.5:h*.785,sx=(wide?w*.195:w*.39),sy=(wide?h*.346:h*.15);
  line(x0-sx,y0,x0+sx,y0,G,1);line(x0,y0-sy,x0,y0+sy,G,1);
  const point=(angle,speed)=>[x0+sx*angle/PI,y0-sy*speed/6.3];
  for(const b of [.4,.92,1.42,2.,2.65,a]){
    const shade=b===a?B:'#434b4e';
    path(seq(152,f=>{const at=b*cos(f*TAU);return point(at,Math.sign(-sin(f*TAU))*sqrt(max(0,19.62*(cos(at)-cos(b)))))}),shade,b===a?th:1);
  }
  pin(...point(q,v),th*2.7,B);
  label(x,fs,'Pendulum',A,'center');label(x0,wide?fs:h*.569,'Angular velocity vs. angle',B,'center');
};
labs.astronomy=(d,e)=>{
  const {w,h,cx,cy,t,p,s,ellipse,path,glow,circle,bead,line,key,trail}=d;
  const a=min(w*.398,(h*.465-p)/max(.52,sqrt(1-e*e))),b=a*sqrt(1-e*e),x=cx-a*e;
  function point(m){
    let E=m+.7*e*Math.sign(sin(m));
    for(let i=0;i<10;i++)E-=(E-e*sin(E)-m)/(1-e*cos(E));
    return [cx-a*cos(E),cy+b*sin(E)];
  }
  for(let i=0;i<90;i++)circle(noise(i)*w,noise(i+120)*h,.4+noise(i+301)*.6,rgba(W,.15+.3*noise(i+511)));
  ellipse(cx,cy,a,b,S,1);
  const u=t*.68;
  for(const [m,col] of [[-.27,A],[PI-.27,B]]){
    path([[x,cy],...seq(100,f=>point(m+f*.54))],rgba(col,.95),1,rgba(col,.20),true);
  }
  const q=point(u);
  line(x,cy,...q,rgba(W,.46),1);trail(point,u,.58,B,36,2.8);
  glow(x,cy,s*.145,A,.53);bead(x,cy,min(s*.033,.48*a*(1-e)),A);bead(...q,min(s*.020,.30*a*(1-e)),B);
  key('Equal time','Equal swept area');
};
labs.vibrations=(d,delta,T)=>{
  const {w,t,plot,pin,path,th}=d,end=min(16,3*T);
  const {X,Y,curve,left,right,top,bottom}=plot({x:[0,end],y:[-2,2],xname:'Time (s)',yname:'Amplitude'});
  const f=x=>cos(TAU*5*x)+cos(TAU*(5+delta)*x);
  curve(f,rgba(W,.78),max(1,th*.83),0,end,null,ceil(end*120));
  for(const k of [-2,2])curve(u=>k*abs(cos(PI*delta*u)),A,th);
  const now=t%end;
  path([[X(now),top],[X(now),bottom]],rgba(B,.48),1);pin(X(now),Y(f(now)),3.6,B);
};
labs.waves=(d,n)=>{
  const {w,h,t,cx,cy,p,path,rod,bead,line,th,glow,key}=d;
  const a=w*.088,b=w-a,amp=h*.29,F=f=>sin(n*PI*f),s=cos(1.15*n*t);
  for(const sign of [-1,1])path(seq(230,u=>[lerp(a,b,u),cy-sign*amp*F(u)]),G,.9,null,false,[3,4]);
  line(a,cy,b,cy,G,1);
  for(let j=0;j<6;j++){
    const y=cos(1.15*n*t-j*.065);
    path(seq(230,u=>[lerp(a,b,u),cy-amp*F(u)*y]),rgba(j?B:W,j?.16:1),j?1:th);
  }
  for(let i=0;i<=n;i++)bead(lerp(a,b,i/n),cy,3.5,A);
  for(const x of [a,b]){rod(x,cy-.135*h,x,cy+.135*h,th*5);bead(x,cy,th*3,A)}
  key('Fixed ends','Slow motion');
};
labs.acoustics=(d,n)=>{
  const {w,h,t,p,cx,cy,gradient,path,line,rect,rod,th,key,label,fs}=d;
  const a=w*.085,b=w*.92,hh=.25*h,s=cos(.87*(2*n-1)*t),k=(2*n-1)*PI/2;
  const pressure=d.c.createLinearGradient(a,cy,b,cy);
  for(let i=0;i<=120;i++){
    const u=i/120,r=cos(u*k)*s;
    pressure.addColorStop(u,rgba(r>0?A:B,.04+.38*abs(r)));
  }
  rect(a,cy-hh,b-a,2*hh,pressure);
  rect(a,cy-hh,b-a,2*hh,gradient(a,cy-hh,a,cy+hh,['#14161977','#e7eef412','#00000021','#0000005a']));
  for(const sign of [-1,1])rod(a,cy+sign*hh,b,cy+sign*hh,th*4);
  rod(a,cy-hh,a,cy+hh,th*6);line(a,cy,b,cy,rgba(S,.5),1,[4,5]);
  path(seq(240,u=>[lerp(a,b,u),cy-.83*hh*s*cos(k*u)]),W,th);
  for(let j=1;j<=n;j++){
    const x=lerp(a,b,(2*j-1)/(2*n-1));
    line(x,cy-hh+6,x,cy+hh-6,rgba(B,.44),1,[3,5]);
  }
  key('Closed','Open');label(cx,h-1.4*fs,'Pressure in slow motion',Q,'center');
};
let logisticPoints;
labs.chaos=(d,r)=>{
  const {c,plot,th,pin,line,label,t}=d;
  if(!logisticPoints){
    logisticPoints=[];
    for(let j=0;j<=440;j++){
      const u=2.5+1.5*j/440;let v=.31;
      for(let i=0;i<215;i++){v=u*v*(1-v);if(i>=165)logisticPoints.push([u,v])}
    }
  }
  const {X,Y,curve,top,bottom}=plot({x:[2.5,4],xt:[2.5,3,3.5,4],xname:'Map parameter',yname:'Late iterates and fixed point'});
  c.fillStyle=rgba(B,.17);for(const [x,y] of logisticPoints)c.fillRect(X(x),Y(y),1.2,1.1);
  curve(u=>1-1/u,A,th,2.5,3);curve(u=>1-1/u,A,th,3,4,[4,4]);
  line(X(r),top,X(r),bottom,rgba(W,.45),1);pin(X(r),Y(1-1/r),4+.5*cos(t*2),A);
};

// Matter
labs.molecular=(d,n)=>{
  const {w,h,p,s,t,th,cx,cy,fs,label,rod,line,pin,bead,path,glow}=d;
  const left=w*.07,right=w-left,step=(right-left)/31;
  const y=h*.66,q=k=>cos(TAU*n*k/32),phase=cos(1.25*chainMode(n)*t),x=k=>left+step*(k+.20*q(k)*phase);
  const r=min(step*.32,h*.032);
  line(left,h*.33,right,h*.33,G,1);
  for(let i=0;i<32;i++){
    const c=x(i),a=left+i*step,b=h*.33-h*.168*q(i)*phase;
    if(i<31)rod(c,y,x(i+1),y,max(1.2,r*.58));
    line(a,h*.33,a,b,q(i)*phase>=0?A:B,th);
    line(a,y-r*1.72,a,y+r*1.72,rgba(S,.34),.86);
    bead(c,y,r,q(i)*phase>=0?A:B);
  }
  for(const u of [left,right])line(u,y+h*.115,u,y+h*.146,Q,1);
  line(left,y+h*.146,right,y+h*.146,Q,1);
  label(cx,fs*1.2,'Longitudinal displacement',S,'center');
  label(cx,h-fs*1.6,'32 periodic sites · slow motion',Q,'center');
};
labs.materials=(d,x,y)=>{
  const {c,w,h,cx,cy,s,p,th,circle,ellipse,arrow,fs,label,line}=d,r=.325*s;
  const a=1+300*x/200000,b=1+300*y/1e6;
  c.save();c.setLineDash([3,5]);circle(cx,cy,r,null,S,1.2);c.restore();
  ellipse(cx,cy,r*a,r*b,A,th,rgba(A,.04));
  for(let i=-4;i<=4;i++){
    const h=i/5,f=sqrt(1-h*h);
    line(cx-r*a*f,cy+h*r*b,cx+r*a*f,cy+h*r*b,rgba(A,.32),.8);
    line(cx+h*r*a,cy-r*b*f,cx+h*r*a,cy+r*b*f,rgba(B,.40),.8);
  }
  for(const sign of [-1,1]){
    const u=cx+sign*r*a;arrow(u,cy,u+sign*(w*.5-r*a-p)*x/200,cy,A,th,9);
  }
  label(cx,fs*1.26,'Uniaxial tension',A,'center');
  label(cx,h-1.29*fs,'Strain magnified 300×',Q,'center');
};
labs.contact=(d,um)=>{
  const {w,h,cx,p,c,cy,s,fs,line,label,gradient,path,rect,glow}=d;
  const yy=h*.53,half=.39*w,q=sqrt(um/20),a=.25*w*q;
  const depth=h*.067*um/20;
  const curve=u=>yy+depth-h*.0335*sq((u-cx)/(.25*w));
  const plate=seq(160,f=>{
    const x=lerp(p,w-p,f),dist=abs(x-cx);
    const edge=curve(cx+a);
    const y=dist<=a?curve(x):lerp(edge,yy,1-exp(-(dist-a)/(w*.069)));
    return [x,y];
  });
  path([...plate,[w-p,h*.62],[p,h*.62]],null,0,gradient(0,yy,0,h*.62,['#7d8283','#40474b','#171b1c']),true);
  const sphere=seq(140,f=>{const x=lerp(cx-half,cx+half,f);return [x,curve(x)]});
  path([...sphere,[cx+half,h*.136],[cx-half,h*.136]],S,.85,gradient(cx-half,0,cx+half,0,['#262a2d','#b5b8b7','#616466','#363a3d','#1a1e1f']),true);
  if(a>0){
    path(seq(90,f=>{const x=lerp(cx-a,cx+a,f);return [x,curve(x)]}),A,2.6);
    const profile=seq(86,f=>[cx-a*cos(PI*f),h*.85-h*.192*q*sin(PI*f)]);
    path(profile,A,1.5,rgba(A,.18));glow(cx,h*.765,s*.144,A,.091);
  }
  line(p,h*.85,w-p,h*.85,G,1);
  label(cx,fs*1.15,'Hertz contact · schematic',S,'center');
  label(cx,h-fs*1.25,'Pressure across the patch',A,'center');
};
labs.thermo=(d,x,amplitude)=>{
  const {c,w,h,fs,cx,p,path,line,rect,rod,label,gradient}=d;
  const l=.086*w,r=w-l,y=.687*h,z=.397*h;
  const temperature=c.createLinearGradient(l,y,r,y);
  for(let i=0;i<=80;i++){
    const a=i/80,heat=amplitude*cos(a*PI)/10;
    temperature.addColorStop(a,rgba(heat>=0?A:B,.13+.84*abs(heat)));
  }
  rect(l,y,r-l,h*.106,temperature);
  rect(l,y,r-l,h*.106,gradient(l,y,l,y+h*.106,['#f9f3de61','#14181809','#05090b6b']));
  for(const u of [l,r])rod(u,y-.01*h,u,y+.12*h,4);
  line(l,z,r,z,G,1);
  path(seq(130,u=>[lerp(l,r,u),z-.218*h*cos(u*PI)]),G,1,null,false,[4,5]);
  path(seq(130,u=>[lerp(l,r,u),z-.218*h*cos(u*PI)*amplitude/10]),gradient(l,z,r,z,[A,W,B]),2.2);
  label(l,fs*1.35,'Initially +10 K',A);label(r,fs*1.35,'Initially −10 K',B,'right');
  label(cx,h-fs*1.43,'Insulated ends · first cosine mode',Q,'center');
};
labs.fluids=(d,dp)=>{
  const {w,h,p,t,th,cx,cy,s,line,rod,path,arrow,label,fs,circle}=d;
  const l=.086*w,r=.912*w,radius=.305*h,speed=dp/2000;
  const profile=q=>.59*w+.246*w*(1-q*q)*speed;
  for(const sign of [-1,1])rod(l,cy+sign*radius,r,cy+sign*radius,8);
  for(let i=-8;i<=8;i++){
    const q=i/9,y=cy+q*radius;
    line(l,y,r,y,rgba(B,.14),1);
    for(let j=0;j<7;j++){
      const x=lerp(l,r,fract((j+noise(i+33))/7+t*speed*(1-q*q)*.25));
      line(x,y,max(l,x-speed*(1-q*q)*s*.039),y,rgba(B,.61),1.3);
      circle(x,y,1.02,S);
    }
    if(i%2===0)arrow(w*.59,y,profile(q),y,A,1.5,6);
  }
  line(w*.59,cy-radius,w*.59,cy+radius,G,1);
  path(seq(120,u=>[profile(2*u-1),cy+(2*u-1)*radius]),A,th);
  label(cx,fs*1.32,'Axial velocity in a pipe',S,'center');
  label(cx,h-fs*1.34,'No slip at the wall',Q,'center');
};
labs.granular=(d,deg)=>{
  const {w,h,p,s,cx,cy,t,fs,bead,path,arc,label}=d;
  const a=deg*DEG,r=min((h-4.3*fs)/10,(w-2*p)/15),cols=max(3,min(13,floor((w-2*p)/(4*r))*2-1));
  const pt=(i,j)=>[cx+2*r*(i+j*cos(a)),cy-2*r*j*sin(a)];
  for(let j=-2;j<=2;j++)for(let i=-floor(cols/2);i<=floor(cols/2);i++){
    const [x,y]=pt(i,j);
    if(x>=r+p*.48&&x<=w-r-p*.48)bead(x,y,r*.992,(i===0||i===1)&&(j===0||j===1)?A:S);
  }
  path([pt(0,0),pt(1,0),pt(1,1),pt(0,1)],W,1.7,rgba(A,.13),true);
  arc(cx,cy,r*.65,-a,0,W,1.15);
  label(cx,fs*1.16,'Primitive cell',A,'center');
  label(cx,h-fs*1.15,'Infinite lattice · finite view',Q,'center');
};

// Fields
labs.plasma=(d,k,growth)=>{
  const {plot,th,pin,t,line}=d;
  const end=2.1,right=ceil(exp(max(0,growth)*end)*2)/2;
  const {X,Y,curve,fill,top,bottom}=plot({x:[0,end],y:[0,max(right,1.25)],xt:[0,.5,1,1.5,2],xname:'Normalized time',yname:'First-order displacement'});
  const f=t=>exp(growth*t),phase=fract(t/5)*end;
  curve(u=>1,G,1,0,end,[4,5]);fill(f,growth>0?A:B);curve(f,growth>0?A:B,th*1.36);
  line(X(phase),Y(0),X(phase),Y(f(phase)),rgba(S,.42),1);
  pin(X(phase),Y(f(phase)),4,growth>0?A:B);
};
labs.electrical=(d,ms,value)=>{
  const {w,h,p,cx,fs,plot,th,line,rod,pin,rect,label}=d;
  const {X,Y,curve,fill,bottom}=plot({x:[0,50],y:[0,5],xt:[0,10,20,30,40,50],yname:'Capacitor voltage (V)',xname:'Time (ms)'});
  const f=result.electrical;curve(f,G,1.3);fill(f,A,0,ms);curve(f,A,th,0,ms);
  line(X(ms),Y(value),X(ms),bottom,rgba(A,.5),1,[3,4]);pin(X(ms),Y(value),4,A);
  const px=X(38),yy=Y(1.66),a=min(h*.098,w*.072);
  for(const i of [-1,1]){
    const x=px+i*.44*a;rod(x,yy-a,x,yy+a,th*2.4,i<0?A:B);
    line(x,yy,x+i*a,yy,S,1.3);
    for(let j=0;j<5;j++){
      const y=yy+a*(j-2)*.36,color=rgba(i<0?A:B,clamp(value-j,0,.92));
      line(x-i*a*.22-2.5,y,x-i*a*.22+2.5,y,color,1.2);
      if(i<0)line(x-i*a*.22,y-2.5,x-i*a*.22,y+2.5,color,1.2);
    }
  }
};
labs.magnetism=(d,b,radius)=>{
  const {w,h,cx,cy,s,p,t,fs,th,ellipse,line,path,arrow,pin,label,trail}=d;
  const r=min(.30*h,.187*w)*radius/4,tilt=.32;
  const scale=.60*w/TAU/2.75;
  const theta=TAU*2.75;
  const point=u=>[cx+(u-theta*.5)*scale+tilt*r*sin(u),cy-r*cos(u)];
  for(let i=-2;i<=2;i++)arrow(.074*w,cy+i*.144*h,.937*w,cy+i*.144*h,rgba(B,.31),1,5.2);
  for(const u of [0,theta])ellipse(cx+(u-theta*.5)*scale,cy,r*tilt,r,rgba(B,.44),1);
  path(seq(320,f=>point(f*theta)),S,th);
  const u=fract(t*b/theta)*theta;
  trail(point,u,min(u,1.55),A,38,th*1.45);pin(...point(u),4,A);
  label(p,fs*1.22,'Positive charge',A);label(w-p,fs*1.22,'Field →',B,'right');
  label(cx,h-fs*1.32,'Axial span rescaled',Q,'center');
};
labs.optics=(d,deg,R)=>{
  const {w,h,cx,cy,s,fs,p,rect,gradient,line,label,beam,arc,arrow,t,circle}=d;
  const theta=deg*DEG,r=min(.38*w,.366*h),sine=1.5*sin(theta);
  rect(0,cy,w,h-cy,gradient(0,cy,0,h,['#2b3942','#1a2429',D]));
  line(0,cy,w,cy,S,1.15);line(cx,cy-r*1.10,cx,cy+r*1.10,G,.95,[4,5]);
  const incoming=[cx-r*sin(theta),cy+r*cos(theta)];
  const reflect=[cx+r*sin(theta),cy+r*cos(theta)];
  beam(...incoming,cx,cy,A);
  const u=fract(t*.47);circle(...interp(incoming,[cx,cy],u),2,W);
  line(cx,cy,...reflect,rgba(A,.16+.84*sqrt(R/100)),1+2*R/100);
  if(sine<1){
    const out=[cx+r*sine,cy-r*sqrt(1-sine*sine)];
    beam(cx,cy,...out,B);circle(...interp([cx,cy],out,u),2,W);
  }else circle(...interp([cx,cy],reflect,u),2,W);
  arc(cx,cy,r*.34,PI/2,PI/2+theta,A,1.5);
  label(p,fs*1.25,'Air · 1.0',B);label(p,h-fs*1.25,'Glass · 1.5',A);
  label(w-p,fs*1.25,sine>=1?'Total reflection':'Transmission',W,'right');
};
labs.photonics=(d,u,value)=>{
  const {w,h,cx,t,fs,p,plot,th,rect,pin,line}=d;
  const a=plot({x:[-3,3],y:[0,100],xt:[-3,-2,-1,0,1,2,3],area:[0,0,w,h*.78],yname:'Relative intensity (%)'});
  a.curve(result.photonics,W,th);a.fill(result.photonics,B);
  for(let i=0;i<320;i++){
    const x=lerp(-3,3,(i+.5)/320),level=pow(result.photonics(x)/100,.43);
    rect(lerp(a.left,a.right,i/320),h*.822,(a.right-a.left)/320+.6,h*.093,rgba(B,level));
  }
  line(a.X(u),a.Y(value),a.X(u),h*.94,rgba(A,.7),1.12);pin(a.X(u),a.Y(value),3.7,A);
  d.label((a.left+a.right)/2,h-fs*.88,'Scaled slit coordinate',S,'center');
};
labs.energy=(d,hot)=>{
  const {plot,th,path,pin,t,fs,w,label}=d,ratio=hot/300,gamma=5/3;
  const transition=pow(ratio,1/(gamma-1)),vmax=2*transition;
  const a=plot({x:[1,vmax],y:[0,ratio*1.07],xt:[1,vmax],yt:[0,ratio],xname:'Relative volume',yname:'Relative pressure'});
  function state(i,f){
    const v=[lerp(1,2,f),2*pow(transition,f),transition*(2-f),pow(transition,1-f)][i];
    const y=[ratio/v,ratio/2*pow(2/v,gamma),1/v,ratio*pow(v,-gamma)][i];
    return [a.X(v),a.Y(y)];
  }
  const lines=[0,1,2,3].map(i=>seq(70,f=>state(i,f)));
  path(lines.flat(),null,0,rgba(A,.12),true);
  lines.forEach((line,i)=>path(line,[A,S,B,S][i],th));
  const phase=fract(t/9)*4;pin(...state(floor(phase),fract(phase)),4,W);
  label(a.right,fs*.96,'γ = 5/3',S,'right');
};

// Machines
labs.robotics=(d,angle,r)=>{
  const {w,h,cx,cy,s,t,p,circle,arc,line,rod,bead,pin,label,fs,key,th}=d;
  const unit=.218*s,a=-.56+.27*sin(.62*t),b=a-angle*DEG;
  for(let j=0;j<48;j++){
    const x=TAU*j/48;
    line(...arcPt(cx,cy,unit*1.77,x),...arcPt(cx,cy,unit*(j%4===0?1.853:1.81),x),G,.9);
  }
  circle(cx,cy,unit*1.75,rgba(B,.054),G,1.2);circle(cx,cy,unit*.25,D,G,1);
  circle(cx,cy,r*unit,null,rgba(A,.62),1.1);
  const e=arcPt(cx,cy,unit,a),q=arcPt(...e,.75*unit,b);
  line(cx,cy,...q,A,1.3,[3,4]);rod(cx,cy,...e,.164*unit,S);rod(...e,...q,.114*unit,A);
  bead(cx,cy,.133*unit,S);bead(...e,.097*unit,S);pin(...q,th*2.6,A);
  arc(...e,unit*.23,b,a,B,1.2);
  key('1 m + 0.75 m',angle===0||angle===180?'Singular pose':'Reach circle');
};
labs.control=(d,zeta)=>{
  const {plot,th,pin,t,line}=d;
  const a=plot({x:[0,6],y:[0,2],xt:[0,2,4,6],xname:'Time (s)',yname:'Unit step response'});
  const response=x=>{
    if(abs(zeta-1)<1e-9)return 1-(1+2*x)*exp(-2*x);
    const r=sqrt(abs(1-zeta*zeta)),u=2*r*x;
    return 1-exp(-2*zeta*x)*(zeta<1?cos(u)+zeta*sin(u)/r:Math.cosh(u)+zeta*Math.sinh(u)/r);
  };
  const bound=x=>1-(1+2*x)*exp(-2*x);
  a.curve(bound,B,1.25,0,6,[4,5]);a.curve(response,A,th*1.25);
  line(a.left,a.Y(1),a.right,a.Y(1),S,1,[5,6]);
  const now=t%6;pin(a.X(now),a.Y(response(now)),4,A);
  if(d.w>=408)d.label(a.right,d.fs*.97,'Critical damping',B,'right');
};
labs.dynamics=(d,k,freq)=>{
  const {w,h,cx,cy,fs,t,th,rod,line,arc,coil,bead,path,label}=d,r=min(w*.55,h*.55);
  const y=cy-r*.47,left=w*.323,right=w-left;
  // Opposite phases isolate the antisymmetric small-angle mode.
  const angle=.133*cos(t*freq);
  const x1=left+r*sin(angle),x2=right-r*sin(angle),end=y+r*cos(angle);
  rod(left-r*.19,y,right+r*.19,y,6);
  for(const [base,x] of [[left,x1],[right,x2]]){
    line(base,y,base,y+r,G,1,[4,5]);rod(base,y,x,end,th*2.2);
    bead(base,y,th*3.3);bead(x,end,r*.093,A);
    arc(base,y,r,PI/2-.133,PI/2+.133,rgba(A,.6),1.2);
  }
  if(k>0)coil(left,y,right,y,r*.055,5+2*floor(k));else line(left,y,right,y,Q,1,[3,5]);
  label(cx,fs*1.22,'Opposite phases',W,'center');
  label(cx,h-fs*1.25,'Torsional coupling at the pivots',S,'center');
};
const dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
const cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
const rotate=(p,n,a)=>{const m=cross(n,p);return p.map((v,i)=>v*cos(a)+m[i]*sin(a)+n[i]*dot(n,p)*(1-cos(a)))};
labs.geometry=(d,x)=>{
  const {w,h,cx,cy,s,p,t,th,fs,path,arrow,pin,line,bead,label}=d;
  const axis=[1/3,2/3,2/3],a=x*DEG,u=s*.122;
  const project=([X,Y,Z])=>[cx+u*(.89*X-.455*Y),cy+u*(.19*X+.37*Y-.909*Z)];
  const point=theta=>project(rotate([3,0,0],axis,theta));
  const scale=(p,k)=>p.map(v=>v*k);
  path(seq(130,f=>point(TAU*f)),G,1.1);path(seq(130,f=>point(a*f)),A,1.9);
  arrow(...project(scale(axis,-3.35)),...project(scale(axis,3.5)),B,th);
  for(let j=0;j<25;j++){
    const q=[2.16+.76*noise(j),.76*noise(j+50)-.42,.91*noise(j+85)-.45];
    const initial=project(q),final=project(rotate(q,axis,a));
    d.circle(...initial,1.5,rgba(S,.45));d.circle(...final,1.75,rgba(A,.8));
  }
  line(cx,cy,...point(0),G,1,[4,4]);line(cx,cy,...point(a),S,1.2);
  bead(cx,cy,3.2);pin(...point(a),4.4,A);
  label(p,fs*1.12,'Rotated tip',A);label(w-p,fs*1.12,'Axis (1, 2, 2)',B,'right');
};
labs.estimation=(d,r,sd)=>{
  const {plot,th,line,pin,fs,w,label}=d;
  const mu=10+8/(4+r),prior=v=>gauss(v-10,2)/(2*sqrt(TAU));
  const posterior=v=>gauss(v-mu,sd)/(sd*sqrt(TAU));
  const ymax=sd===0?.32:max(.29,1.08/(sd*sqrt(TAU)));
  const a=plot({x:[3,17],y:[0,ymax],xt:[4,8,12,16],yt:[0,ymax],xname:'Range (m)',yname:'Density'});
  a.curve(prior,B,th,3,17,[4,4]);
  if(sd>0){a.fill(posterior,A);a.curve(posterior,A,th*1.25)}
  else{line(a.X(mu),a.bottom,a.X(mu),a.top,A,2);pin(a.X(mu),a.top,3.8,A)}
  label(a.right,fs*.97,sd===0?'Point mass at 12 m':'Posterior',A,'right');
  label(a.left+6,a.top+fs,'Prior',B);
};
labs.learning=(d,k,val)=>{
  const {plot,th,pin,line,t,label,fs}=d;
  const a=plot({x:[0,20],y:[0,1.05],xt:[0,5,10,15,20],yt:[0,.5,1],xname:'Feedback gain',yname:'Expected loss (m²)'});
  a.curve(result.learning,W,th*1.18);
  line(a.X(k),a.Y(val),a.X(k),a.bottom,rgba(A,.6),1,[4,3]);
  pin(a.X(10),a.Y(.0004),3.2,B);pin(a.X(k),a.Y(val),4.6,A);
  const aim=a.X(10),arm=a.X(k);
  if(abs(arm-aim)>12)d.arrow(arm,a.Y(.55),aim,a.Y(.55),B,1.2);
  label(a.right,fs*.97,'One step',B,'right');
};

// Methods
labs.probability=(d,T,P)=>{
  const {plot,th,line,pin,fs,w,label}=d;
  const a=plot({x:[0,5],y:[0,100],xt:[0,1,2,3,4,5],xname:'Time (s)',yname:'First passage (%)'});
  const fn=t=>t===0?0:result.probability(t);
  // Avoid cancellation outside the slider range on the first plotted segment.
  const safe=t=>t<.1?(t<=0?0:100*normalTail(1/sqrt(t))):fn(t);
  a.fill(safe,B,0,T);a.curve(safe,S,1.25);a.curve(safe,B,th,0,T);
  line(a.X(T),a.Y(P),a.X(T),a.bottom,rgba(A,.7),1,[3,5]);
  line(a.left,a.Y(P),a.X(T),a.Y(P),rgba(A,.7),1,[3,5]);
  pin(a.X(T),a.Y(P),4.1,A);label(a.right,fs*.97,'Barrier 1 m',A,'right');
};
function normalTail(z){
  let tail=0;
  for(let i=28;i>=1;i--)tail=i/(z+tail);
  return sqrt(2/PI)*exp(-z*z/2)/(z+tail);
}
labs.computation=(d,n,E)=>{
  const {cx,cy,w,h,s,th,t,fs,p,circle,pin,path,line,key,label}=d;
  const r=.38*s/max(1.24,sqrt(E)),q=[1,0],v=[1,0];
  const pt=([x,y])=>[cx+r*x,cy-r*y],one=[pt(q)],two=[pt(v)];
  for(let i=0;i<n;i++){
    [q[0],q[1]]=[q[0]+.2*q[1],q[1]-.2*q[0]];
    v[1]-=.2*v[0];v[0]+=.2*v[1];one.push(pt(q));two.push(pt(v));
  }
  line(cx-.43*s,cy,cx+.43*s,cy,G,1);line(cx,cy-.40*s,cx,cy+.40*s,G,1);
  circle(cx,cy,r,null,rgba(W,.4),1);path(one,A,th);path(two,B,th);
  pin(...one[n],4,A);pin(...two[n],3.1,B);
  key('Explicit Euler','Symplectic Euler');
  label(cx,h-1.15*fs,'Momentum vs. position',Q,'center');
};
labs.optimization=(d,a,rho)=>{
  const {w,h,s,cx,cy,t,p,fs,ellipse,label,path,pin,th,line,arrow}=d;
  const steps=rho>1?5:12,range=max(1.84,pow(rho,steps));
  const sx=.39*s/range,sy=sx;
  const pt=(x,y)=>[cx+(x-1)*sx,cy-(y-1)*sy];
  for(let i=1;i<=8;i++)ellipse(cx,cy,s*.076*i,s*.076*i*sqrt(2/5),rgba(S,.13+i*.034),1);
  const points=[];
  for(let i=0;i<=steps;i++){
    const q=pt(1-pow(1-2*a,i),1-pow(1-5*a,i));
    points.push(q);
  }
  path(points,A,th);
  for(const q of points)d.circle(...q,2.3,A);
  pin(cx,cy,4,B);pin(...points[0],3.6,W);
  const u=fract(t*.28)*(points.length-1),i=floor(u);
  if(points[i+1])pin(...interp(points[i],points[i+1],fract(u)),3.5,A);
  d.key('Gradient steps',rho<1?'Contracting':rho===1?'No contraction':'Expanding');
};
labs.differential=(d,time,v)=>{
  const {plot,th,line,pin,label,fs}=d;
  const a=plot({x:[0,30],y:[0,1],xt:[0,10,20,30],xname:'Time (s)',yname:'Mode amplitude'});
  const fast=u=>exp(-u),slow=result.differential;
  for(const [f,col] of [[fast,A],[slow,B]]){
    a.curve(f,rgba(col,.31),th);a.curve(f,col,th*1.24,0,time);
    pin(a.X(time),a.Y(f(time)),3.85,col);
  }
  line(a.X(time),a.bottom,a.X(time),a.top,rgba(W,.33),1,[3,5]);
  label(a.X(6),a.Y(.17),'Fast',A);label(a.X(16),a.Y(.34),'Slow',B);
};
labs.signals=(d,f,alias)=>{
  const {plot,th,circle,label,fs}=d;
  const a=plot({x:[0,8],y:[-1.18,1.18],xt:[0,2,4,6,8],yt:[-1,0,1],xname:'Time (ms)',yname:'Input cosine'});
  const input=u=>cos(TAU*f*u/1000),fold=u=>cos(TAU*alias*u/1000);
  a.curve(input,S,1.4,0,8,null,400);
  if(f!==alias)a.curve(fold,B,th,0,8,[5,4]);
  for(let i=0;i<=8;i++)circle(a.X(i),a.Y(input(i)),3.44,A,D,1.05);
  label(a.right,fs*.97,f===alias?'Samples':'Alias and samples',f===alias?A:B,'right');
};
labs.verification=(d,n,width)=>{
  const {w,h,fs,t,p,line,circle,th,label,gradient,rect}=d;
  const l=p+fs*2.3,r=w-p*1.4,top=fs*2.9,gap=(h-5.35*fs)/10;
  for(let j=0;j<=10;j++){
    const y=top+j*gap,start=lerp(l,r,1-pow(.5,j));
    const col=j<n?S:j===n?A:G;
    line(start,y,r,y,col,max(1.3,min(4,gap*.21)));
    circle(start,y,j===n?3.8:2.3,col);circle(r,y,1.75,col);
    label(l-fs*.96,y,String(j),j===n?A:Q,'right',min(fs,max(9,.78*gap)));
  }
  line(r,top-6,r,top+gap*10+6,rgba(B,.77),1);
  label(l,fs*1.16,'Nested intervals',W);label(r,fs*1.16,'x = 2',B,'right');
  label(l,h-fs*1.2,'0',Q,'center');label((l+r)/2,h-fs*1.2,'1',Q,'center');label(r,h-fs*1.2,'2',Q,'center');
};

// Beyond the lab
labs.quantum=(d,n)=>{
  const {plot,th,line,pin,t}=d;
  const a=plot({x:[0,1],y:[0,2],xname:'Position x/L',yname:'Probability density × L'});
  const density=x=>2*sq(sin(n*PI*x));
  a.fill(density,B);a.curve(density,B,th,0,1,null,320);
  for(const x of [0,1])line(a.X(x),a.bottom,a.X(x),a.top,S,4);
  for(let i=1;i<n;i++)d.circle(a.X(i/n),a.bottom,2.4,A);
};
labs.solidstate=(d,q,val)=>{
  const {plot,th,line,circle,pin,label,fs,w}=d;
  const a=plot({x:[0,1],y:[0,8],xt:[0,.25,.5,.75,1],yt:[0,2,4,6,8],xname:'Wave vector qa / π',yname:'Frequency (THz)'});
  const f=result.solidstate;
  a.curve(x=>x*f(1)*PI/2,G,1.2,0,.64,[4,4]);a.curve(f,S,th);
  for(let k=0;k<=16;k++)circle(a.X(k/16),a.Y(f(k/16)),2.45,B,D,.9);
  line(a.X(q),a.Y(val),a.X(q),a.bottom,rgba(A,.65),1,[4,4]);pin(a.X(q),a.Y(val),4,A);
  if(w>334)label(a.right,fs*.97,'32-site modes',B,'right');
};
labs.statmech=(d,T,peak)=>{
  const {plot,th,pin,line,label,fs,w}=d;
  const density=(v,p)=>4/sqrt(PI)*sq(v/p)*exp(-sq(v/p))/p;
  const ymax=.0045;
  const a=plot({x:[0,1500],y:[0,ymax],xt:[0,500,1000,1500],yt:[0,.002,.004],yformat:x=>fmt(1000*x),xname:'Speed (m/s)',yname:'Density (10⁻³ s/m)'});
  const f=v=>density(v,peak);
  a.fill(f,B);a.curve(f,B,th*1.25);a.curve(v=>density(v,result.statmech(300)),Q,1,0,1500,[4,4]);
  line(a.X(peak),a.bottom,a.X(peak),a.Y(f(peak)),rgba(A,.85),1,[3,4]);pin(a.X(peak),a.Y(f(peak)),4,A);
  if(w>305)label(a.right,fs*.97,'300 K',Q,'right');
};
labs.relativity=(d,b,gamma)=>{
  const {w,h,t,s,p,cx,cy,th,fs,key,rod,line,beam,pin}=d;
  const span=w*.65,scale=min(h*.50,span/max(.015,2*b*gamma));
  const x0=cx-b*gamma*scale,x1=cx,x2=cx+b*gamma*scale,y0=cy+.5*scale,y1=cy-.5*scale;
  const f=fract(t/(gamma*2.4)),x=lerp(x0,x2,f),y=lerp(y0,y1,1-abs(2*f-1));
  for(const yy of [y0,y1]){
    line(.085*w,yy,w*.915,yy,G,1,[4,5]);
    rod(x-.075*w,yy,x+.075*w,yy,th*3.3);
  }
  line(x0,y0,x1,y1,rgba(W,.46),1);line(x1,y1,x2,y0,rgba(W,.46),1);
  if(f>.5){beam(x0,y0,x1,y1,A);beam(x1,y1,x,y,A)}else beam(x0,y0,x,y,A);
  pin(x,y,3.7,W);key('Light clock','Lab frame');
  d.label(cx,h-fs*1.27,'One round trip · slow motion',Q,'center');
};
labs.earth=(d,r,delta)=>{
  const {w,h,cx,cy,p,fs,t,th,line,circle,arc,pin,bead,label,key,arrow}=d;
  const x=w*.145,y=cy+.19*h,L=w*.73,v=x+L*r/300;
  const now=fract(t/8)*90;
  d.c.save();d.c.beginPath();d.c.rect(0,fs*2,w,h-fs*4);d.c.clip();
  for(const [speed,col] of [[6,A],[3.5,B]]){
    const radius=now*speed*L/300;
    for(let j=0;j<3;j++){
      const rad=radius-j*L*.025;
      if(rad>0)arc(x,y,rad,-PI*.95,.19,col,j?.68:th);
    }
  }
  line(x,y,x+L,y,G,1.2);bead(x,y,4.5,A);
  line(v,y,v,y-h*.135,Q,1.2);pin(v,y-h*.135,3.8,now>=r/3.5?B:now>=r/6?A:S);
  d.c.restore();key('P · 6 km/s','S · 3.5 km/s');
  label(cx,h-fs*1.49,'Arrival gap '+delta.toFixed(2)+' s',W,'center');
};
labs.climate=(d,albedo,T)=>{
  const {w,h,cx,cy,s,t,th,p,fs,c,arrow,glow,circle,arc,ellipse,key,label,line}=d;
  const r=.25*s,x=.54*w;
  glow(x,cy,r*1.42,B,.21);
  const g=c.createRadialGradient(x-r*.57,cy-r*.3,.01,x,cy,r);
  g.addColorStop(0,'#c2d7e1');g.addColorStop(.45,'#638194');g.addColorStop(.87,'#233039');g.addColorStop(1,'#0d1418');
  circle(x,cy,r,g,S,1);
  for(let j=-2;j<=2;j++){
    const q=j*.31;ellipse(x,cy+r*q,r*sqrt(1-q*q),r*.088*sqrt(1-q*q),rgba(B,.40),.7);
  }
  for(const k of [.31,.68])ellipse(x,cy,r*k,r,rgba(B,.36),.81);
  for(let i=-2;i<=2;i++){
    const y=cy+.32*r*i,stop=x-r*sqrt(1-sq(.32*i));
    arrow(p,y,stop-6,y,A,1.6,6.5);
    circle(lerp(p,stop-6,fract(t*.32+i*.2)),y,1.9,W);
  }
  for(let j=-1;j<=1;j++){
    const a=j*.54;
    arrow(...arcPt(x,cy,r+3,a),...arcPt(x,cy,r+(1-albedo)*min(.18*w,.164*h),a),A,th,6);
  }
  const pt=arcPt(x,cy,r,-2.47);
  arrow(...pt,pt[0]-s*.22*albedo,pt[1]-s*.17*albedo,B,2,7);
  key('Sunlight','Thermal emission',A,A);label(x-r*.96,cy-r*1.35,'Reflected',B,'center');label(cx,h-fs*1.3,'Radiative equilibrium',Q,'center');
};

/** Draw an experiment and return its unrounded scalar in catalog units. */
export function drawLab(ctx,slug,value,time,w,h){
  if(!Object.hasOwn(labs,slug))throw new RangeError('Unknown experiment');
  if(![value,time,w,h].every(Number.isFinite))throw new TypeError('Expected finite experiment inputs');
  const scalar=result[slug](value);
  if(w<10||h<10)return scalar;
  ctx.save();
  try{
    ctx.beginPath();ctx.rect(0,0,w,h);ctx.clip();
    labs[slug](drawing(ctx,time,w,h),value,scalar);
  }finally{ctx.restore()}
  return scalar;
}
