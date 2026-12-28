// LeanSim · dimensionless toroidal geometry. No network or image dependencies.
// The cladding, support and illumination are original illustrative details.
// Only the supplied vertical offset is animated. The wall has minor radius 1.
const PI=Math.PI,TAU=2*PI,D=PI/180,R=3;
const {sin,cos,sqrt,abs,exp}=Math;
const Z=[0,0,1],O=[0,0,0];
const add=(a,b,k=1)=>[a[0]+k*b[0],a[1]+k*b[1],a[2]+k*b[2]];
const dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
const unit=a=>{const s=1/(Math.hypot(...a)||1);return [s*a[0],s*a[1],s*a[2]]};
const cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
const clamp=(x,a,b)=>Math.max(a,Math.min(x,b));
const radial=p=>[cos(p),sin(p),0], tangent=p=>[-sin(p),cos(p),0];
const polar=(a,r,z)=>[cos(a)*r,sin(a)*r,z];
const tor=(p,t,r)=>polar(p,R+r*cos(t),r*sin(t));
const wallNormal=(p,t)=>polar(p,cos(t),sin(t));
const localUp=(p,t)=>polar(p,-sin(t),cos(t));

// Material slots are independent of the field model.
const DARK=0, SATIN=1, RIM=2, BRASS=3, TILE=4, SLOT=5, CERAMIC=6, EDGE=7;
function machine(){
  let v=[],f=[];
  // Each surface has explicit normals. Keep bevels independent of panel seams.
  function grid(cols,rows,data){
    const id=v.length/10;
    for(let j=0;j<=rows;j++)for(let i=0;i<=cols;i++){
      const [p,n,u,w,m,a=1]=data(i/cols,j/rows,i,j);
      v.push(...p,...n,u,w,m,a);
      if(i&&j){
        const b=id+j*(cols+1)+i,l=b-1,t=b-cols-1,q=t-1;
        f.push(q,t,b,q,b,l);
      }
    }
  }
  function mantle(p0,p1,t0,t1,r,mat,ao=1,side=1){
    const cols=Math.max(1,Math.ceil((p1-p0)*29)),rows=Math.max(1,Math.ceil((t1-t0)*11.5));
    grid(cols,rows,(u,w)=>{
      const p=p0+u*(p1-p0),t=t0+w*(t1-t0);
      return [tor(p,t,r),wallNormal(p,t).map(x=>x*side),p,t,mat,ao];
    });
  }
  function cut(p,t0,t1,r0,r1,m,direction=1,a=1){
    grid(Math.max(1,Math.ceil((t1-t0)*16)),1,(u,w)=>{
      const t=t0+u*(t1-t0),r=r0+w*(r1-r0);
      return [tor(p,t,r),tangent(p).map(x=>x*direction),t,r,m,a];
    });
  }
  function lip(p0,p1,t,r0,r1,m,d=1,a=1){
    grid(Math.max(1,Math.ceil((p1-p0)*34)),1,(u,w)=>{
      const p=p0+u*(p1-p0),r=r0+w*(r1-r0);
      return [tor(p,t,r),localUp(p,t).map(x=>x*d),p,r,m,a];
    });
  }
  function ring(p0,p1,t0,t1,r0,r1,mat,flank=DARK,bevel=.004){
    const dr=Math.min(bevel,(r1-r0)*.45),dp=Math.min(bevel*.37,(p1-p0)*.28);
    mantle(p0+dp,p1-dp,t0,t1,r1,mat);
    for(const s of [-1,1]){
      const x=s===-1?p0:p1;
      cut(x,t0,t1,r0,r1-dr,flank,s,.84);
      grid(Math.max(1,Math.ceil((t1-t0)*12)),1,(u,w)=>{
        const a=t0+u*(t1-t0),y=x-w*dp*s,rad=r1-(1-w)*dr;
        return [tor(y,a,rad),unit(add(wallNormal(y,a),tangent(y),s*(1.2-w*.73))),a,w,RIM,.9];
      });
    }
    if(t1-t0<TAU-.001){
      lip(p0,p1,t0,r0,r1,flank,-1);lip(p0,p1,t1,r0,r1,flank,1);
    }
  }
  function cylinder(center,axis,ref,radius,start,end,mat,segments=24,cap=true,ao=1){
    const side=cross(axis,ref);
    const n=p=>add(add(O,ref,cos(p)),side,sin(p));
    grid(segments,1,(u,w)=>{
      const a=u*TAU,h=start+(end-start)*w,norm=n(a);
      return [add(add(center,axis,h),norm,radius),norm,a,h,mat,ao];
    });
    if(cap)grid(segments,1,(u,w)=>{
      const a=u*TAU;
      return [add(add(center,axis,end),n(a),radius*w),axis,a,radius*w,mat,ao];
    });
  }
  function bolt(pos,axis,ref,r=.036){
    cylinder(pos,axis,ref,r,0,r*.32,RIM,10);
    cylinder(pos,axis,ref,r*.48,r*.32,r*.345,SLOT,6);
  }
  function box(c,ex,ey,ez,x,y,z,m,trim=m){
    const axes=[ex,ey,ez],sizes=[x*.5,y*.5,z*.5];
    for(let k=0;k<3;k++)for(const sign of [-1,1]){
      const a=(k+1)%3,b=(k+2)%3;
      const n=axes[k].map(v=>sign*v);
      grid(1,1,(u,w)=>[add(add(add(c,n,sizes[k]),axes[a],(2*u-1)*sizes[a]),axes[b],(2*w-1)*sizes[b]),
                       n,u,w,k===2?m:trim,k===2?1:.77]);
    }
  }
  function pipe(p0,p1,t,r,width,mat){
    grid(Math.max(2,Math.ceil((p1-p0)*32)),9,(u,w)=>{
      const p=p0+u*(p1-p0),norm=wallNormal(p,t+TAU*w);
      return [add(tor(p,t,r),norm,width),norm,p,w,mat,.92];
    });
  }

  // The cutaway removes an outer window. The surviving inner wall is exactly
  // (R-3)^2+z^2=1. All structural layers and fasteners lie outside it.
  const start=198*D,finish=342*D,lo=156*D,hi=309*D;
  for(let i=0;i<20;i++){
    const a=start+i*TAU/20,b=a+TAU/20,p=(a+b)*.5,window=i<8;
    const t0=window?lo:0,t1=window?hi:TAU;
    mantle(a,b,t0,t1,1,TILE,window?.91:.71,-1);
    mantle(a,b,t0,t1,1.161,SLOT,.65);
    ring(a+.012,b-.012,t0,t1,1.139,1.193,i%3===1?SATIN:DARK,DARK,.011);
    // Machined band on each half-sector and recessed twin seams.
    ring(p-.007,p+.007,t0,t1,1.188,1.202,SATIN,DARK,.0028);
    for(const off of [-.112,.112]){
      ring(p+off-.003,p+off+.003,t0,t1,1.19,1.202,EDGE,SLOT,.0019);
    }
    // Raised clamp at each segment. The two conductive inlays have a distinct relief.
    if(i!==0&&i!==8){
      ring(a-.042,a+.042,t0,t1,1.155,1.246,DARK,SLOT,.009);
      for(const side of [-1,1]){
        const c=a+side*.028;
        ring(c-.012,c+.012,t0,t1,1.213,1.301,SATIN,RIM,.009);
        ring(c-.004,c+.004,t0,t1,1.298,1.305,EDGE,DARK,.002);
      }
      ring(a-.0075,a+.0075,t0,t1,1.237,1.260,BRASS,DARK,.005);
    }
    // Fine circumferential services along the outer shell.
    for(const t of (window?[163,297]:[-39,-32,28,36,59,120,163,213])){
      pipe(a+.042,b-.042,t*D,1.208,.019,t===28||t===297?BRASS:SATIN);
    }
    if(window){
      // Layered reveal of the torus wall, on both lips of the section.
      for(const [t,s] of [[lo,-1],[hi,1]]){
        lip(a,b,t,1,1.193,SATIN,s);
        lip(a,b,t-s*.002,1.019,1.053,DARK,s);
        lip(a,b,t-s*.003,1.055,1.068,BRASS,s);
        lip(a,b,t-s*.002,1.081,1.144,SLOT,s);
        pipe(a,b,t,1.003,.009,RIM);
        const axis=localUp(p,t).map(v=>s*v);
        bolt(tor(p,t,1.115),axis,tangent(p),.022);
      }
    }else{
      // Alternating vertical braces, ceramic feed-throughs and stepped support pads.
      const u=radial(p),l=tangent(p);
      box(polar(p,4.192,.009),l,Z,u,.49,.39,.096,DARK,SATIN);
      box(polar(p,4.245,.009),l,Z,u,.396,.305,.032,SATIN,DARK);
      for(let j=0;j<5;j++)box(polar(p,4.264,(j-2)*.042),l,Z,u,.284,.018,.017,SLOT);
      const top=polar(p,3,1.2);
      cylinder(top,Z,l,.225,-.055,.022,DARK,28);
      cylinder(top,Z,l,.196,.022,.043,RIM,28);
      cylinder(top,Z,l,.162,.043,.05,SLOT,28);
      cylinder(top,Z,l,.128,.05,.066,SATIN,28);
      for(let j=0;j<6;j++){
        const theta=j*TAU/6;
        bolt(add(add(top,l,.18*cos(theta)),u,.18*sin(theta)),Z,l,.018);
      }
      if(i%3===0){
        cylinder(polar(p,3,1.265),Z,l,.09,0,.128,CERAMIC,20);
        cylinder(polar(p,3,1.265),Z,l,.114,.127,.156,DARK,20);
      }
    }
    if(i%2===0){
      const l=tangent(a),u=radial(a);
      box(polar(a,3,-1.392),l,u,Z,.31,.60,.31,DARK,SATIN);
      box(polar(a,3,-1.56),l,u,Z,.43,.79,.065,RIM,DARK);
      box(polar(a,3,-1.62),l,u,Z,.48,.88,.08,DARK,SLOT);
    }
  }
  // Exposed annular cross sections with countersunk bolt circles.
  for(const [p,s] of [[start,1],[finish,-1]]){
    const n=tangent(p).map(v=>s*v);
    ring(p-.045,p+.045,0,TAU,1.014,1.316,SATIN,DARK,.012);
    const e=p+.045*s;
    cut(e,0,TAU,1,1.318,SATIN,s);
    for(const [a,b,m] of [[1,1.029,RIM],[1.03,1.083,SLOT],[1.084,1.128,BRASS],
                          [1.129,1.143,DARK],[1.145,1.26,CERAMIC],[1.262,1.283,DARK],[1.285,1.318,RIM]])
      cut(e+.0008*s,0,TAU,a,b,m,s);
    for(let j=0;j<32;j++){
      const t=TAU*j/32;
      bolt(tor(e+.001*s,t,1.20),n,wallNormal(p,t),.029);
      cut(e+.0012*s,t-.018,t+.018,1.033,1.083,SATIN,s);
    }
  }

  // Central column. Cylindrical rings, bands and alternating fastener circles.
  cylinder(O,Z,[1,0,0],.855,-1.66,1.55,SLOT,96);
  for(let i=0;i<27;i++){
    const z=-1.255+i*.092;
    cylinder(O,Z,[1,0,0],.956,z,z+.075,i%6===0?SATIN:BRASS,84);
    cylinder(O,Z,[1,0,0],.96,z+.062,z+.07,EDGE,84,false);
  }
  for(const sign of [-1,1]){
    const dir=[0,0,sign];
    for(const [r,z,h,m] of [[1.11,1.16,.10,SATIN],[1.038,1.26,.04,DARK],[1.066,1.30,.082,RIM],
                           [.98,1.382,.024,SLOT],[.91,1.406,.065,SATIN],[.86,1.471,.034,DARK],
                           [.74,1.505,.032,RIM],[.662,1.537,.045,DARK],[.486,1.582,.017,SLOT]]){
      cylinder(O,dir,[1,0,0],r,z,z+h,m,92);
    }
  }
  for(let j=0;j<20;j++){
    const a=j*TAU/20,u=radial(a),l=tangent(a);
    box(polar(a,.977,0),l,Z,u,.089,2.37,.051,SATIN,DARK);
    box(polar(a,1.006,0),l,Z,u,.042,2.29,.012,DARK);
    bolt(polar(a,1.012,1.384),Z,l,.035);
    bolt(polar(a,.60,1.584),Z,l,.025);
    bolt(polar(a,.85,1.473),Z,l,.019);
  }
  for(const [r,z,h,m] of [[.43,1.60,.012,SATIN],[.4,1.612,.005,DARK],[.31,1.617,.024,SATIN],[.24,1.641,.006,SLOT]])
    cylinder(O,Z,[1,0,0],r,z,z+h,m,72);
  return {v:new Float32Array(v),f:new Uint32Array(f)};
}

const GLSL=`#version 300 es
precision highp float;
precision highp int;
const float PI=3.14159265359;
const float TAU=6.28318530718;
`;
const OPTICS=`
uniform vec3 eye,front,right,up,focus;
uniform vec2 pixel;
uniform float slope,aspect;
uniform mat4 projection;
const vec3 Z=vec3(0.,0.,1.);
const vec3 ivory=vec3(1.,.938,.825);
const vec3 sky=vec3(.775,.884,1.);
float sq(float a){return a*a;}
float noise(vec2 p){return fract(52.982*fract(dot(p,vec2(.06711056,.00583715))))-.5;}
float gauss(vec2 p,vec2 radius){vec2 q=p/radius;return exp(-dot(q,q));}
vec3 ray(vec2 uv){
  vec2 p=2.*uv-1.;
  return normalize(-front+slope*(right*p.x*aspect+up*p.y));
}
`;
const ILLUMINATION=`
uniform vec3 keyDir,keyRight,keyUp;
vec3 toKey(vec3 p){
  return vec3(dot(p,keyRight)*.097+.5,dot(p,keyUp)*.097+.5,.5-dot(p,keyDir)*.097);
}`;
const QUAD=GLSL+`
out vec2 uv;
void main(){
 vec2 xy=vec2(float((gl_VertexID<<1)&2),float(gl_VertexID&2));
 uv=xy;gl_Position=vec4(xy*2.-1.,0.,1.);
}`;
const DEPTH_V=GLSL+ILLUMINATION+`
layout(location=0) in vec3 position;
void main(){gl_Position=vec4(toKey(position)*2.-1.,1.);}
`;
const DEPTH_F=GLSL+`void main(){}`;
const ROOM=GLSL+OPTICS+`
in vec2 uv;
out vec4 col;
void main(){
  vec2 v=(2.*uv-1.)*vec2(aspect,1.);
  vec3 d=ray(uv);
  vec3 c=vec3(.031,.039,.046);
  c+=gauss(v-vec2(.34,.57),vec2(.84,.78))*.189*ivory;
  c+=gauss(v-vec2(-.56,.45),vec2(.63,.75))*.080*sky;
  if(d.z<-.001){
    float t=(-1.67-eye.z)/d.z;
    vec3 p=eye+d*t;
    float r=length(p.xy);
    float depth=dot(p.xy,normalize(front.xy));
    float side=dot(p.xy,right.xy);
    float highlight=gauss(vec2(side-.72,depth+3.48),vec2(4.8,1.96));
    float contact=exp(-sq((r-3.)/.63));
    float penumbra=exp(-sq((r-2.45)/1.93));
    vec3 g=vec3(.056,.064,.068)+.057*gauss(vec2(side,depth),vec2(5.8,5.6))*sky;
    g+=.20*highlight*ivory+.048*gauss(vec2(side+2.,depth+1.8),vec2(.9,4.))*sky;
    g*=1.-min(.86,.57*contact+.52*penumbra+.61*exp(-sq(r/1.5)));
    c=mix(g,c,smoothstep(4.,9.,-depth));
  }
  col=vec4(c+noise(gl_FragCoord.xy)*.006,1.);
}`;
const BODY_V=GLSL+OPTICS+`
layout(location=0) in vec3 position;
layout(location=1) in vec3 vertexNormal;
layout(location=2) in vec4 params;
out vec3 pos,normal;
out vec2 tex;
out float ambient;
flat out int material;
void main(){
  pos=position;normal=vertexNormal;tex=params.xy;
  ambient=params.w;material=int(params.z);
  gl_Position=projection*vec4(pos,1.);
}`;
const BODY_F=GLSL+OPTICS+ILLUMINATION+`
in vec3 pos,normal;
in vec2 tex;
in float ambient;
flat in int material;
uniform sampler2D keyMap;
out vec4 col;
float visibility(vec3 point,vec3 n){
 vec3 ls=toKey(point+n*.0064);
 vec2 axis=vec2(.96,.13);
 float vis=0.;
 for(int i=0;i<14;i++){
    axis=mat2(-.73737,.67549,-.67549,-.73737)*axis;
    vec2 off=axis*(.00049+.000245*float(i));
    float z=texture(keyMap,ls.xy+off).r;
    vis+=smoothstep(-.00034,.0015,z-ls.z+.00084+.00007*float(i));
 }
 return vis/14.;
}
float panel(vec3 r,vec3 dir,float w,float h,float soft){
 vec3 a=normalize(cross(dir,Z));
 vec3 b=cross(a,dir);
 float z=dot(r,dir);
 vec2 uv=abs(vec2(dot(r,a),dot(r,b)))/max(z,.001);
 float d=max(uv.x-w,uv.y-h);
 return (1.-smoothstep(-soft,soft,d))*smoothstep(.0,.22,z);
}
float seam(float a,float w){
 float m=abs(fract(a+.5)-.5),d=fwidth(a);
 return (1.-smoothstep(w,w+max(.0001,.75*d),m))*(1.-smoothstep(.3,.8,d));
}
void main(){
 vec3 n=normalize(normal),v=normalize(eye-pos);
 if(dot(n,v)<0.)n=-n;
 float edge=1.-max(.0,dot(v,n));
 float height=pos.z;
 float rho=length(pos.xy);
 vec3 radial=vec3(normalize(pos.xy+vec2(.000001)),0.);
 vec3 reference=radial*3.+vec3(.0,.0,.05);
 float distanceToTube=length(pos-reference);
 vec3 outer=normalize(reference-pos);
 vec3 horizontal=normalize(vec3(front.xy,0.));
 vec3 kicker=normalize(-horizontal*.82+right*.58+Z*.44);
 vec3 blunt=normalize(horizontal*.48+right*.89+Z*.26);
 vec3 warm=normalize(-horizontal*.59-right*.83+Z*.31);
 vec3 cap=normalize(horizontal*.13+Z);
 float vis=visibility(pos,n);
 float nl=max(.0,dot(n,keyDir));
 float back=max(.0,dot(n,kicker));
 float flank=max(.0,dot(n,blunt));
 float reflection=.44,rough=.142;
 vec3 color=vec3(.058,.069,.079);
 if(material==1){color=vec3(.29,.306,.322);reflection=.61;rough=.115;}
 if(material==2){color=vec3(.58,.592,.591);reflection=.77;rough=.082;}
 if(material==3){color=vec3(.316,.208,.125);reflection=.67;rough=.125;}
 if(material==4){color=vec3(.070,.076,.077);reflection=.27;rough=.25;}
 if(material==5){color=vec3(.016,.019,.021);reflection=.12;rough=.22;}
 if(material==6){color=vec3(.65,.645,.594);reflection=.36;rough=.22;}
 if(material==7){color=vec3(.127,.124,.109);reflection=.69;rough=.08;}
 float ao=ambient;
 if(material==4){
   float a=tex.x*100./TAU,b=tex.y*40./TAU;
   float lines=max(seam(a,.014),seam(b,.024));
   float groove=seam(tex.y*220./TAU,.03);
   ao*=1.-lines*.54-groove*.12;
   color*=.83+.23*fract(sin(dot(floor(vec2(a,b)),vec2(74.1,41.7)))*2936.12);
 }
 if(material==0||material==1)ao*=1.-.21*seam(tex.y*124./TAU,.025);
 float enclosed=(1.-smoothstep(.9,1.43,distanceToTube));
 float plasma=pow(max(.0,dot(n,outer)),1.3)*enclosed;
 float wear=noise(vec2(tex.x*955.,tex.y*1121.));
 float polish=.976+.044*wear;
 float top=.048+.057*max(.0,n.z);
 float occlusion=clamp(ao*(.70+.30*vis)*(.83+.17*smoothstep(-1.6,-1.,height)),.045,1.);
 vec3 light=sky*top+.79*nl*ivory*vis+back*.84*ivory+flank*.23*sky;
 vec3 r=reflect(-v,n);
 float span=panel(r,keyDir,.78,.19,rough)*vis;
 float glint=panel(r,blunt,.047,.76,rough);
 float capBox=panel(r,cap,.76,.102,rough*.7);
 float warmStrip=panel(r,warm,.16,.75,rough);
 float rearPanel=panel(r,kicker,.55,.20,rough);
 float horiz=exp(-17.*abs(r.z-.052));
 float fresnel=pow(edge,3.7);
 vec3 spec=ivory*(1.25*rearPanel+.74*warmStrip+.75*span)+sky*(glint*.55+capBox*.86+.12*horiz);
 spec*=(reflection+.45*fresnel)*(.86+.14*vis);
 vec3 radiance=light*color*.62+spec*.90;
 vec3 gold=vec3(1.,.72,.40);
 radiance+=plasma*(.23*color+.014)*gold;
 radiance+=pow(edge,2.6)*(.039+.47*back+.28*max(.0,dot(n,warm)))*ivory;
 radiance*=occlusion*polish;
 radiance=pow(max(radiance,vec3(.0)),vec3(.55));
 radiance=clamp(radiance*(1.13-.204*radiance),.0,1.);
 col=vec4(radiance+noise(gl_FragCoord.xy)*.004,1.);
}`;

// The surface radius is 0.60. Each stripe is a level set of 5*theta−2*phi,
// so 5 toroidal circuits close 2 poloidal turns. Light is decorative.
const TUBE_V=GLSL+OPTICS+`
uniform float displacement;
out vec3 pos,normal;
out vec2 angle;
void main(){
  int triangle=gl_VertexID/6;
  int k=gl_VertexID%6;
  int i=triangle%256,j=triangle/256;
  if(k==1||k==2||k==4)i+=1;
  if(k==2||k==4||k==5)j+=1;
  angle=TAU*vec2(float(i)/256.,float(j)/72.);
  vec3 radial=vec3(cos(angle.x),sin(angle.x),0.);
  normal=cos(angle.y)*radial+sin(angle.y)*Z;
  pos=radial*3.+.6*normal+Z*displacement;
  gl_Position=projection*vec4(pos,1.);
}`;
const TUBE_F=GLSL+OPTICS+`
in vec3 pos,normal;
in vec2 angle;
uniform float displacement,clock;
out vec4 col;
float strand(float x,float w){
  float dx=max(fwidth(x),.001);
  float d=TAU*abs(fract(x/TAU+.5)-.5);
  float spread=sqrt(w*w+.19*dx*dx);
  return exp(-.5*sq(d/spread))*min(1.,w/spread);
}
void main(){
  vec3 d=normalize(pos-eye);
  float facing=dot(normalize(normal),-d);
  float phase=angle.y*5.-angle.x*2.;
  float mainWinding=strand(phase,.067);
  float filaments=strand(3.*phase,.094);
  float halo=strand(3.*phase,.49);
  float faint=strand(6.*phase+.70,.073);
  float gleam=.52+.48*cos(angle.x*4.-clock*3.60+angle.y);
  float edge=pow(1.-abs(facing),3.);
  vec3 color=vec3(.0);
  if(facing>.0){
    float energy=.0,shell=.0,corona=.0,thread=.0;
    // A dimensionless visual emission integral inside the circular section.
    // It is not a plasma transport calculation.
    for(int i=0;i<28;i++){
      float u=(float(i)+.5)*.078;
      vec3 p=pos+d*u;
      vec2 q=vec2(length(p.xy)-3.,p.z-displacement);
      float radius=length(q);
      if(radius>.601)break;
      float phi=atan(p.y,p.x);
      float spin=.17*sin(3.*phi-clock*.78)+.104*sin(phi*7.+clock*.29);
      float ca=cos(2.*phi+spin),sa=sin(2.*phi+spin);
      float wave=sin(18.*(ca*q.x+sa*q.y)+sin(5.*phi-clock*.56));
      float density=exp(-sq(radius/.34))*(.80+.19*wave);
      energy+=density*.108;
      shell+=exp(-sq((radius-.47)/.076))*(.78+.22*wave)*.047;
      float crest=.04*sin(3.*phi-6.1*clock)+.020*cos(7.*phi-2.7*clock+4.*spin);
      float band=sin(34.*(q.y+ca*.18*q.x+crest)+.46*sin(11.*phi+3.*clock));
      corona+=exp(-sq((radius-.32-.03*wave)/.13))*(.82+.17*band)*.033;
      thread+=exp(-sq((q.y+.19*ca*q.x-crest)/.118)-sq(q.x/.31))*(.72+.28*band)*.093;
    }
    color+=vec3(.61,.432,.254)*(1.-exp(-energy*1.40));
    color+=vec3(.19,.23,.28)*corona + vec3(.46,.435,.40)*(1.-exp(-thread*1.31));
    color+=vec3(.27,.35,.46)*min(.38,shell);
    color+=ivory*(.017+.093*edge);
  }
  float brightness=facing>.0?.86:.28;
  color+=brightness*(.76+.24*gleam)*(mainWinding*.79*vec3(1.,.91,.78)
      +filaments*.71*vec3(.75,.88,1.)+halo*.094*vec3(.92,.86,.73)+faint*.33*vec3(1.,.785,.54));
  col=vec4(color,facing>0.?.67:.16);
}`;
const SECTION_V=GLSL+OPTICS+`
uniform float displacement;
out float intensity,ribbon;
void main(){
 int i=gl_VertexID/6,k=gl_VertexID%6;
 float edge=k==2||k==4||k==5?1.:-1.;
 float a=mix(-.89011792,2.72271363,float(i+(k==1||k==2||k==4?1:0))/128.);
 vec3 c=vec3(0.,-3.,0.);
 vec4 pt=projection*vec4(c+vec3(0.,-cos(a),sin(a)),1.);
 vec4 dt=projection*vec4(0.,sin(a),cos(a),0.);
 vec2 axis=normalize((dt.xy*pt.w-pt.xy*dt.w)/pixel+vec2(1.e-10));
 ribbon=edge;
 pt.xy+=vec2(-axis.y,axis.x)*edge*pt.w*pixel*2.60;
 gl_Position=pt;
 intensity=.008+.61*smoothstep(.19,.40,abs(displacement));
}`;
const SECTION_F=GLSL+`
in float intensity,ribbon;
out vec4 col;
void main(){
 float alpha=intensity*(1.-smoothstep(.06,.89,abs(ribbon)));
 col=vec4(vec3(1.,.94,.82)*alpha,alpha*.66);
}`;
const FINISH=GLSL+OPTICS+`
in vec2 uv;
uniform sampler2D picture;
uniform float displacement;
uniform bool contact;
uniform float contactVisible;
out vec4 col;
vec3 bright(float level){
  vec3 c=textureLod(picture,uv,level).rgb;
  return max(c-.39,vec3(.0))*smoothstep(.43,.70,max(c.r,c.b));
}
void main(){
  vec3 c=textureLod(picture,uv,.0).rgb;
  vec3 bloom=bright(2.2)*.102+bright(3.3)*.145+bright(4.5)*.23+bright(5.7)*.28;
  c+=bloom*vec3(1.,.86,.72);
  vec2 v=(uv-.5)*2.;
  c*=1.-.25*smoothstep(.55,1.34,length(v));
  if(contact&&contactVisible>.5){
    // At first touch every toroidal angle coincides on the top or bottom ring.
    vec4 q=projection*vec4(.0,-3.,sign(displacement),1.);
    float d=length((uv-.5-.5*q.xy/q.w)/pixel);
    float m=clamp(.008/pixel.y,3.5,10.);
    float line=1.-smoothstep(.073*m,.23*m,abs(d-1.77*m));
    float core=1.-smoothstep(.45*m,.66*m,d);
    float border=1.-smoothstep(.20*m,.46*m,abs(d-1.77*m));
    c=mix(c,vec3(.047,.042,.039),max(border,.77*(1.-smoothstep(.51*m,.93*m,d))));
    c=mix(c,ivory,line);
    c=mix(c,vec3(1.,.767,.418),core);
  }
  col=vec4(c+noise(gl_FragCoord.xy)*.006,1.);
}`;

function camera(eye,front,right,up,slope,aspect){
 const a=right.map(x=>x/(slope*aspect)),b=up.map(x=>x/slope);
 const near=.6,far=56,depth=front.map(x=>-x*(far+near)/(far-near));
 return new Float32Array([
    a[0],b[0],depth[0],-front[0],
    a[1],b[1],depth[1],-front[1],
    a[2],b[2],depth[2],-front[2],
    -dot(a,eye),-dot(b,eye),-dot(depth,eye)-2*near*far/(far-near),dot(front,eye)]);
}
function renderer(canvas,options){
 const gl=canvas.getContext('webgl2',{alpha:false,antialias:false,preserveDrawingBuffer:false,powerPreference:'high-performance'});
 if(!gl)throw new Error('The torus requires WebGL 2.');
 const releases=[];
 function make(key){
   const h=gl['create'+key]();
   releases.push(()=>gl['delete'+key](h));return h;
 }
 function shader(v,f){
   const p=make('Program');
   for(const [kind,source] of [[gl.VERTEX_SHADER,v],[gl.FRAGMENT_SHADER,f]]){
     const obj=gl.createShader(kind);
     gl.shaderSource(obj,source);gl.compileShader(obj);
     if(!gl.getShaderParameter(obj,gl.COMPILE_STATUS))throw new Error(gl.getShaderInfoLog(obj));
     gl.attachShader(p,obj);gl.deleteShader(obj);
   }
   gl.linkProgram(p);
   if(!gl.getProgramParameter(p,gl.LINK_STATUS))throw new Error(gl.getProgramInfoLog(p));
   const params=[];
   for(let i=0;i<gl.getProgramParameter(p,gl.ACTIVE_UNIFORMS);i++){
     const u=gl.getActiveUniform(p,i);
     params.push([u.name,u.type,gl.getUniformLocation(p,u.name)]);
   }
   return values=>{
     gl.useProgram(p);
     for(const [k,t,loc] of params){
       const v=values[k];
       if(v===undefined)throw new Error('Missing parameter '+k);
       if(t===gl.FLOAT_MAT4)gl.uniformMatrix4fv(loc,false,v);
       else if(t===gl.FLOAT_VEC3)gl.uniform3fv(loc,v);
       else if(t===gl.FLOAT_VEC2)gl.uniform2fv(loc,v);
       else if(t===gl.FLOAT)gl.uniform1f(loc,v);
       else gl.uniform1i(loc,v);
     }
   };
 }
 const room=shader(QUAD,ROOM),occlusion=shader(DEPTH_V,DEPTH_F);
 const body=shader(BODY_V,BODY_F),light=shader(TUBE_V,TUBE_F),section=shader(SECTION_V,SECTION_F);
 const post=shader(QUAD,FINISH);
 const model=make('VertexArray');
 const geometry=machine(),count=geometry.f.length;
 gl.bindVertexArray(model);
 gl.bindBuffer(gl.ARRAY_BUFFER,make('Buffer'));
 gl.bufferData(gl.ARRAY_BUFFER,geometry.v,gl.STATIC_DRAW);
 gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,make('Buffer'));
 gl.bufferData(gl.ELEMENT_ARRAY_BUFFER,geometry.f,gl.STATIC_DRAW);
 for(const [slot,n,offset] of [[0,3,0],[1,3,12],[2,4,24]]){
   gl.enableVertexAttribArray(slot);gl.vertexAttribPointer(slot,n,gl.FLOAT,false,40,offset);
 }
 gl.bindVertexArray(null);
 const triangles=()=>{gl.bindVertexArray(model);gl.drawElements(gl.TRIANGLES,count,gl.UNSIGNED_INT,0);gl.bindVertexArray(null)};
 const quad=()=>gl.drawArrays(gl.TRIANGLES,0,3);
 const assertReady=()=>{if(gl.checkFramebufferStatus(gl.FRAMEBUFFER)!==gl.FRAMEBUFFER_COMPLETE)throw new Error('Incomplete rendering target.')};
 function texture(filter){
   const tex=make('Texture');
   gl.bindTexture(gl.TEXTURE_2D,tex);
   gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,filter);
   gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MAG_FILTER,filter===gl.NEAREST?gl.NEAREST:gl.LINEAR);
   gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_S,gl.CLAMP_TO_EDGE);
   gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_T,gl.CLAMP_TO_EDGE);
   return tex;
 }
 const mobile=matchMedia('(pointer:coarse)').matches;
 const shadow=make('Framebuffer'),shadowSize=mobile?1024:1536;
 gl.activeTexture(gl.TEXTURE0);
 const shadows=texture(gl.NEAREST);
 gl.texImage2D(gl.TEXTURE_2D,0,gl.DEPTH_COMPONENT24,shadowSize,shadowSize,0,gl.DEPTH_COMPONENT,gl.UNSIGNED_INT,null);
 gl.bindFramebuffer(gl.FRAMEBUFFER,shadow);
 gl.framebufferTexture2D(gl.FRAMEBUFFER,gl.DEPTH_ATTACHMENT,gl.TEXTURE_2D,shadows,0);
 gl.drawBuffers([gl.NONE]);gl.readBuffer(gl.NONE);assertReady();
 gl.activeTexture(gl.TEXTURE1);
 const composite=texture(gl.LINEAR_MIPMAP_LINEAR);
 const vessel=make('Framebuffer'),picture=make('Framebuffer');
 const original=make('Renderbuffer'),opaque=make('Renderbuffer'),depth=make('Renderbuffer');
 const ms=mobile?0:Math.min(gl.getParameter(gl.MAX_SAMPLES),4);
 let width=0,height=0,staticReady=false,params=null;
 const maxPixels=options.maxPixels??(mobile?1350000:2450000);
 function renderBuffer(frame,buffer,format,kind,samples){
   gl.bindFramebuffer(gl.FRAMEBUFFER,frame);gl.bindRenderbuffer(gl.RENDERBUFFER,buffer);
   gl.renderbufferStorageMultisample(gl.RENDERBUFFER,samples,format,width,height);
   gl.framebufferRenderbuffer(gl.FRAMEBUFFER,kind,gl.RENDERBUFFER,buffer);
 }
 function resize(w,h){
   width=canvas.width=w;height=canvas.height=h;
   renderBuffer(vessel,original,gl.RGBA8,gl.COLOR_ATTACHMENT0,ms);
   renderBuffer(vessel,opaque,gl.DEPTH_COMPONENT24,gl.DEPTH_ATTACHMENT,ms);
   assertReady();
   renderBuffer(picture,depth,gl.DEPTH_COMPONENT24,gl.DEPTH_ATTACHMENT,0);
   gl.activeTexture(gl.TEXTURE1);gl.bindTexture(gl.TEXTURE_2D,composite);
   gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA8,w,h,0,gl.RGBA,gl.UNSIGNED_BYTE,null);
   gl.framebufferTexture2D(gl.FRAMEBUFFER,gl.COLOR_ATTACHMENT0,gl.TEXTURE_2D,composite,0);
   assertReady();staticReady=false;
 }
 function shell(view){
   const aspect=width/height,portrait=clamp((1.47-aspect)/.76,0,1);
   const pitch=clamp(view.pitch+portrait*21,3,84)*D,yaw=view.yaw*D;
   const front=[cos(yaw)*cos(pitch),sin(yaw)*cos(pitch),sin(pitch)];
   const right=[-sin(yaw),cos(yaw),0],up=cross(front,right);
   const focus=[0,0,-.40];
   const hbound=(1.53+3.04*sin(pitch))*1.105;
   const halfHeight=Math.max(hbound,4.64/aspect);
   const distance=view.distance;
   const eye=add(focus,front,distance);
   const slope=halfHeight/17.8;
   const projection=camera(eye,front,right,up,slope,aspect);
   const keyDir=unit(add(add([0,0,1.04],right,-.83),front,.34));
   const keyRight=unit(cross(keyDir,Z)),keyUp=cross(keyRight,keyDir);
   params={eye,front,right,up,focus,slope,aspect,projection,keyDir,keyRight,keyUp,
     keyMap:0,picture:1,pixel:[1/width,1/height]};
   gl.depthMask(true);gl.enable(gl.DEPTH_TEST);gl.disable(gl.BLEND);gl.disable(gl.CULL_FACE);
   gl.bindFramebuffer(gl.FRAMEBUFFER,shadow);
   gl.viewport(0,0,shadowSize,shadowSize);
   gl.clear(gl.DEPTH_BUFFER_BIT);occlusion(params);triangles();
   gl.bindFramebuffer(gl.FRAMEBUFFER,vessel);
   gl.viewport(0,0,width,height);gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT);
   gl.disable(gl.DEPTH_TEST);room(params);quad();
   gl.enable(gl.DEPTH_TEST);body(params);triangles();
   staticReady=true;
 }
 function draw(view,state,refresh){
   if(gl.isContextLost())return;
   const cw=canvas.clientWidth,ch=canvas.clientHeight;
   if(cw<2||ch<2)return;
   const scale=Math.min(options.maxDpr??2,Math.max(1.25,devicePixelRatio||1),Math.sqrt(maxPixels/(cw*ch)));
   const w=Math.max(2,Math.round(cw*scale)),h=Math.max(2,Math.round(ch*scale));
   if(w!==width||h!==height)resize(w,h);
   if(refresh||!staticReady)shell(view);
   params.clock=state.time;params.displacement=state.z;params.contact=state.contact?1:0;
   params.contactVisible=clamp((-params.front[1]+.28)*3.,0.,1.);
   gl.viewport(0,0,width,height);
   // Static geometry and its depth buffer are reused until the camera moves.
   gl.bindFramebuffer(gl.READ_FRAMEBUFFER,vessel);
   gl.bindFramebuffer(gl.DRAW_FRAMEBUFFER,picture);
   gl.blitFramebuffer(0,0,w,h,0,0,w,h,gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT,gl.NEAREST);
   gl.bindFramebuffer(gl.FRAMEBUFFER,picture);
   gl.enable(gl.DEPTH_TEST);gl.depthMask(false);gl.enable(gl.BLEND);gl.blendFunc(gl.ONE,gl.ONE_MINUS_SRC_ALPHA);
   light(params);gl.enable(gl.CULL_FACE);gl.cullFace(gl.FRONT);
   gl.drawArrays(gl.TRIANGLES,0,6*256*72);
   gl.cullFace(gl.BACK);gl.drawArrays(gl.TRIANGLES,0,6*256*72);gl.disable(gl.CULL_FACE);
   section(params);gl.drawArrays(gl.TRIANGLES,0,6*128);
   gl.disable(gl.DEPTH_TEST);gl.depthMask(true);gl.disable(gl.BLEND);
   gl.bindFramebuffer(gl.FRAMEBUFFER,null);
   gl.activeTexture(gl.TEXTURE1);gl.bindTexture(gl.TEXTURE_2D,composite);
   gl.generateMipmap(gl.TEXTURE_2D);
   post(params);quad();
 }
 function dispose(){gl.bindVertexArray(null);gl.useProgram(null);for(const release of releases.reverse())release()}
 return {draw,dispose};
}

/** The caller supplies dimensionless time, exact z(t) and terminal status.
 * No clock runs in this module. Angles for setView are in degrees.
 */
export function createTorus(canvas,options={}){
 if(!(canvas instanceof HTMLCanvasElement))throw new TypeError('Provide a canvas.');
 let gpu=renderer(canvas,options),lost=false,closed=false;
 const defaults={yaw:options.yaw??-73,pitch:options.pitch??25,distance:options.distance??18.95};
 const view={...defaults};
 let orbitFrame=0;
 let state={z:.05,time:0,contact:false};
 function render(refresh=false){if(!closed&&!lost)gpu.draw(view,state,refresh)}
 function setState({z,time,contact=false}){
   if(!Number.isFinite(z)||!Number.isFinite(time))throw new TypeError('Supply finite z and time.');
   if(Math.abs(z)>.40000001)throw new RangeError('Stop at first wall contact.');
   if(contact&&Math.abs(Math.abs(z)-.4)>1e-6)throw new RangeError('Contact requires |z| = 0.40.');
   if(state.contact&&contact&&time>state.time)return;
   state={z,time,contact:Boolean(contact)};render();
 }
 function setView({yaw,pitch,distance}={}){
   if(Number.isFinite(yaw))view.yaw=yaw;
   if(Number.isFinite(pitch))view.pitch=clamp(pitch,3,72);
   if(Number.isFinite(distance))view.distance=clamp(distance,9,34);
   render(true);
 }
 function resetView(){Object.assign(view,defaults);render(true)}
 const abort=new AbortController(),listen=(event,fn)=>canvas.addEventListener(event,fn,{signal:abort.signal});
 const touch=canvas.style.touchAction,cursor=canvas.style.cursor;
 if(options.orbit!==false){
   canvas.style.touchAction='pan-y';canvas.style.cursor='grab';
   let drag;
   listen('pointerdown',e=>{
      if(drag||e.button!==0)return;
      drag={x:e.clientX,y:e.clientY,yaw:view.yaw,pitch:view.pitch,id:e.pointerId};
      canvas.setPointerCapture(e.pointerId);canvas.style.cursor='grabbing';
   });
   listen('pointermove',e=>{
      if(!drag||drag.id!==e.pointerId)return;
      view.yaw=drag.yaw-.32*(e.clientX-drag.x);
      view.pitch=clamp(drag.pitch+.27*(e.clientY-drag.y),3,72);
      if(!orbitFrame)orbitFrame=requestAnimationFrame(()=>{orbitFrame=0;render(true)});
   });
   for(const type of ['pointerup','pointercancel','lostpointercapture'])
     listen(type,e=>{if(drag?.id===e.pointerId){drag=null;canvas.style.cursor='grab'}});
   listen('dblclick',resetView);
 }
 const resize=new ResizeObserver(()=>render(true));resize.observe(canvas);
 listen('webglcontextlost',e=>{e.preventDefault();lost=true});
 listen('webglcontextrestored',()=>{gpu=renderer(canvas,options);lost=false;render(true)});
 function destroy(){
   if(closed)return;
   closed=true;abort.abort();resize.disconnect();cancelAnimationFrame(orbitFrame);
   canvas.style.cursor=cursor;canvas.style.touchAction=touch;
   if(!lost)gpu.dispose();
 }
 render(true);
 return {render:()=>render(true),setState,setView,resetView,destroy};
}
