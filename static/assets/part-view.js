// Static Blender assemblies only. No third-party loaders, external buffers, image
// decoders, model scripts or animation tracks. All displayed poses are manual.
const requirePart = (ok, message='Unsupported appliance geometry') => {
  if (!ok) throw new Error(message);
};
const int = n => Number.isSafeInteger(n) && n >= 0;
function item(a,i) {
  requirePart(Array.isArray(a) && int(i) && i < a.length && a[i] != null);
  return a[i];
}
const vec = (a,n) => Array.isArray(a) && a.length===n && a.every(Number.isFinite);
const clamp = (x,a,b) => Math.max(a, Math.min(x,b));
const add = (a,b) => a.map((x,i)=>x+b[i]);
const sub = (a,b) => a.map((x,i)=>x-b[i]);
const scale = (a,k) => a.map(x=>x*k);
const dot = (a,b) => a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
const cross = ([x,y,z],[a,b,c]) => [y*c-z*b,z*a-x*c,x*b-y*a];
function unit(a) {
  const d=Math.hypot(...a);
  requirePart(Number.isFinite(d) && d>1e-14);
  return scale(a,1/d);
}
const I = [1,0,0,0, 0,1,0,0, 0,0,1,0, 0,0,0,1];
const direction = (m,[x,y,z]) => [0,1,2].map(i=>m[i]*x+m[4+i]*y+m[8+i]*z);
const point = (m,v) => add(direction(m,v),m.slice(12,15));
function mul(a,b) {
  const c=[];
  for(let j=0;j<16;j+=4) for(let i=0;i<4;i++)
    c.push(a[i]*b[j]+a[i+4]*b[j+1]+a[i+8]*b[j+2]+a[i+12]*b[j+3]);
  return c;
}
function rotation([x,y,z,w]) {
  return [1-2*(y*y+z*z),2*(x*y+w*z),2*(x*z-w*y),0,
          2*(x*y-w*z),1-2*(x*x+z*z),2*(y*z+w*x),0,
          2*(x*z+w*y),2*(y*z-w*x),1-2*(x*x+y*y),0,0,0,0,1];
}
function local(n) {
  if(n.matrix!==undefined) {
    const m=n.matrix;
    requirePart(!n.translation&&!n.rotation&&!n.scale&&vec(m,16)
      && m[3]===0 && m[7]===0 && m[11]===0 && m[15]===1);
    return m;
  }
  const t=n.translation??[0,0,0],r=n.rotation??[0,0,0,1],s=n.scale??[1,1,1];
  requirePart(vec(t,3)&&vec(r,4)&&vec(s,3)&&Math.abs(Math.hypot(...r)-1)<1e-4);
  const m=rotation(unit(r));
  for(let k=0;k<3;k++){
    for(let j=0;j<3;j++)m[4*k+j]*=s[k];
    m[12+k]=t[k];
  }
  return m;
}

// Use the GLB header's decoded length even when transport compression is enabled.
async function fetchGLB(url, signal) {
  const u=new URL(url,document.baseURI);
  requirePart(u.origin===location.origin && /^https?:$/.test(u.protocol)
    && !u.username && !u.password,'Use a local appliance model');
  const res=await fetch(u,{signal,redirect:'error',mode:'same-origin',credentials:'same-origin'});
  requirePart(res.ok && res.body,'Could not load the appliance model');
  const reader=res.body.getReader();
  let bytes=new Uint8Array(12),n=0;
  try {
    for(;;) {
      const {value,done}=await reader.read();
      if(done) break;
      let a=value;
      if(n<12) {
        const k=Math.min(12-n,a.length);
        bytes.set(a.subarray(0,k),n); n+=k; a=a.subarray(k);
        if(n===12) {
          const h=new DataView(bytes.buffer),len=h.getUint32(8,true);
          requirePart(h.getUint32(0,true)===0x46546c67 && h.getUint32(4,true)===2
            && len>=32 && len<=48*1024*1024 && len%4===0,'Invalid or oversized GLB');
          const b=new Uint8Array(len); b.set(bytes); bytes=b;
        }
      }
      requirePart(n+a.length<=bytes.length);
      bytes.set(a,n); n+=a.length;
    }
    requirePart(n===bytes.length && n>12,'Incomplete GLB');
    return bytes;
  } catch(error) {
    await reader.cancel().catch(()=>{}); throw error;
  } finally { reader.releaseLock(); }
}

function parse(bytes) {
  const header=new DataView(bytes.buffer),word=i=>header.getUint32(i,true);
  const jl=word(12),bin=28+jl;
  requirePart(jl>0 && jl<=4*1024*1024 && jl%4===0 && bin<=bytes.length &&
              word(16)===0x4e4f534a && word(bin-4)===0x004e4942 && word(bin-8)===bytes.length-bin);
  const gltf=JSON.parse(new TextDecoder('utf-8',{fatal:true}).decode(bytes.subarray(20,20+jl)));
  const len=gltf.buffers?.[0]?.byteLength;
  requirePart(gltf.asset?.version==='2.0' && gltf.buffers?.length===1 &&
    gltf.buffers[0].uri===undefined && int(len) && len>0 && bin+len<=bytes.length &&
    bytes.length-bin-len<4 && !gltf.images?.length && !gltf.textures?.length &&
    !gltf.skins?.length && !gltf.animations?.length && gltf.nodes?.length<=4096 &&
    gltf.meshes?.length<=4096 && gltf.accessors?.length<=24576 &&
    gltf.bufferViews?.length<=24576 && gltf.materials?.length<=256);
  const allowed=new Set(['KHR_materials_transmission','KHR_materials_ior','KHR_materials_specular',
    'KHR_materials_emissive_strength','KHR_materials_clearcoat','KHR_materials_anisotropy',
    'KHR_materials_volume']);
  for(const list of [gltf.extensionsUsed??[], gltf.extensionsRequired??[]])
    requirePart(Array.isArray(list) && list.every(k=>allowed.has(k)));
  // Rigid studio export uses float vec3s and unsigned triangle indices.
  function stream(index,attr) {
    const a=item(gltf.accessors,index),v=item(gltf.bufferViews,a.bufferView);
    const type=a.componentType, count=a.count;
    requirePart(!a.sparse && !a.normalized && !v.extensions && v.buffer===0 &&
      int(count) && count>0 && (attr ? a.type==='VEC3' && type===5126 :
      a.type==='SCALAR' && [5121,5123,5125].includes(type)));
    const T=attr?Float32Array:type===5121?Uint8Array:type===5123?Uint16Array:Uint32Array;
    const size=T.BYTES_PER_ELEMENT,chunk=attr?12:size;
    const off=v.byteOffset??0,delta=a.byteOffset??0,stride=v.byteStride??chunk;
    requirePart(int(off)&&int(v.byteLength)&&int(delta)&&int(stride)&&stride>=chunk &&
      stride<=252 && (attr || stride===size) && (off+delta)%size===0 && stride%size===0 &&
      off+v.byteLength<=len && delta+(count-1)*stride+chunk<=v.byteLength);
    return {count,step:stride/size,arr:new T(bytes.buffer,bin+off+delta,
      ((count-1)*stride+chunk)/size)};
  }
  return {gltf,stream};
}

function material(m) {
  const p=m.pbrMetallicRoughness??{},e=m.extensions??{};
  const color=p.baseColorFactor??[1,1,1,1],glow=m.emissiveFactor??[0,0,0];
  const power=e.KHR_materials_emissive_strength?.emissiveStrength??1;
  const metal=p.metallicFactor??1,rough=p.roughnessFactor??1;
  const glass=e.KHR_materials_transmission?.transmissionFactor??0;
  const ior=e.KHR_materials_ior?.ior??1.5;
  requirePart(vec(color,4)&&vec(glow,3)&&[...color,...glow,metal,rough,glass].every(
    v=>Number.isFinite(v)&&v>=0&&v<=1) && Number.isFinite(power)&&power>=0&&power<=200 &&
    Number.isFinite(ior)&&ior>=1&&ior<=3 && (m.alphaMode??'OPAQUE')==='OPAQUE');
  // Blender's procedural brushing is not stored in an untextured GLB.
  return {albedo:color.slice(0,3),glow:scale(glow,power),
    finish:[metal,metal>=.65 && rough===1 ? .34 : Math.max(.085,rough),glass,ior]};
}

// Baked mesh coordinates and joint axes both live in the exported Y-up frame.
// Pose matrices below are displacements from that common rest frame.
const yup=([x,y,z])=>[x,z,-y];
function partsFor(s) {
  const parts=new Map([['body',{name:'body',pivot:[0,0,0],bounds:[],move:I}]]);
  requirePart(Array.isArray(s?.joints)&&s.joints.length<=128);
  for(const j of s.joints) {
    requirePart(typeof j.part==='string'&&j.part.length>0&&j.part.length<96&&!parts.has(j.part)
      && typeof j.parent==='string' && vec(j.pivot_mm,3) && vec(j.axis,3) &&
      ['hinge','slide'].includes(j.kind) && vec(j.limits,2) && j.limits[0]<=0 && j.limits[1]>=0);
    const hinge=j.kind==='hinge',limits=hinge?j.limits.slice():j.limits.map(v=>v/1000);
    requirePart(limits.every(x=>Math.abs(x)<(hinge?1e4:5)));
    parts.set(j.part,{name:j.part,parent:j.parent,hinge,limits,bounds:[],move:I,
      pivot:yup(j.pivot_mm).map(v=>v/1000),axis:unit(yup(j.axis))});
  }
  return parts;
}

function setPose(parts,order,q) {
  requirePart(q && typeof q==='object' && !Array.isArray(q),'Expected an assembly pose');
  const requested=new Map(Object.entries(q));
  for(const [k,value] of requested){
    const p=parts.get(k);
    requirePart(p?.limits && Number.isFinite(value) && value>=p.limits[0] && value<=p.limits[1],
                'Joint value outside the assembly limits');
  }
  for(const p of order) {
    if(!p.parent)continue;
    const v=requested.get(p.name)??0;
    const m=p.hinge?rotation([...scale(p.axis,Math.sin(v*.5)),Math.cos(v*.5)]):I.slice();
    m.splice(12,3,...(p.hinge?sub(p.pivot,direction(m,p.pivot)):scale(p.axis,v)));
    p.move=mul(parts.get(p.parent).move,m);
  }
}

function box(){
  const lo=[Infinity,Infinity,Infinity],hi=[-Infinity,-Infinity,-Infinity];
  return {lo,hi,include(x,y,z){
    lo[0]=Math.min(lo[0],x); lo[1]=Math.min(lo[1],y); lo[2]=Math.min(lo[2],z);
    hi[0]=Math.max(hi[0],x); hi[1]=Math.max(hi[1],y); hi[2]=Math.max(hi[2],z);
  }};
}
function appendGeometry(out,{matrix:m,pos,normal,indices,part}) {
  const a=m.slice(0,3),b=m.slice(4,7),c=m.slice(8,11);
  const u=cross(b,c),v=cross(c,a),w=cross(a,b),det=dot(a,u);
  requirePart(Number.isFinite(det)&&Math.abs(det)>1e-17);
  const sign=Math.sign(det),bounds=box(),start=out.v;
  const p=pos.arr,n=normal.arr;
  for(let i=0,j=0,k=0;i<pos.count;i++,j+=pos.step,k+=normal.step){
    const x=p[j],y=p[j+1],z=p[j+2],nx=n[k],ny=n[k+1],nz=n[k+2];
    const X=m[0]*x+m[4]*y+m[8]*z+m[12],Y=m[1]*x+m[5]*y+m[9]*z+m[13],
          Z=m[2]*x+m[6]*y+m[10]*z+m[14];
    const A=u[0]*nx+v[0]*ny+w[0]*nz,B=u[1]*nx+v[1]*ny+w[1]*nz,
          C=u[2]*nx+v[2]*ny+w[2]*nz;
    const len=Math.sqrt(A*A+B*B+C*C);
    requirePart(Math.max(Math.abs(X),Math.abs(Y),Math.abs(Z))<10 &&
      Number.isFinite(len)&&len>1e-20,'Invalid position or normal');
    const q=out.vertices, off=6*out.v++,f=sign/len;
    q[off]=X; q[off+1]=Y; q[off+2]=Z; q[off+3]=A*f; q[off+4]=B*f; q[off+5]=C*f;
    bounds.include(X,Y,Z);
  }
  for(let i=0;i<indices.count;i++){
    const index=indices.arr[i]; requirePart(index<pos.count);
    out.indices[out.i++]=start+index;
  }
  for(let i=0;i<8;i++)part.bounds.push([0,1,2].map(k=>(i&(1<<k)?bounds.hi:bounds.lo)[k]));
}

function assembly(bytes,spec) {
  const {gltf:d,stream}=parse(bytes);
  const parts=partsFor(spec),order=[],groups=new Map(),seen=new Set();
  let total=0,tri=0,meshes=0;
  function visit(id,parent,owner,depth) {
    requirePart(depth<=40&&!seen.has(id));seen.add(id);
    const n=item(d.nodes,id),m=mul(parent,local(n));
    requirePart(m.every(Number.isFinite)&&!n.extensions&&n.skin===undefined&&!n.weights);
    if(n.mesh===undefined) {
      const part=parts.get(n.extras?.part??n.name);
      requirePart(part && part.parent===owner?.name && !part.seen &&
        m.slice(0,12).every((x,i)=>Math.abs(x-I[i])<1e-6) &&
        part.pivot.every((x,i)=>Math.abs(x-m[12+i])<2e-6),'Joint tree differs from assembly');
      part.seen=true; order.push(part);owner=part;
    } else {
      requirePart(owner && n.extras?.group===owner.name && !n.children?.length,
                  'Mesh assigned to a different part');
      const mesh=item(d.meshes,n.mesh);
      requirePart(Array.isArray(mesh.primitives)&&mesh.primitives.length>0);
      for(const prim of mesh.primitives) {
        requirePart(++meshes<=8192 && (prim.mode??4)===4 && !prim.targets && !prim.extensions);
        const pos=stream(prim.attributes.POSITION,true),normal=stream(prim.attributes.NORMAL,true),
              indices=stream(prim.indices,false);
        total+=pos.count; tri+=indices.count/3;
        requirePart(total<=1600000 && tri<=2600000 && indices.count%3===0 &&
          pos.count===normal.count,'Invalid or oversized appliance mesh');
        // Each group uses one pivot and one material, regardless of object count.
        const mat=item(d.materials,prim.material),key=prim.material*256+order.indexOf(owner);
        let batch=groups.get(key);
        if(!batch) {
          batch={part:owner,mat:material(mat),sources:[],v:0,i:0};
          groups.set(key,batch);
        }
        batch.v+=pos.count; batch.i+=indices.count;
        batch.sources.push({matrix:m,pos,normal,indices,part:owner});
      }
    }
    requirePart(n.children===undefined||Array.isArray(n.children));
    for(const child of n.children??[])visit(child,m,owner,depth+1);
  }
  const roots=item(d.scenes,d.scene??0).nodes;
  requirePart(Array.isArray(roots)&&roots.length===1);
  visit(roots[0],I,null,0);
  requirePart(order.length===parts.size && seen.size===d.nodes.length && total>0,
              'Missing geometry or parts');
  const batches=[...groups.values()];
  for(const batch of batches){
    batch.vertices=new Float32Array(6*batch.v);
    batch.indices=new Uint32Array(batch.i);
    batch.v=batch.i=0;
    for(const piece of batch.sources)appendGeometry(batch,piece);
    delete batch.sources;
  }
  return {parts,order,batches};
}

function projected(points,center,axis) {
  let lo=Infinity,hi=-Infinity;
  const offset=dot(center,axis);
  for(const p of points) {
    const d=dot(p,axis)-offset;
    lo=Math.min(lo,d);hi=Math.max(hi,d);
  }
  return [lo,hi];
}
function extent(order) {
  const bounds=box(),points=[];
  for(const p of order)for(const c of p.bounds){
    const t=point(p.move,c);
    bounds.include(...t);points.push(t);
  }
  const {lo,hi}=bounds,center=scale(add(hi,lo),.5);
  const size=sub(hi,lo),span=Math.max(...size);
  requirePart(Math.min(...size)>.0001 && span<20);
  const floor=box();
  for(const v of points)if(v[1]<lo[1]+span*.032)floor.include(...v);
  const foot=scale(add(floor.lo,floor.hi),.5);
  foot[1]=lo[1]-.0002*span;
  const contact=[0,2].map(k=>Math.max(.02*span,(floor.hi[k]-floor.lo[k])*.5));
  return {points,center,size,span,foot,contact};
}

function viewMatrix(eye,right,up,forward) {
  return [right[0],up[0],forward[0],0,right[1],up[1],forward[1],0,
    right[2],up[2],forward[2],0,-dot(eye,right),-dot(eye,up),-dot(eye,forward),1];
}
function camera(state,frame,aspect) {
  const {yaw,pitch,zoom}=state,{center,points,span}=frame;
  const axis=[Math.sin(yaw)*Math.cos(pitch),Math.sin(pitch),Math.cos(yaw)*Math.cos(pitch)];
  const right=unit(cross([0,1,0],axis)),up=cross(axis,right);
  const tan=.270;
  let d=0;
  const offsets=[dot(center,right),dot(center,up),dot(center,axis)];
  for(const p of points){
    const x=Math.abs(dot(p,right)-offsets[0]),y=Math.abs(dot(p,up)-offsets[1]);
    d=Math.max(d,dot(p,axis)-offsets[2]+1.16*Math.max(x/aspect,y)/tan);
  }
  d=Math.max(.91*span,d/zoom);
  const near=.009*span,far=d+8*span,eye=add(center,scale(axis,d));
  const proj=[1/(tan*aspect),0,0,0, 0,1/tan,0,0, 0,0,(far+near)/(near-far),-1,
              0,0,2*far*near/(near-far),0];
  return {eye,right,up,vp:mul(proj,viewMatrix(eye,right,up,axis))};
}
const sun=unit([-.88,1.42,.96]);
function lightMatrix({points,center,span}) {
  const r=unit(cross([0,1,0],sun)),u=cross(sun,r);
  const [xmin,xmax]=projected(points,center,r),[ymin,ymax]=projected(points,center,u);
  const eye=add(center,add(scale(r,(xmin+xmax)*.5),scale(u,(ymin+ymax)*.5)));
  const sx=2/(xmax-xmin+.12*span),sy=2/(ymax-ymin+.12*span);
  return mul([sx,0,0,0,0,sy,0,0,0,0,-1/span,0,0,0,0,1],viewMatrix(eye,r,u,sun));
}

const vertex=`#version 300 es
layout(location=0) in vec3 position;
layout(location=1) in vec3 normal;
uniform mat4 move, vp;
out vec3 P,N;
void main(){
  vec4 p=move*vec4(position,1.);
  P=p.xyz; N=mat3(move)*normal;
  gl_Position=vp*p;
}`;
const depthOnly=`#version 300 es
precision highp float;
void main(){}`;
const fragment=`#version 300 es
precision highp float;
precision highp sampler2DShadow;
in vec3 P,N;
out vec4 color;
uniform vec3 eye, rightDir, upDir, key, albedo, glow, foot;
uniform vec4 finish;
uniform vec2 contact;
uniform float span;
uniform bool floorPass;
uniform mat4 lightVP;
uniform sampler2DShadow shadows;
uniform sampler2D behind;

vec3 encodeRGB(vec3 v) {
  v=clamp(v,0.,1.);
  return mix(12.92*v,1.055*pow(v,vec3(1./2.4))-.055,greaterThan(v,vec3(.0031308)));
}
vec3 decodeRGB(vec3 v) {
  return mix(v/12.92,pow((v+.055)/1.055,vec3(2.4)),greaterThan(v,vec3(.04045)));
}
vec3 tone(vec3 x){
  return clamp(x*(2.51*x+.03)/(x*(2.43*x+.59)+.14),0.,1.);
}
float visible(vec3 p,float NoL,float radius){
  vec3 s=(lightVP*vec4(p,1.)).xyz*.5+.5;
  if(any(lessThan(s,vec3(.003)))||any(greaterThan(s,vec3(.997))))return 1.;
  s.z-=.00027+.00068*(1.-NoL);
  float x=texture(shadows,s);
  vec2 a=vec2(.87,.24);
  for(int i=0;i<8;i++) {
    x+=texture(shadows,vec3(s.xy+a*radius*(.44+.11*float(i)),s.z));
    a=mat2(-.7374,.6755,-.6755,-.7374)*a;
  }
  return x/9.;
}
// Angular rectangular light sources give edges and radiused parts visible form.
float strip(vec3 r,vec3 axis,vec2 halfSize,float softness) {
  vec3 z=normalize(axis),x=normalize(cross(vec3(0,1,0),z)),y=cross(z,x);
  float d=dot(z,r);
  vec2 e=abs(vec2(dot(x,r),dot(y,r)))/max(.01,d)-halfSize;
  return smoothstep(.10,.30,d)*(1.-smoothstep(-softness,softness,max(e.x,e.y)));
}
vec3 studio(vec3 R,float r,float lit) {
  float b=.052+.50*r+.67*r*r;
  vec3 warm=vec3(1.,.95,.89),cool=vec3(.84,.92,1.);
  vec3 sky=mix(vec3(.075,.071,.069),vec3(.49,.51,.54),smoothstep(-.37,.32,R.y));
  vec3 boxes=warm*strip(R,key,vec2(.48,.61),b)*3.5*lit
      +cool*strip(R,vec3(1.22,.09,.59),vec2(.105,.70),b)*2.2
      +warm*strip(R,vec3(.62,.70,-1.13),vec2(.72,.14),b)*3.1
      +cool*strip(R,vec3(-1.8,-.07,-.19),vec2(.112,.69),b)*1.75
      +warm*strip(R,vec3(.01,1.,.12),vec2(.53,.40),b)*1.30;
  float wash=.12+.08*cos(4.*atan(R.x,R.z)+1.2);
  return sky+vec3(wash)*(1.-abs(R.y))+boxes*(1.-.88*r*r);
}
void main(){
  if(floorPass){
    vec2 dx=P.xz-foot.xz;
    float w=length(dx)/span;
    float ao=exp(-dot(dx/contact,dx/contact)*.75);
    float shadow=1.-visible(P,.8,.007);
    float wash=(1.-smoothstep(.18,1.48,w))*(.24-.31*shadow)-.66*ao;
    color=vec4((vec3(40.,40.,39.)/255.)*(1.+wash),1.);
    return;
  }
  vec3 n=normalize(N),v=normalize(eye-P);
  if(dot(n,v)<0.)n=-n;
  float metal=finish.x,rough=finish.y,glass=finish.z,eta=finish.w;
  float nl=max(0.,dot(n,key)),nv=max(dot(n,v),0.);
  float vis=visible(P,nl,.00135);
  float lift=smoothstep(0.,.055,(P.y-foot.y)/span);
  float side=max(0.,dot(n,normalize(vec3(.9,.40,.28))));
  float rim=max(0.,dot(n,normalize(vec3(.58,.35,-1.1))));
  vec3 fill=mix(vec3(.106,.099,.095),vec3(.37,.405,.46),n.y*.5+.5);
  vec3 light=fill+vec3(1.08,1.025,.96)*nl*(.12+.88*vis)
       +vec3(.24,.26,.30)*side+vec3(.64,.62,.59)*rim;
  vec3 R=reflect(-v,n);
  vec3 env=studio(R,rough,mix(.36,1.,vis));
  float f=(eta-1.)/(eta+1.);
  vec3 f0=mix(vec3(f*f),albedo,metal);
  vec3 F=f0+(max(vec3(1.-rough),f0)-f0)*pow(1.-min(nv,1.),5.);
  vec3 diffuse=albedo*light*(1.-metal)*(1.-F);
  vec3 glossy=env*F;
  vec3 result=tone(.88*(diffuse+glossy)*mix(.57,1.,lift)+glow);
  if(glass>0.){
    // Thin screen-space transmission. Composite from the opaque pass in linear RGB.
    vec2 dims=vec2(textureSize(behind,0));
    vec2 bend=vec2(dot(n,rightDir),dot(n,upDir))*(eta-1.)*.037*min(dims.x,dims.y);
    vec3 scene=decodeRGB(texture(behind,(gl_FragCoord.xy-bend)/dims).rgb);
    vec3 pass=scene*mix(vec3(1.),albedo,.18)*(1.-F)+tone(.70*glossy);
    result=mix(result,pass,glass);
  }
  color=vec4(encodeRGB(result),1.);
}`;

function renderer(gl,batches,cleanup){
  const G=gl;
  function allocate(kind){
    const v=G['create'+kind]();
    requirePart(v,'WebGL allocation failed');
    cleanup.push(()=>G['delete'+kind](v));
    return v;
  }
  function program(fs,names){
    const p=allocate('Program');
    for(const [type,src] of [[G.VERTEX_SHADER,vertex],[G.FRAGMENT_SHADER,fs]]){
      const s=G.createShader(type);
      requirePart(s,'WebGL is unavailable');
      try{
        G.shaderSource(s,src); G.compileShader(s);
        if(!G.getShaderParameter(s,G.COMPILE_STATUS))
          throw new Error('Could not compile studio shading. '+G.getShaderInfoLog(s));
        G.attachShader(p,s);
      }finally{G.deleteShader(s);}
    }
    G.linkProgram(p);
    if(!G.getProgramParameter(p,G.LINK_STATUS))
      throw new Error('Could not link studio lighting. '+G.getProgramInfoLog(p));
    const uniforms=Object.fromEntries(names.split(' ').map(k=>[k,G.getUniformLocation(p,k)]));
    return {p,...uniforms};
  }
  const depth=program(depthOnly,'move vp');
  const room=program(fragment,'move vp eye rightDir upDir key albedo glow foot contact finish span floorPass lightVP shadows behind');
  function buffer(b){
    const vao=allocate('VertexArray');
    G.bindVertexArray(vao);
    G.bindBuffer(G.ARRAY_BUFFER,allocate('Buffer'));
    G.bufferData(G.ARRAY_BUFFER,b.vertices,G.STATIC_DRAW);
    for(let i=0;i<2;i++){
      G.enableVertexAttribArray(i);
      G.vertexAttribPointer(i,3,G.FLOAT,false,24,12*i);
    }
    G.bindBuffer(G.ELEMENT_ARRAY_BUFFER,allocate('Buffer'));
    G.bufferData(G.ELEMENT_ARRAY_BUFFER,b.indices,G.STATIC_DRAW);
    b.vao=vao; b.count=b.indices.length;
    delete b.vertices; delete b.indices;
    return b;
  }
  const ground=buffer({vertices:new Float32Array([-1,0,-1,0,1,0,-1,0,1,0,1,0,
        1,0,1,0,1,0,1,0,-1,0,1,0]),indices:new Uint32Array([0,1,2,0,2,3])});
  const solid=[],glass=[];
  for(const b of batches)(b.mat.finish[2]>0?glass:solid).push(buffer(b));
  G.bindVertexArray(null);
  function texture(unit){
    const tex=allocate('Texture');
    G.activeTexture(G.TEXTURE0+unit); G.bindTexture(G.TEXTURE_2D,tex);
    for(const p of [G.TEXTURE_WRAP_S,G.TEXTURE_WRAP_T])G.texParameteri(G.TEXTURE_2D,p,G.CLAMP_TO_EDGE);
    for(const p of [G.TEXTURE_MIN_FILTER,G.TEXTURE_MAG_FILTER])G.texParameteri(G.TEXTURE_2D,p,G.LINEAR);
    return tex;
  }
  const size=1024,shadow=texture(0);
  G.texStorage2D(G.TEXTURE_2D,1,G.DEPTH_COMPONENT24,size,size);
  G.texParameteri(G.TEXTURE_2D,G.TEXTURE_COMPARE_MODE,G.COMPARE_REF_TO_TEXTURE);
  G.texParameteri(G.TEXTURE_2D,G.TEXTURE_COMPARE_FUNC,G.LEQUAL);
  const fbo=allocate('Framebuffer');
  G.bindFramebuffer(G.FRAMEBUFFER,fbo);
  G.framebufferTexture2D(G.FRAMEBUFFER,G.DEPTH_ATTACHMENT,G.TEXTURE_2D,shadow,0);
  G.drawBuffers([G.NONE]); G.readBuffer(G.NONE);
  requirePart(G.checkFramebufferStatus(G.FRAMEBUFFER)===G.FRAMEBUFFER_COMPLETE,
              'Could not allocate shadow buffer');
  G.bindFramebuffer(G.FRAMEBUFFER,null);
  const behind=texture(1);
  G.texImage2D(G.TEXTURE_2D,0,G.RGBA8,1,1,0,G.RGBA,G.UNSIGNED_BYTE,null);
  let copiedW=0,copiedH=0,previous=null,light;
  G.enable(G.DEPTH_TEST); G.disable(G.CULL_FACE); G.disable(G.BLEND);
  G.useProgram(room.p); G.uniform1i(room.shadows,0); G.uniform1i(room.behind,1);
  G.uniform3fv(room.key,sun);
  function draw(p,b,m){
    G.uniformMatrix4fv(p.move,false,m);
    G.bindVertexArray(b.vao);
    G.drawElements(G.TRIANGLES,b.count,G.UNSIGNED_INT,0);
  }
  function shade(b){
    G.uniform3fv(room.albedo,b.mat.albedo); G.uniform3fv(room.glow,b.mat.glow);
    G.uniform4fv(room.finish,b.mat.finish); draw(room,b,b.part.move);
  }
  return (frame,state)=>{
    const w=G.drawingBufferWidth,h=G.drawingBufferHeight;
    requirePart(w>0&&h>0&&!G.isContextLost(),'Graphics context unavailable');
    if(frame!==previous){
      light=lightMatrix(frame);
      G.bindFramebuffer(G.FRAMEBUFFER,fbo);
      G.viewport(0,0,size,size); G.clear(G.DEPTH_BUFFER_BIT);
      G.useProgram(depth.p); G.uniformMatrix4fv(depth.vp,false,light);
      G.enable(G.POLYGON_OFFSET_FILL); G.polygonOffset(1.2,1.5);
      for(const b of solid)draw(depth,b,b.part.move);
      G.disable(G.POLYGON_OFFSET_FILL);
      G.bindFramebuffer(G.FRAMEBUFFER,null);
      previous=frame;
    }
    const {vp,eye,right,up}=camera(state,frame,w/h);
    G.viewport(0,0,w,h);
    G.clearColor(40/255,40/255,39/255,1);
    G.clear(G.COLOR_BUFFER_BIT|G.DEPTH_BUFFER_BIT); G.useProgram(room.p);
    G.uniformMatrix4fv(room.vp,false,vp); G.uniformMatrix4fv(room.lightVP,false,light);
    G.uniform3fv(room.eye,eye); G.uniform3fv(room.rightDir,right); G.uniform3fv(room.upDir,up);
    G.uniform3fv(room.foot,frame.foot);G.uniform2fv(room.contact,frame.contact);
    G.uniform1f(room.span,frame.span);
    if(eye[1]>frame.foot[1]){
      G.uniform1i(room.floorPass,1);
      const d=frame.span*3;
      draw(room,ground,[d,0,0,0, 0,1,0,0, 0,0,d,0, ...frame.foot,1]);
    }
    G.uniform1i(room.floorPass,0);
    for(const b of solid)shade(b);
    if(glass.length) {
      G.activeTexture(G.TEXTURE1);G.bindTexture(G.TEXTURE_2D,behind);
      if(copiedW!==w||copiedH!==h){
        G.texImage2D(G.TEXTURE_2D,0,G.RGBA8,w,h,0,G.RGBA,G.UNSIGNED_BYTE,null);
        copiedW=w; copiedH=h;
      }
      G.copyTexSubImage2D(G.TEXTURE_2D,0,0,0,0,0,w,h);
      for(const b of glass)shade(b);
    }
    G.bindVertexArray(null);
  };
}

// One canvas per assembly. Frame updates coalesce, and a stationary assembly
// consumes no animation loop. The host may cancel a download or discard the view.
export async function mount(canvas,glbURL,spec,options={}) {
  const {signal}=options;
  function check(){
    if(signal?.aborted)throw new DOMException('Model load cancelled','AbortError');
  }
  check();
  const {parts,order,batches}=assembly(await fetchGLB(glbURL,signal),spec);
  check();
  // Glass reads the opaque studio back into RGBA8. Use the same component set on the canvas.
  const gl=canvas.getContext('webgl2',{alpha:true,antialias:true,depth:true,
    stencil:false,preserveDrawingBuffer:false});
  requirePart(gl,'This device needs WebGL 2 for the interactive model');
  const cleanup=[],pointers=new Map();
  let closed=false,animation=0;
  function listen(element,type,handler,config){
    element.addEventListener(type,handler,config);
    cleanup.push(()=>element.removeEventListener(type,handler,config));
  }
  function dispose(){
    if(closed)return;
    closed=true;
    cancelAnimationFrame(animation);
    for(const id of pointers.keys())if(canvas.hasPointerCapture(id))canvas.releasePointerCapture(id);
    pointers.clear();
    gl.useProgram(null);gl.bindVertexArray(null);
    gl.bindBuffer(gl.ARRAY_BUFFER,null);gl.bindFramebuffer(gl.FRAMEBUFFER,null);
    for(const release of cleanup.reverse())release();
    cleanup.length=0;
    if(!gl.isContextLost())gl.getExtension('WEBGL_lose_context')?.loseContext();
  }
  try {
    let frame=extent(order);
    const {size}=frame;
    // Match the cover view. Rotation and reset then stay centered on the active assembly.
    const [yaw,pitch]=({
      kettle_bke820_us:[69,20], toaster_hd2581_01:[30,25], microwave_jvm3160:[23,13],
      rice_cooker_ns_tsc10:[23,29], fan_jllds01xy:[34,21], blender_ksb4027:[-42,18]
    })[spec.id]??[23,size[1]>1.8*Math.max(size[0],size[2]) ? 12 : 22];
    const initial={yaw:yaw*Math.PI/180,pitch:pitch*Math.PI/180,zoom:1};
    const state={...initial};
    const render=renderer(gl,batches,cleanup);
    function draw(){
      animation=0;
      if(closed)return;
      const w=canvas.clientWidth||320,h=canvas.clientHeight||320;
      const ratio=Math.min(2,window.devicePixelRatio||1,2048/Math.max(w,h),
                           Math.sqrt(2450000/(w*h)));
      const width=Math.max(1,Math.round(w*ratio)),height=Math.max(1,Math.round(h*ratio));
      if(canvas.width!==width)canvas.width=width;
      if(canvas.height!==height)canvas.height=height;
      render(frame,state);
    }
    function queue(){
      if(!closed&&!animation)animation=requestAnimationFrame(()=>{
        try{draw();}
        catch(error){dispose();options.onError?.(error);}
      });
    }
    function reset(){Object.assign(state,initial);queue();}
    function pose(q={}){
      if(closed)return;
      setPose(parts,order,q);
      frame=extent(order);queue();
    }
    function orbit(dx,dy){
      state.yaw=(state.yaw+dx)%(Math.PI*2);
      state.pitch=clamp(state.pitch+dy,-1.42,1.42);
      queue();
    }
    function zoom(factor){
      state.zoom=clamp(state.zoom*factor,.42,4);
      queue();
    }
    for(const [k,v] of [['tabindex','0'],['aria-label','3D assembly. Arrow keys orbit, plus and minus zoom, Home resets the view.']]){
      if(!canvas.hasAttribute(k)){
        canvas.setAttribute(k,v);
        cleanup.push(()=>canvas.removeAttribute(k));
      }
    }
    const touch=canvas.style.touchAction;
    canvas.style.touchAction='none';
    cleanup.push(()=>{canvas.style.touchAction=touch;});
    listen(canvas,'keydown',e=>{
      if(e.altKey||e.metaKey||e.ctrlKey)return;
      switch(e.key){
        case 'ArrowLeft':orbit(-.12,0);break;
        case 'ArrowRight':orbit(.12,0);break;
        case 'ArrowUp':orbit(0,.12);break;
        case 'ArrowDown':orbit(0,-.12);break;
        case '+':case '=':zoom(1.16);break;
        case '-':case '−':case '_':zoom(1/1.16);break;
        case 'Home':case '0':reset();break;
        default:return;
      }
      e.preventDefault();e.stopPropagation();
    });
    listen(canvas,'wheel',e=>{
      if(e.metaKey||e.ctrlKey)return;
      e.preventDefault();
      const unit=e.deltaMode===0?1:e.deltaMode===1?16:canvas.clientHeight;
      zoom(Math.exp(clamp(-e.deltaY*unit*.0015,-.45,.45)));
    },{passive:false});
    listen(canvas,'dblclick',reset);
    listen(canvas,'pointerdown',e=>{
      if(e.button!==0||pointers.size===2)return;
      canvas.setPointerCapture(e.pointerId);
      pointers.set(e.pointerId,[e.clientX,e.clientY]);
      canvas.focus({preventScroll:true});
    });
    listen(canvas,'pointermove',e=>{
      const last=pointers.get(e.pointerId);
      if(!last)return;
      const now=[e.clientX,e.clientY];
      pointers.set(e.pointerId,now);
      if(pointers.size===1){
        const k=3.3/Math.max(120,Math.min(canvas.clientWidth,canvas.clientHeight));
        orbit((last[0]-now[0])*k,(now[1]-last[1])*k);
      } else {
        const other=[...pointers.values()].find(v=>v!==now);
        const d=p=>Math.hypot(other[0]-p[0],other[1]-p[1]);
        if(d(last)>2&&d(now)>2)zoom(d(now)/d(last));
      }
    });
    for(const type of ['pointercancel','pointerup','lostpointercapture'])
      listen(canvas,type,e=>pointers.delete(e.pointerId));
    if(typeof ResizeObserver!=='undefined'){
      const observer=new ResizeObserver(queue);observer.observe(canvas);
      cleanup.push(()=>observer.disconnect());
    }
    listen(window,'resize',queue);
    listen(canvas,'webglcontextlost',dispose);
    if(signal)listen(signal,'abort',dispose,{once:true});
    check();
    draw();
    requirePart(gl.getError()===gl.NO_ERROR,'Could not draw the appliance model');
    return {dispose,reset,pose};
  }catch(error){dispose();throw error;}
}
