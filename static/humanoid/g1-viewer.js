// LeapSim G1 player. The included mesh is derived from MuJoCo Menagerie.
// Preserve LICENSE-G1.txt alongside the mesh. All distances are metres.
const baseMesh = new URL('./g1.mesh.gz', import.meta.url);
const PI=Math.PI, clamp=(x,a,b)=>Math.max(a,Math.min(x,b));
const dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
const unit=a=>{const s=Math.hypot(...a);return a.map(v=>v/s)};
const cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
const plus=(a,b,s=1)=>a.map((v,k)=>v+s*b[k]);
const frame=(target,eye,front,right,up,tangent,aspect)=>{
  const a=right.map(n=>n/(tangent*aspect)),b=up.map(n=>n/tangent);
  const n=.08,f=40,s=-(f+n)/(f-n),z=front.map(v=>s*v);
  return new Float32Array([
    a[0],b[0],z[0],-front[0],a[1],b[1],z[1],-front[1],a[2],b[2],z[2],-front[2],
    -dot(a,eye),-dot(b,eye),-dot(z,eye)-2*f*n/(f-n),dot(front,eye)]);
};

async function file(url,magic,signal) {
  let bytes;
  if(url instanceof ArrayBuffer)bytes=url;
  else if(ArrayBuffer.isView(url))bytes=url.buffer.slice(url.byteOffset,url.byteOffset+url.byteLength);
  else {
    const response=await fetch(url,{signal});
    if(!response.ok)throw new Error('Replay asset unavailable ('+response.status+').');
    bytes=await response.arrayBuffer();
  }
  if(new Uint8Array(bytes,0,1)[0]===31){
    if(!globalThis.DecompressionStream)throw new Error('This browser cannot decompress the G1 replay.');
    bytes=await new Response(new Blob([bytes]).stream().pipeThrough(new DecompressionStream('gzip'))).arrayBuffer();
  }
  const text=new TextDecoder();
  if(text.decode(new Uint8Array(bytes,0,8))!==magic)throw new Error('Unexpected G1 asset type.');
  const n=new DataView(bytes).getUint32(8,true);
  const meta=JSON.parse(text.decode(new Uint8Array(bytes,12,n)));
  return {meta,bytes,start:n+12};
}
async function geometry(url,signal) {
  const {meta:m,bytes,start}=await file(url,'G1MESH01',signal);
  const count=m.triangles*3, offset=start+12*m.vertices;
  if(m.bodies.length>64||count<3||bytes.byteLength!==offset+count*m.indexBytes)throw new Error('Invalid G1 geometry.');
  const deltas=m.indexBytes===2?new Int16Array(bytes,offset):new Int32Array(bytes,offset);
  const indices=new Uint32Array(count);
  for(let i=0,v=0;i<count;i++){
    v+=deltas[i];
    if(v<0||v>=m.vertices)throw new Error('G1 mesh index exceeds vertex range.');
    indices[i]=v;
  }
  return {m,vertices:new Uint8Array(bytes,start,m.vertices*12),indices};
}
async function samples(url,signal){
  const {meta:m,bytes,start}=await file(url,'G1POSE01',signal);
  const times=new Float64Array(bytes,start,m.frames);
  const rows=new Float32Array(bytes,start+8*m.frames);
  if(m.frames<1||times[0]!==0||rows.length!==m.frames*m.bodies.length*7||
      !times.every((t,i)=>Number.isFinite(t)&&(i===0||times[i-1]<t))||!rows.every(Number.isFinite))
    throw new Error('Invalid G1 motion samples.');
  return {m,times,rows,duration:times[m.frames-1]};
}
function match(mesh,track) {
  if(JSON.stringify(mesh.m.bodies)!==JSON.stringify(track.m.bodies))
    throw new Error('The replay and the G1 mesh have different body order.');
  const k=mesh.m.bodies.findIndex(s=>s.endsWith('pelvis'));
  if(k<0)throw new Error('The replay is missing its root.');
  // Camera motion alone is filtered. Body positions stay at the measured samples.
  const {rows,times}=track, stride=track.m.bodies.length*7;
  const joints=['knee','ankle_roll'].map(part=>['left','right'].map(
    side=>mesh.m.bodies.indexOf(side+'_'+part+'_link')));
  if(joints.flat().some(id=>id<0))throw new Error('Missing knee or ankle bodies.');
  const floor=track.m.floor;
  const raw=Array.from(times,(_,i)=>{
    const base=i*stride,p=base+k*7;
    const z=rows[p+2]-floor;
    const center=[rows[p],rows[p+1],floor+clamp(.66+.50*(z-.77),.34,.80),clamp((.58-z)/.35,0,1)];
    // Joint cameras follow the midpoint of the paired articulated links.
    for(const [left,right] of joints){
      const a=base+7*left,b=base+7*right;
      for(let j=0;j<3;j++)center.push((rows[a+j]+rows[b+j])*.5);
      center.push(Math.hypot(rows[a]-rows[b],rows[a+1]-rows[b+1],rows[a+2]-rows[b+2]));
    }
    center[8]+=.045;
    center[10]=Math.max(floor+.125,center[10]+.064);
    return center;
  });
  track.centers=Array.from(times,(t,i)=>{
    let weight=0,first=i;
    const filtered=new Array(12).fill(0);
    while(first>0 && t-times[first-1]<.18)first--;
    for(let j=first;j<times.length && times[j]-t<.18;j++){
      const a=Math.exp(-((times[j]-t)**2)/.007);
      for(let q=0;q<filtered.length;q++)filtered[q]+=a*raw[j][q];
      weight+=a;
    }
    return filtered.map(v=>v/weight);
  });
  return track;
}

function pose(track,time,out){
  const {times,rows,centers}=track;
  let a=0,b=times.length;
  while(a+1<b){const mid=(a+b)>>1;if(times[mid]<=time+1e-10)a=mid;else b=mid}
  b=Math.min(b,times.length-1);
  const u=a===b?0:clamp((time-times[a])/(times[b]-times[a]),0,1);
  const n=track.m.bodies.length;
  for(let j=0;j<n;j++){
    const p=(a*n+j)*7,q=(b*n+j)*7;
    let d=rows[p+3]*rows[q+3]+rows[p+4]*rows[q+4]+rows[p+5]*rows[q+5]+rows[p+6]*rows[q+6];
    const sign=d<0?-1:1;d=Math.min(1,Math.abs(d));
    const omega=Math.acos(d),den=Math.sin(omega);
    let s=d>.9995?1-u:Math.sin((1-u)*omega)/den;
    let t=sign*(d>.9995?u:Math.sin(u*omega)/den);
    let w=rows[p+3]*s+rows[q+3]*t,x=rows[p+4]*s+rows[q+4]*t;
    let y=rows[p+5]*s+rows[q+5]*t,z=rows[p+6]*s+rows[q+6]*t;
    const inv=1/Math.hypot(w,x,y,z);
    x*=inv;y*=inv;z*=inv;w*=inv;
    const i=j*16;
    out[i]=1-2*(y*y+z*z); out[i+1]=2*(x*y+w*z); out[i+2]=2*(x*z-w*y); out[i+3]=0;
    out[i+4]=2*(x*y-w*z); out[i+5]=1-2*(x*x+z*z); out[i+6]=2*(y*z+w*x);out[i+7]=0;
    out[i+8]=2*(x*z+w*y);out[i+9]=2*(y*z-w*x);out[i+10]=1-2*(x*x+y*y);out[i+11]=0;
    for(let c=0;c<3;c++)out[i+12+c]=rows[p+c]+u*(rows[q+c]-rows[p+c]);
    out[i+15]=1;
  }
  return {frame:a,center:centers[a].map((v,j)=>v+u*(centers[b][j]-v))};
}

const HEADER=`#version 300 es
precision highp float;
precision highp int;
`;
const RIG=`
layout(location=0) in vec3 position;
layout(location=1) in vec4 surface;
layout(location=2) in vec2 slot;
uniform mat4 bone[64];
uniform float scale;
uniform float floorZ;
`;
const STUDIO=`
uniform vec3 eye,front,right,up,center,lightDir;
uniform vec2 screen;
uniform float floorZ;
uniform sampler2D castMap;
uniform vec3 reflectEye;
const vec3 vertical=vec3(0,0,1);
float sq(float a){return a*a;}
float grain(vec2 uv){return fract(52.982*fract(dot(uv,vec2(.06711056,.00583715))))-.5;}
vec2 shadowUV(vec3 p){
  return (p.xy-center.xy-(p.z-floorZ)*lightDir.xy/lightDir.z)*.24+.5;
}
`;
const SHADOW_V=HEADER+RIG+`
uniform vec3 center,lightDir;
out float h;
void main(){
  vec3 p=(bone[int(slot.x)]*vec4(position*scale,1)).xyz;
  h=max(0.,p.z-floorZ);
  vec2 uv=p.xy-center.xy-h*lightDir.xy/lightDir.z;
  gl_Position=vec4(uv*.48,h*.72-.95,1);
}`;
const SHADOW_F=HEADER+`
in float h;
out vec4 col;
void main(){
  col=vec4(1.,exp(-h*3.4),exp(-h*21.),exp(-h*87.));
}`;
const OCCLUSION=`
uniform vec3 keyDir,keyRight,keyUp;
vec3 toLight(vec3 rel){
  return vec3(dot(rel,keyRight)*.49+.5,dot(rel,keyUp)*.49+.5,.5-dot(rel,keyDir)*.41);
}
`;
const KEY_V=HEADER+RIG+OCCLUSION+`
uniform vec3 center;
void main(){
 vec3 p=(bone[int(slot.x)]*vec4(position*scale,1)).xyz;
 gl_Position=vec4(2.*toLight(p-center)-1.,1.);
}`;
const DEPTH_V=HEADER+RIG+`
uniform mat4 projection;
void main(){
 gl_Position=projection*bone[int(slot.x)]*vec4(position*scale,1);
}`;
const DEPTH_F=HEADER+`
void main(){}
`;
const ROBOT_V=HEADER+RIG+`
uniform mat4 projection;
uniform bool mirror;
out vec3 world,normal;
out float ao;
flat out int finish;
void main(){
  mat4 transform=bone[int(slot.x)];
  world=(transform*vec4(position*scale,1)).xyz;
  normal=mat3(transform)*surface.xyz;
  ao=(surface.w<0.?surface.w+256.:surface.w)/255.;
  finish=int(slot.y);
  vec3 shown=world;
  if(mirror)shown.z=2.*floorZ-shown.z;
  gl_Position=projection*vec4(shown,1);
}`;
const ROBOT_F=HEADER+STUDIO+OCCLUSION+`
in vec3 world,normal;
in float ao;
flat in int finish;
uniform bool mirror;
out vec4 col;

uniform sampler2D depthMap,keyMap;
uniform float slope;
uniform vec2 resolution;
float visibility(vec3 position,vec3 n){
  vec3 l=toLight(position-center+n*.0022);
  float vis=0.;
  vec2 axis=vec2(.31,.87);
  for(int i=0;i<14;i++){
    axis=mat2(.743,.669,-.669,.743)*axis;
    vec2 off=axis*(.00055+.00040*float(i));
    float z=texture(keyMap,l.xy+off).r;
    vis+=smoothstep(-.0005,.0018,z-l.z+.0016+.00007*float(i));
  }
  return vis/14.;
}
float ambientAt(vec3 pos,vec3 n,float range){
 vec2 uv=gl_FragCoord.xy/resolution;
 vec2 axis=vec2(.94,.31);
 float sum=0.;
 float radius=range/(slope*2.*max(.3,dot(eye-pos,front)));
 for(int i=0;i<16;i++){
   axis=mat2(-.73737,.67549,-.67549,-.73737)*axis;
   vec2 p=uv+axis*radius*(.06+.06*float(i))/screen;
   float z=texture(depthMap,p).r;
   float distance=.08*40./(40.-z*39.92);
   vec2 pixel=(2.*p-1.)*screen;
   vec3 delta=eye-pos+(-front+slope*(right*pixel.x+up*pixel.y))*distance;
   float d=length(delta);
   sum+=max(0.,dot(n,delta)/(d+.00001)-.08)*(1.-smoothstep(.0,range*1.35,d));
 }
 return max(.22,1.-sum*.162);
}
float box(vec3 r, vec3 dir, float w,float h,float soft){
  vec3 a=normalize(cross(dir,vertical));
  vec3 b=cross(a,dir);
  float z=dot(r,dir);
  vec2 uv=abs(vec2(dot(r,a),dot(r,b)))/max(z,.001);
  float d=max((uv.x-w),uv.y-h);
  return (1.-smoothstep(-soft,soft,d))*smoothstep(.0,.28,z);
}
void main(){
  if(world.z<floorZ-.003)discard;
  vec3 n=normalize(normal);
  vec3 v=normalize((mirror?reflectEye:eye)-world);
  float facing=max(dot(n,v),0.);
  vec3 r=reflect(-v,n);
  vec3 horizontal=normalize(vec3(front.xy,0.));
  vec3 key=keyDir;
  vec3 strip=normalize(horizontal*.48+right*.98+vertical*.19);
  vec3 kick=normalize(-horizontal*.62-right*.8+vertical*.19);
  float visibilityKey=mirror?1.:visibility(world,n);
  float diffuse=clamp(dot(n,key)*.83+.17,0.,1.)*(.12+.88*visibilityKey);
  float back=clamp(dot(n,lightDir),0.,1.);
  float side=clamp(dot(n,strip),0.,1.);
  float edge=1.-clamp(facing,.0,1.);
  float height=world.z-floorZ;
  float floorFill=smoothstep(.01,.12,height);
  float cavity=clamp(pow(max(ao,.01),1.65)*(.56+.44*floorFill),.025,1.);
  if(!mirror)cavity*=ambientAt(world,n,.087);
  float ambient=.022+.043*smoothstep(-.3,1.,n.z)+.022*max(-n.z,.0);
  vec3 color=vec3(.61,.619,.61);
  float gloss=.27,blur=.109;
  if(finish==1){color=vec3(.041,.045,.049);gloss=.21;blur=.13;}
  if(finish==2){color=vec3(.018,.022,.028);gloss=.38;blur=.055;}
  if(finish==3){color=vec3(.032,.033,.033);gloss=.065;blur=.35;}
  if(finish==4){color=vec3(.065,.061,.055);gloss=.15;blur=.18;}
  vec3 illumination=ambient*vec3(.89,.94,1.)
    +.81*diffuse*vec3(1.,.974,.918)
    +.12*side*vec3(.83,.92,1.)
    +1.2*back*vec3(1.,.90,.76);
  float keyPanel=box(r,key,.46,.29,blur);
  float stripPanel=box(r,strip,.075,.69,blur*.77);
  float topPanel=box(r,normalize(horizontal*.1+vertical),.87,.095,blur);
  float kickPanel=box(r,kick,.12,1.25,blur);
  float rearPanel=box(r,lightDir,.54,.27,blur*1.5);
  float horizon=exp(-16.*abs(r.z-.043));
  float slit=box(r,normalize(horizontal*.9-right*.33+vertical*.45),.22,.025,blur*.7);
  float reflection=keyPanel*.74*visibilityKey+topPanel*.87+kickPanel*2.2+stripPanel*.74+rearPanel*1.75+.085*horizon+slit*.52;
  vec3 specular=mix(vec3(.84,.92,1.),vec3(1.,.94,.85),clamp(r.z+.46,.0,1.))
    *(gloss+.55*pow(edge,4.))*reflection;
  vec3 rim=pow(edge,2.25)*(.026+.75*pow(back,.85)+.44*max(.0,dot(n,kick)))*vec3(1.,.92,.77);
  vec3 l=(color*illumination+specular+rim)*cavity;
  l=pow(max(l,vec3(.0)),vec3(.51));
  l=clamp(l*(1.112-.16*l),.0,1.);
  col=vec4(l+grain(gl_FragCoord.xy)*.004,1.);
}`;
const ROOM_V=HEADER+`
out vec2 vUV;
void main(){
  vec2 p=vec2(float((gl_VertexID<<1)&2),float(gl_VertexID&2));
  vUV=p;gl_Position=vec4(2.*p-1.,0.,1.);
}`;
const ROOM_F=HEADER+STUDIO+`
in vec2 vUV;
out vec4 col;
uniform sampler2D mirrorMap;
uniform float slope;
uniform vec2 resolution;
float gaussian(vec2 p,vec2 rad){vec2 d=p/rad;return exp(-dot(d,d));}
void main(){
  vec2 coord=(2.*vUV-1.)*screen;
  vec3 ray=normalize(-front+slope*(right*coord.x+up*coord.y));
  vec2 v=coord;
  vec3 gold=vec3(1.,.918,.787);
  float halo=gaussian(v-vec2(.17,.32),vec2(.83,1.03));
  float bloom=gaussian(v-vec2(.33,.70),vec2(.28,.81));
  vec3 base=vec3(.040,.047,.053)+halo*vec3(.183,.175,.162)+bloom*.142*gold;
  base+=gaussian(v-vec2(-.5,.14),vec2(.22,.89))*vec3(.052,.059,.076);
  vec3 room=base;
  if(ray.z<-.0001){
    float t=(floorZ-eye.z)/ray.z;
    vec3 p=eye+ray*t;
    vec2 rel=p.xy-center.xy;
    float d=length(rel);
    float dx=dot(right.xy,rel);
    float dz=dot(normalize(front.xy),rel);
    // A softly lit cyclorama and a matte, very lightly scored stage.
    float pool=gaussian(vec2(dx+.15,dz-.05),vec2(1.6,1.46));
    float rear=gaussian(vec2(dx-.37,dz+.63),vec2(1.24,.51));
    vec3 ground=vec3(.064,.072,.076)+pool*vec3(.197,.194,.182)+.165*rear*gold;
    float haze=smoothstep(.90,4.7,-dz);
    ground+=.032*gold*gaussian(vec2(dx-.18,dz+1.65),vec2(2.,.67));
    vec2 grid=abs(fract(p.xy+.5)-.5)/max(fwidth(p.xy),vec2(.00003));
    float seam=1.-smoothstep(.0,1.,min(grid.x,grid.y));
    ground-=.011*seam*(1.-haze);
    vec2 suv=shadowUV(p);
    float guard=1.-smoothstep(.39,.49,max(abs(suv.x-.5),abs(suv.y-.5)));
    float wide=textureLod(castMap,suv,4.1).r;
    float near=textureLod(castMap,suv,2.8).g;
    float occlusion=textureLod(castMap,suv,1.4).b;
    float contact=textureLod(castMap,suv,.55).a;
    float shadow=guard*(.32*wide+.23*near+.31*occlusion+.19*contact);
    vec2 uv=vUV;
    float level=clamp(1.1+2.*abs(dz),1.25,4.4);
    vec2 spread=vec2(.46,.80)*exp2(level)/vec2(textureSize(mirrorMap,0));
    vec4 refl=textureLod(mirrorMap,uv,level)*.36;
    refl+=.16*(textureLod(mirrorMap,uv+spread,level)+textureLod(mirrorMap,uv-spread,level));
    spread.x=-spread.x;
    refl+=.16*(textureLod(mirrorMap,uv+spread,level)+textureLod(mirrorMap,uv-spread,level));
    float mirror=.42*exp(-.74*d);
    ground=ground*(1.-refl.a*mirror)+refl.rgb*mirror;
    ground*=1.-min(shadow,.92);
    room=mix(ground,base,haze);
  }
  room*=1.-.28*smoothstep(.59,1.26,length((vUV-.5)*1.8));
  room+=grain(gl_FragCoord.xy)*.008;
  col=vec4(room,1.);
}`;

function renderer(canvas,mesh,options){
  const gl=canvas.getContext('webgl2',{alpha:false,antialias:true,depth:true,stencil:false,preserveDrawingBuffer:false,powerPreference:'high-performance'});
  if(!gl)throw new Error('WebGL 2 is required for this replay.');
  const handles=[];
  function alloc(key){
    const obj=gl['create'+key]();handles.push(()=>gl['delete'+key](obj));return obj;
  }
  function program(vert,frag){
    const p=alloc('Program');
    for(const [type,source] of [[gl.VERTEX_SHADER,vert],[gl.FRAGMENT_SHADER,frag]]){
      const shader=gl.createShader(type);
      gl.shaderSource(shader,source);gl.compileShader(shader);
      if(!gl.getShaderParameter(shader,gl.COMPILE_STATUS))throw new Error(gl.getShaderInfoLog(shader));
      gl.attachShader(p,shader);gl.deleteShader(shader);
    }
    gl.linkProgram(p);
    if(!gl.getProgramParameter(p,gl.LINK_STATUS))throw new Error(gl.getProgramInfoLog(p));
    const uniforms={};
    for(let i=0;i<gl.getProgramParameter(p,gl.ACTIVE_UNIFORMS);i++){
      const u=gl.getActiveUniform(p,i);uniforms[u.name.replace('[0]','')]=[gl.getUniformLocation(p,u.name),u.type];
    }
    return params=>{
      gl.useProgram(p);
      for(const k in uniforms){
        const [loc,type]=uniforms[k],v=params[k];
        if(v===undefined)throw new Error('Missing shader parameter '+k);
        if(type===gl.FLOAT_MAT4)gl.uniformMatrix4fv(loc,false,v);
        else if(type===gl.FLOAT_VEC2)gl.uniform2fv(loc,v);
        else if(type===gl.FLOAT_VEC3)gl.uniform3fv(loc,v);
        else if(type===gl.FLOAT)gl.uniform1f(loc,v);
        else gl.uniform1i(loc,v);
      }
    }
  }
  const lightDepth=program(KEY_V,DEPTH_F),cameraDepth=program(DEPTH_V,DEPTH_F);
  const shadow=program(SHADOW_V,SHADOW_F),robot=program(ROBOT_V,ROBOT_F),room=program(ROOM_V,ROOM_F);
  const vao=alloc('VertexArray');
  gl.bindVertexArray(vao);
  gl.bindBuffer(gl.ARRAY_BUFFER,alloc('Buffer'));
  gl.bufferData(gl.ARRAY_BUFFER,mesh.vertices,gl.STATIC_DRAW);
  gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,alloc('Buffer'));
  gl.bufferData(gl.ELEMENT_ARRAY_BUFFER,mesh.indices,gl.STATIC_DRAW);
  for(const [slot,n,type,offset] of [[0,3,gl.SHORT,0],[1,4,gl.BYTE,6],[2,2,gl.UNSIGNED_BYTE,10]]){
    gl.enableVertexAttribArray(slot);gl.vertexAttribPointer(slot,n,type,false,12,offset);
  }
  gl.bindVertexArray(null);

  function depthSurface(){
    const fb=alloc('Framebuffer'), texture=alloc('Texture');
    gl.bindTexture(gl.TEXTURE_2D,texture);
    gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,gl.NEAREST);
    gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MAG_FILTER,gl.NEAREST);
    gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_S,gl.CLAMP_TO_EDGE);
    gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_T,gl.CLAMP_TO_EDGE);
    let w,h;
    return {
      begin(slot,W,H){
        gl.activeTexture(gl.TEXTURE0+slot);
        gl.bindTexture(gl.TEXTURE_2D,texture);
        gl.bindFramebuffer(gl.FRAMEBUFFER,fb);
        if(w!==W||h!==H){
          w=W;h=H;
          gl.texImage2D(gl.TEXTURE_2D,0,gl.DEPTH_COMPONENT24,w,h,0,gl.DEPTH_COMPONENT,gl.UNSIGNED_INT,null);
          gl.framebufferTexture2D(gl.FRAMEBUFFER,gl.DEPTH_ATTACHMENT,gl.TEXTURE_2D,texture,0);
          gl.drawBuffers([gl.NONE]);gl.readBuffer(gl.NONE);
          if(gl.checkFramebufferStatus(gl.FRAMEBUFFER)!==gl.FRAMEBUFFER_COMPLETE)
            throw new Error('Unable to initialize the depth buffer.');
        }
        gl.viewport(0,0,w,h);gl.clear(gl.DEPTH_BUFFER_BIT);
      }
    };
  }
  function surface(){
    const fb=alloc('Framebuffer'), color=alloc('Texture'),depth=alloc('Renderbuffer');
    let w,h;
    gl.bindTexture(gl.TEXTURE_2D,color);
    gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,gl.LINEAR_MIPMAP_LINEAR);
    gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MAG_FILTER,gl.LINEAR);
    gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_S,gl.CLAMP_TO_EDGE);
    gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_T,gl.CLAMP_TO_EDGE);
    return {
      begin(W,H){
        gl.bindFramebuffer(gl.FRAMEBUFFER,fb);
        if(w!==W||h!==H){
          w=W;h=H;
          gl.bindTexture(gl.TEXTURE_2D,color);
          gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA8,w,h,0,gl.RGBA,gl.UNSIGNED_BYTE,null);
          gl.framebufferTexture2D(gl.FRAMEBUFFER,gl.COLOR_ATTACHMENT0,gl.TEXTURE_2D,color,0);
          gl.bindRenderbuffer(gl.RENDERBUFFER,depth);
          gl.renderbufferStorage(gl.RENDERBUFFER,gl.DEPTH_COMPONENT24,w,h);
          gl.framebufferRenderbuffer(gl.FRAMEBUFFER,gl.DEPTH_ATTACHMENT,gl.RENDERBUFFER,depth);
          if(gl.checkFramebufferStatus(gl.FRAMEBUFFER)!==gl.FRAMEBUFFER_COMPLETE)
            throw new Error('Unable to initialize the replay framebuffer.');
        }
        gl.viewport(0,0,w,h);
        gl.clearColor(0,0,0,0);gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT);
      },
      end(slot){
        gl.bindFramebuffer(gl.FRAMEBUFFER,null);
        gl.activeTexture(gl.TEXTURE0+slot);
        gl.bindTexture(gl.TEXTURE_2D,color);gl.generateMipmap(gl.TEXTURE_2D);
      }
    }
  }
  const cast=surface(),reflection=surface(),keyBuffer=depthSurface(),depthBuffer=depthSurface();
  const matrices=new Float32Array(16*mesh.m.bodies.length);
  const bindBody=()=>{gl.bindVertexArray(vao);gl.drawElements(gl.TRIANGLES,mesh.indices.length,gl.UNSIGNED_INT,0)};
  const mobile=matchMedia('(pointer:coarse)').matches;
  const maxPixels=options.maxPixels??(mobile?1250000:2600000);
  let w=0,h=0;
  function draw(track,time,view){
    if(gl.isContextLost())return null;
    const cssW=canvas.clientWidth,cssH=canvas.clientHeight;
    if(cssW<2||cssH<2)return null;
    const dpr=Math.min(Math.max(1.27,devicePixelRatio||1),options.maxDpr??2,Math.sqrt(maxPixels/(cssW*cssH)));
    const nextW=Math.max(2,Math.round(cssW*dpr)),nextH=Math.max(2,Math.round(cssH*dpr));
    if(nextW!==w||nextH!==h){canvas.width=w=nextW;canvas.height=h=nextH}
    const sample=pose(track,time,matrices);
    const offset=view.focus==='feet'?8:view.focus==='knees'?4:0;
    const center=sample.center.slice(offset,offset+3);
    const {yaw,pitch}=view;
    const front=[Math.cos(yaw)*Math.cos(pitch),Math.sin(yaw)*Math.cos(pitch),Math.sin(pitch)];
    const right=[-Math.sin(yaw),Math.cos(yaw),0],up=cross(front,right);
    const floorZ=track.m.floor,aspect=w/h,slope=Math.tan(12.15*PI/180);
    const span=sample.center[offset+3];
    // Constant joint framing through the gait avoids zooming on each step.
    const minWidth=offset===8?.84:.76;
    const distance=offset?Math.max(view.distance,minWidth/(2*slope*aspect)):
      view.distance*Math.max(1,(.7+.63*span)/aspect);
    const eye=plus(center,front,distance);
    const reflectEye=[eye[0],eye[1],2*floorZ-eye[2]];
    const lightDir=unit(plus(plus([0,0,1.18],right,.68),front,-.84));
    const projection=frame(center,eye,front,right,up,slope,aspect);
    const keyDir=unit(plus(plus([0,0,1.02],right,-.98),front,.52));
    const keyRight=unit(cross(keyDir,[0,0,1])),keyUp=cross(keyRight,keyDir);
    const params={bone:matrices,scale:mesh.m.unit,projection,eye,reflectEye,center,right,up,front,floorZ,lightDir,
      mirror:0,castMap:0,mirrorMap:1,keyMap:2,depthMap:3,keyDir,keyRight,keyUp,screen:[aspect,1],resolution:[w,h],slope};
    gl.enable(gl.DEPTH_TEST);gl.depthFunc(gl.LEQUAL);gl.disable(gl.CULL_FACE);
    const dim=mobile?512:768;
    const lamp=mobile?640:1024;
    keyBuffer.begin(2,lamp,lamp);lightDepth(params);bindBody();
    depthBuffer.begin(3,w,h);cameraDepth(params);bindBody();
    gl.bindFramebuffer(gl.FRAMEBUFFER,null);
    gl.activeTexture(gl.TEXTURE0);
    cast.begin(dim,dim);shadow(params);bindBody();cast.end(0);
    gl.activeTexture(gl.TEXTURE1);
    reflection.begin(Math.round(w*.46),Math.round(h*.46));
    params.mirror=1;robot(params);bindBody();reflection.end(1);
    gl.viewport(0,0,w,h);
    gl.clear(gl.DEPTH_BUFFER_BIT);gl.disable(gl.DEPTH_TEST);
    gl.bindVertexArray(null);room(params);gl.drawArrays(gl.TRIANGLES,0,3);
    gl.enable(gl.DEPTH_TEST);
    params.mirror=0;robot(params);bindBody();
    return sample.frame;
  }
  function dispose(){gl.bindVertexArray(null);gl.useProgram(null);for(const release of handles.reverse())release()}
  return {draw,dispose};
}

/** Create a paused, non-looping trajectory viewer on a CSS-sized canvas.
 * Angles in setView are degrees, distance in metres. Time values are seconds.
 */
export async function createG1(canvas,options={}){
  if(!(canvas instanceof HTMLCanvasElement)||!options.motion)
    throw new TypeError('Provide an HTML canvas and a G1 motion URL.');
  const abort=new AbortController(),signal=abort.signal;
  const [mesh,initial]=await Promise.all([geometry(options.mesh??baseMesh,signal),samples(options.motion,signal)]);
  let track=match(mesh,initial),gpu=renderer(canvas,mesh,options),time=0,playing=false,frameIndex=0;
  const defaults={yaw:(options.yaw??-42)*PI/180,pitch:(options.pitch??7)*PI/180,distance:options.distance??3.82,focus:'body'};
  const view={...defaults};
  let closed=false,raf=0,clock=0,loading=0,lost=false,rate=1;
  const state=()=>({time,duration:track.duration,playing,frame:frameIndex,frameCount:track.m.frames});
  function render(notify=true){
    if(closed||lost)return;
    const index=gpu.draw(track,time,view);
    if(index!=null)frameIndex=index;
    if(notify)options.onFrame?.(state());
  }
  function update(now){
    if(!playing||closed)return;
    time=Math.max(0,Math.min(track.duration,(now-clock)*rate/1000));
    if(time>=track.duration)playing=false;
    render();
    if(playing)raf=requestAnimationFrame(update);
  }
  function play(){
    if(playing||closed||lost||!track.duration)return;
    if(time+1e-10>=track.duration)time=0;
    clock=performance.now()-time*1000/rate;playing=true;
    render();raf=requestAnimationFrame(update);
  }
  function pause(){
    if(!playing)return;
    playing=false;cancelAnimationFrame(raf);raf=0;options.onFrame?.(state());
  }
  function seek(t){
    if(!Number.isFinite(t))throw new TypeError('Seek time must be finite.');
    time=t+1e-10>=track.duration?track.duration:clamp(t,0,track.duration);
    if(playing)clock=performance.now()-time*1000/rate;
    if(time===track.duration){playing=false;cancelAnimationFrame(raf)}
    render();
  }
  function setRate(value){
    if(![.25,.5,1].includes(value))throw new TypeError('Choose quarter, half or real time.');
    rate=value;
    if(playing)clock=performance.now()-time*1000/rate;
  }
  function setView({yaw,pitch,distance,focus}={}){
    if(['body','feet','knees'].includes(focus))view.focus=focus;
    if(Number.isFinite(yaw))view.yaw=yaw*PI/180;
    if(Number.isFinite(pitch))view.pitch=clamp(pitch,1,38)*PI/180;
    if(Number.isFinite(distance))view.distance=clamp(distance,1.15,8);
    render(false);
  }
  function resetView(){Object.assign(view,defaults);render(false)}
  const oldTouch=canvas.style.touchAction,oldCursor=canvas.style.cursor;
  function listen(el,name,fn){el.addEventListener(name,fn,{signal})}
  if(options.orbit!==false){
    let drag=null;
    canvas.style.cursor='grab';canvas.style.touchAction='pan-y';
    listen(canvas,'pointerdown',e=>{
      if(e.button!==0||drag)return;
      drag={id:e.pointerId,x:e.clientX,y:e.clientY,yaw:view.yaw,pitch:view.pitch};
      canvas.setPointerCapture(e.pointerId);canvas.style.cursor='grabbing';
    });
    listen(canvas,'pointermove',e=>{
      if(!drag||drag.id!==e.pointerId)return;
      view.yaw=drag.yaw-(e.clientX-drag.x)*.008;
      view.pitch=clamp(drag.pitch+(e.clientY-drag.y)*.005,.018,.66);
      if(!playing)render(false);
    });
    for(const event of ['pointercancel','pointerup','lostpointercapture'])
      listen(canvas,event,e=>{if(drag?.id===e.pointerId){drag=null;canvas.style.cursor='grab'}});
    listen(canvas,'dblclick',()=>{resetView();options.onReset?.()});
  }
  const resize=new ResizeObserver(()=>{if(!playing)render(false)});resize.observe(canvas);
  listen(document,'visibilitychange',()=>{if(document.hidden)pause()});
  listen(canvas,'webglcontextlost',e=>{e.preventDefault();lost=true;pause()});
  listen(canvas,'webglcontextrestored',()=>{gpu=renderer(canvas,mesh,options);lost=false;render()});
  function destroy(){
    if(closed)return;
    playing=false;closed=true;cancelAnimationFrame(raf);abort.abort();resize.disconnect();
    canvas.style.cursor=oldCursor;canvas.style.touchAction=oldTouch;
    if(!lost)gpu.dispose();
  }
  async function load(url){
    if(closed)throw new Error('The viewer was destroyed.');
    pause();
    const id=++loading,next=await samples(url,signal);
    if(id!==loading||closed)return false;
    pause();track=match(mesh,next);time=0;frameIndex=0;render();return true;
  }
  const api={play,pause,seek,load,setView,setRate,resetView,destroy,render:()=>render(false),
    get time(){return time},get playing(){return playing},get duration(){return track.duration},
    get frameCount(){return track.m.frames},get frame(){return frameIndex}};
  render();
  return api;
}
