// The light of the terminal: glowing lines, points, sets and dot-matrix letters, drawn with additive light and a bloom.
// Used twice, small on the curved tube in the hall and full size once the camera has passed through the glass.
class Vision {
  constructor(canvas) {
    this.canvas = canvas;
    const gl = this.gl = canvas.getContext("webgl2", { premultipliedAlpha: true, antialias: false, alpha: true, powerPreference: "high-performance" });
    if (!gl) throw new Error("no webgl2");
    this.hdr = !!gl.getExtension("EXT_color_buffer_float") || !!gl.getExtension("EXT_color_buffer_half_float"); gl.getExtension("OES_texture_float_linear");
    const prog = (v, f) => {
      const p = gl.createProgram();
      for (const [k, s] of [[gl.VERTEX_SHADER, v], [gl.FRAGMENT_SHADER, f]]) { const o = gl.createShader(k); gl.shaderSource(o, "#version 300 es\nprecision highp float;precision highp int;\n" + s); gl.compileShader(o); if (!gl.getShaderParameter(o, gl.COMPILE_STATUS)) console.error(gl.getShaderInfoLog(o)); gl.attachShader(p, o); }
      ["a", "b", "k"].forEach((n, i) => gl.bindAttribLocation(p, i, n)); gl.linkProgram(p);
      const u = {}; for (let i = 0; i < gl.getProgramParameter(p, gl.ACTIVE_UNIFORMS); i++) { const n = gl.getActiveUniform(p, i).name.replace("[0]", ""); u[n] = gl.getUniformLocation(p, n); }
      return { p, u };
    };
    // brightness of a moment: written up to the head, hottest at the head, a rest that stays
    const LIGHT = `uniform float head,tail,rest,wt[64];float lit(float t,float c){float d=head-t;return d<0.?0.:(rest+(1.-rest)*exp(-d/max(tail,1e-4)))*wt[int(c)];}`;
    this.line = prog(`in vec4 a,b;in vec2 k;uniform mat4 m;uniform vec2 res;uniform float width,far;${LIGHT}out float s,l;
void main(){int q=gl_VertexID%6;float e=(q==1||q==2||q==4)?1.:0.,f=(q==0||q==1||q==3)?-1.:1.;vec4 A=m*vec4(a.xyz,1.),B=m*vec4(b.xyz,1.);
if(A.w<.02||B.w<.02||wt[int(k.x)]<.002||a.w>head){gl_Position=vec4(2.,2.,2.,1.);s=0.;l=0.;return;}
float cut=e>.5&&b.w>head?(head-a.w)/max(b.w-a.w,1e-6):1.;B=mix(A,B,cut);
vec2 P=A.xy/A.w*res*.5,Q=B.xy/B.w*res*.5,d=Q-P;float n=length(d);d=n<1e-4?vec2(1.,0.):d/n;float w=width*1.6;
vec2 o=mix(P,Q,e)+vec2(-d.y,d.x)*f*w+d*(e*2.-1.)*w*.35;vec4 C=mix(A,B,e);gl_Position=vec4(o/res*2.,0.,1.);s=f;
l=lit(mix(a.w,min(b.w,head),e),k.x)*(far>0.?clamp(pow(far/C.w,1.5),0.,1.6):1.);}`,
      `in float s,l;uniform vec3 col;out vec4 o;void main(){float g=exp(-s*s*5.);o=vec4(col*l*g,1.);}`);
    this.point = prog(`in vec4 a;in vec2 k;uniform mat4 m;uniform vec2 res;uniform float width,far;${LIGHT}out vec2 s;out float l;
void main(){int q=gl_VertexID%6;vec2 c=vec2((q==1||q==2||q==4)?1.:-1.,(q==0||q==1||q==3)?-1.:1.);vec4 A=m*vec4(a.xyz,1.);if(A.w<.02||a.w>head){gl_Position=vec4(2.,2.,2.,1.);l=0.;return;}
gl_Position=vec4((A.xy/A.w*res*.5+c*width*2.)/res*2.,0.,1.);s=c;l=lit(a.w,k.x)*(far>0.?clamp(pow(far/A.w,1.5),0.,1.6):1.);}`,
      `in vec2 s;in float l;uniform vec3 col;out vec4 o;void main(){o=vec4(col*l*exp(-dot(s,s)*5.),1.);}`);
    this.face = prog(`in vec4 a;in vec2 k;uniform mat4 m;uniform float far;${LIGHT}out float l;void main(){vec4 A=m*vec4(a.xyz,1.);gl_Position=A;l=(a.w>head?0.:wt[int(k.x)])*k.y*(far>0.?clamp(pow(far/A.w,1.5),0.,1.6):1.);}`,
      `in float l;uniform vec3 col;out vec4 o;void main(){o=vec4(col*l,1.);}`);
    this.type = prog(`in vec4 a;in vec4 b;in vec2 k;uniform vec2 res;out vec2 s;out vec3 c;flat out float inv;
void main(){int q=gl_VertexID%6;vec2 e=vec2((q==1||q==2||q==4)?1.:0.,(q==0||q==1||q==3)?0.:1.);vec2 p=a.xy+e*vec2(a.z,a.z*1.6);gl_Position=vec4(p/res*vec2(2.,-2.)+vec2(-1.,1.),0.,1.);s=vec2((k.x+e.x)/64.,e.y);c=b.rgb;inv=k.y;}`,
      `in vec2 s;in vec3 c;flat in float inv;uniform sampler2D t;out vec4 o;void main(){float g=texture(t,s).r;o=vec4(c*mix(g,1.-g*.96,inv)*mix(1.,.5,inv),1.);}`);
    const quad = `out vec2 v;void main(){v=vec2((gl_VertexID<<1)&2,gl_VertexID&2);gl_Position=vec4(v*2.-1.,0.,1.);}`;
    this.down = prog(quad, `in vec2 v;uniform sampler2D t;uniform vec2 px;out vec4 o;void main(){vec4 c=texture(t,v)*4.;c+=texture(t,v+px)+texture(t,v-px)+texture(t,v+vec2(px.x,-px.y))+texture(t,v+vec2(-px.x,px.y));o=min(c/8.,vec4(60.));}`);
    this.up = prog(quad, `in vec2 v;uniform sampler2D t;uniform vec2 px;uniform float g;out vec4 o;void main(){vec4 c=vec4(0.);c+=texture(t,v+px*vec2(2.,0.))+texture(t,v-px*vec2(2.,0.))+texture(t,v+px*vec2(0.,2.))+texture(t,v-px*vec2(0.,2.));
c+=2.*(texture(t,v+px)+texture(t,v-px)+texture(t,v+vec2(px.x,-px.y))+texture(t,v+vec2(-px.x,px.y)));o=c/12.*g;}`);
    this.end = prog(`in vec4 a;out vec2 v;void main(){v=a.zw;gl_Position=vec4(a.xy,0.,1.);}`, `in vec2 v;out vec4 o;uniform sampler2D t,g;uniform float time,tube,power;
void main(){vec2 p=tube>.5?(v-.5)*1.07+.5:v;p.y=1.-p.y;vec2 q=(p-.5);float r=dot(q,q);vec2 d=q*r*.004;
vec3 c=vec3(texture(t,p+d).r,texture(t,p).g,texture(t,p-d).b)+texture(g,p).rgb*.95;if(p.x<0.||p.x>1.||p.y<0.||p.y>1.)c=vec3(0.);
c=1.-exp(-c*1.25);float n=fract(sin(dot(gl_FragCoord.xy+fract(time)*61.,vec2(12.9898,78.233)))*43758.5453);
c*=1.-.09*(.5+.5*sin(gl_FragCoord.y*2.1));c*=.955+.09*n;c+=vec3(1.,.45,.09)*(tube>.5?.02+.018*smoothstep(.12,0.,abs(fract(v.y*.8-time*.11)-.5)):.0);
c*=1.-(tube>.5?.75:.55)*r;c*=1.-.012*sin(time*47.);float e=1.;if(tube>.5){vec2 w=abs(v-.5)-vec2(.5-.075,.5-.1);e=1.-smoothstep(.86,1.,length(max(w/vec2(.075,.1),0.)));}
c=min(c*e*power,1.);o=tube>.5?vec4(c,max(c.r,max(c.g,c.b))):vec4(c,1.);}`);
    this.empty = gl.createVertexArray(); this.glyphs = []; this.gbuf = this.buffer(new Float32Array(10 * 6000), true); this.quad = gl.createBuffer(); this.setMesh(null); this.letters();
  }
  letters() { // 5 by 7 dots per letter
    const F = Vision.FONT, w = 48, c = document.createElement("canvas"); c.width = 64 * w; c.height = 80; const a = c.getContext("2d"); a.fillStyle = "#000"; a.fillRect(0, 0, c.width, 80); a.fillStyle = "#fff";
    F.forEach((hex, n) => { for (let i = 0; i < 5; i++) { const b = parseInt(hex.substr(i * 2, 2), 16); for (let j = 0; j < 7; j++) if (b >> j & 1) { a.beginPath(); a.roundRect(n * w + 5 + i * 7.6, 9 + j * 9, 7.2, 7.4, 2.6); a.fill(); } } });
    const gl = this.gl; this.atlas = gl.createTexture(); gl.bindTexture(gl.TEXTURE_2D, this.atlas); gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, gl.RGBA, gl.UNSIGNED_BYTE, c); gl.generateMipmap(gl.TEXTURE_2D);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.LINEAR_MIPMAP_LINEAR); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE);
  }
  buffer(data, dynamic) { const gl = this.gl, b = gl.createBuffer(); gl.bindBuffer(gl.ARRAY_BUFFER, b); gl.bufferData(gl.ARRAY_BUFFER, data, dynamic ? gl.DYNAMIC_DRAW : gl.STATIC_DRAW); return { b, n: data.length / 10 }; }
  // lines: [{p: [[x, y, z, t], ...], c: candidate, s: share}], t rises along the line
  lines(list) { const v = []; for (const { p, c = 0, s = 0 } of list) for (let i = 0; i + 1 < p.length; i++) v.push(p[i][0], p[i][1], p[i][2] || 0, p[i][3] || 0, p[i + 1][0], p[i + 1][1], p[i + 1][2] || 0, p[i + 1][3] || 0, c, s); return this.buffer(new Float32Array(v)); }
  points(list) { const v = []; for (const [x, y, z, t, c = 0] of list) v.push(x, y, z, t, 0, 0, 0, 0, c, 0); return this.buffer(new Float32Array(v)); }
  // faces: triangles of [x, y, z, t, candidate, share of light]
  faces(list) { const v = []; for (const [x, y, z, t, c = 0, s = 1] of list) v.push(x, y, z, t, 0, 0, 0, 0, c, s); return this.buffer(new Float32Array(v)); }
  drop(o) { if (o && o.b) this.gl.deleteBuffer(o.b); }
  setMesh(G) {
    const V = []; if (!G) V.push(-1, -1, 0, 1, 1, -1, 1, 1, -1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 1, 1, 1, 1, 1, 0);
    else { const X = G.flat().map((p) => p[0]), Y = G.flat().map((p) => p[1]), x0 = Math.min(...X), y0 = Math.min(...Y), w = Math.max(...X) - x0, h = Math.max(...Y) - y0, nr = G.length, nc = G[0].length, at = (j, i) => V.push((G[j][i][0] - x0) / w * 2 - 1, 1 - (G[j][i][1] - y0) / h * 2, i / (nc - 1), j / (nr - 1)); this.box = [x0, y0, w, h];
      for (let j = 0; j < nr - 1; j++) for (let i = 0; i < nc - 1; i++) { at(j, i); at(j + 1, i); at(j, i + 1); at(j, i + 1); at(j + 1, i); at(j + 1, i + 1); } }
    this.tube = !!G; const gl = this.gl; gl.bindBuffer(gl.ARRAY_BUFFER, this.quad); gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(V), gl.STATIC_DRAW); this.meshN = V.length / 4;
  }
  size(w, h, W, H) { // canvas pixels, then the picture that is drawn into it
    const gl = this.gl; this.canvas.width = w; this.canvas.height = h; this.W = W || w; this.H = H || h; (this.T || []).forEach((t) => { gl.deleteTexture(t.t); gl.deleteFramebuffer(t.f); }); this.T = [];
    for (let i = 0, x = this.W, y = this.H; i < 7; i++) { const t = gl.createTexture(), f = gl.createFramebuffer(); gl.bindTexture(gl.TEXTURE_2D, t); if (this.hdr) gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA16F, x, y, 0, gl.RGBA, gl.HALF_FLOAT, null); else gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA8, x, y, 0, gl.RGBA, gl.UNSIGNED_BYTE, null);
      for (const k of [gl.TEXTURE_MIN_FILTER, gl.TEXTURE_MAG_FILTER]) gl.texParameteri(gl.TEXTURE_2D, k, gl.LINEAR); for (const k of [gl.TEXTURE_WRAP_S, gl.TEXTURE_WRAP_T]) gl.texParameteri(gl.TEXTURE_2D, k, gl.CLAMP_TO_EDGE);
      gl.bindFramebuffer(gl.FRAMEBUFFER, f); gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, t, 0); this.T.push({ t, f, x, y }); x = Math.max(2, x >> 1); y = Math.max(2, y >> 1); }
  }
  begin() { const gl = this.gl, T = this.T[0]; gl.bindFramebuffer(gl.FRAMEBUFFER, T.f); gl.viewport(0, 0, T.x, T.y); gl.clearColor(0, 0, 0, 1); gl.clear(gl.COLOR_BUFFER_BIT); gl.enable(gl.BLEND); gl.blendFunc(gl.ONE, gl.ONE); this.glyphs.length = 0; }
  // camera: eye, target, half width and half height that must fit at the target
  look(eye, at, fitW, fitH) {
    const s = (a, b) => a.map((v, i) => v - b[i]), n = (a) => { const l = Math.hypot(...a) || 1; return a.map((v) => v / l); }, x = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]], d = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
    const D = Math.hypot(...s(eye, at)), z = n(s(eye, at)), r = n(x([0, 0, 1], z)), u = x(z, r), asp = this.W / this.H, th = Math.max(fitH / D, fitW / D / asp), f = 1 / th;
    this.far = D; return this.m = new Float32Array([r[0] * f / asp, u[0] * f, 0, -z[0] * -1 * -1, r[1] * f / asp, u[1] * f, 0, -z[1], r[2] * f / asp, u[2] * f, 0, -z[2], -d(r, eye) * f / asp, -d(u, eye) * f, 0, d(z, eye)]);
  }
  project(p) { const m = this.m, q = [0, 1, 3].map((r) => m[r] * p[0] + m[4 + r] * p[1] + m[8 + r] * p[2] + m[12 + r]); return [(q[0] / q[2] * .5 + .5) * this.W, (.5 - q[1] / q[2] * .5) * this.H, q[2]]; }
  use(P, o, kind) {
    const gl = this.gl, u = P.u; gl.useProgram(P.p); gl.uniformMatrix4fv(u.m, false, this.m); gl.uniform2f(u.res, this.W, this.H);
    gl.uniform1f(u.width, (o.width || 1) * this.px); gl.uniform1f(u.head, o.head ?? 9); gl.uniform1f(u.tail, o.tail ?? .1); gl.uniform1f(u.rest, o.rest ?? 1); gl.uniform1f(u.far, o.flat ? 0 : this.far); const c = o.col, b = o.b ?? 1; gl.uniform3f(u.col, c[0] * b, c[1] * b, c[2] * b);
    const w = this.w || (this.w = new Float32Array(64)); if (o.wt) for (let i = 0; i < 64; i++) w[i] = o.wt[i] || 0; else w.fill(1); gl.uniform1fv(u.wt, w);
  }
  bind(o, inst, first = 0) { const gl = this.gl; gl.bindVertexArray(this.empty); gl.bindBuffer(gl.ARRAY_BUFFER, o.b); [[0, 4, 0], [1, 4, 16], [2, 2, 32]].forEach(([i, n, at]) => { gl.enableVertexAttribArray(i); gl.vertexAttribPointer(i, n, gl.FLOAT, false, 40, at + first * 40); gl.vertexAttribDivisor(i, inst); }); }
  // from and to pick a part of the buffer
  drawLines(o, opt) { if ((opt.b ?? 1) < .003 || !o.n) return; this.use(this.line, opt); this.bind(o, 1, opt.from || 0); this.gl.drawArraysInstanced(this.gl.TRIANGLES, 0, 6, (opt.to ?? o.n) - (opt.from || 0)); }
  drawPoints(o, opt) { if ((opt.b ?? 1) < .003 || !o.n) return; this.use(this.point, opt); this.bind(o, 1, opt.from || 0); this.gl.drawArraysInstanced(this.gl.TRIANGLES, 0, 6, (opt.to ?? o.n) - (opt.from || 0)); }
  drawFaces(o, opt) { if ((opt.b ?? 1) < .0005 || !o.n) return; this.use(this.face, opt); this.bind(o, 0); this.gl.drawArrays(this.gl.TRIANGLES, 0, o.n); }
  // lines that change every frame
  live(list, opt) { const v = []; for (const p of list) for (let i = 0; i + 1 < p.length; i++) v.push(p[i][0], p[i][1], p[i][2] || 0, 0, p[i + 1][0], p[i + 1][1], p[i + 1][2] || 0, 0, 0, 0); if (!v.length) return; const gl = this.gl, d = new Float32Array(v); this.lb = this.lb || { b: gl.createBuffer(), n: 0 }; gl.bindBuffer(gl.ARRAY_BUFFER, this.lb.b); gl.bufferData(gl.ARRAY_BUFFER, d, gl.DYNAMIC_DRAW); this.lb.n = v.length / 10; this.drawLines(this.lb, { ...opt, wt: null }); }
  // text in picture pixels
  text(s, x, y, size, col, b = 1, inv = false) { s = String(s).toUpperCase(); if (b < .01) return; for (let i = 0; i < s.length; i++) { const c = s.charCodeAt(i) - 32; if (c < 0 || c > 63 || (!c && !inv)) continue; this.glyphs.push(x + i * size, y, size, 0, col[0] * b, col[1] * b, col[2] * b, 0, c, inv ? 1 : 0); } }
  flat(list, col, b, width = 1) { const m = this.m, f = this.far; this.m = new Float32Array([2 / this.W, 0, 0, 0, 0, -2 / this.H, 0, 0, 0, 0, 1, 0, -1, 1, 0, 1]); this.live(list, { col, b, width, flat: true }); this.m = m; this.far = f; }
  // darkens a corner of the picture so that letters stand clear: x, y is the corner, w and h its reach
  dim(x, y, w, h, b) {
    const v = [], N = 10, f = (u) => { u = Math.min(1, Math.max(0, 1 - u) * 1.8); return u * u * (3 - 2 * u); }, P = (i, j) => [x + w * i / N, y + h * j / N, 0, 0, 0, 0, 0, 0, 0, f(i / N) * f(j / N) * b]; for (let i = 0; i < N; i++) for (let j = 0; j < N; j++) v.push(...P(i, j), ...P(i + 1, j), ...P(i, j + 1), ...P(i, j + 1), ...P(i + 1, j), ...P(i + 1, j + 1));
    const gl = this.gl, m = this.m, d = new Float32Array(v); this.db = this.db || { b: gl.createBuffer(), n: 0 }; gl.bindBuffer(gl.ARRAY_BUFFER, this.db.b); gl.bufferData(gl.ARRAY_BUFFER, d, gl.DYNAMIC_DRAW); this.db.n = v.length / 10;
    this.m = new Float32Array([2 / this.W, 0, 0, 0, 0, -2 / this.H, 0, 0, 0, 0, 1, 0, -1, 1, 0, 1]); gl.blendFunc(gl.ZERO, gl.ONE_MINUS_SRC_COLOR); this.drawFaces(this.db, { col: [1, 1, 1], b: 1, flat: true }); gl.blendFunc(gl.ONE, gl.ONE); this.m = m;
  }
  finish(time, power = 1) {
    const gl = this.gl, T = this.T;
    if (this.glyphs.length) { const n = Math.min(this.glyphs.length, 60000); gl.useProgram(this.type.p); gl.uniform2f(this.type.u.res, this.W, this.H); gl.activeTexture(gl.TEXTURE0); gl.bindTexture(gl.TEXTURE_2D, this.atlas); gl.uniform1i(this.type.u.t, 0); gl.bindBuffer(gl.ARRAY_BUFFER, this.gbuf.b); gl.bufferSubData(gl.ARRAY_BUFFER, 0, new Float32Array(this.glyphs.slice(0, n))); this.bind(this.gbuf, 1); gl.drawArraysInstanced(gl.TRIANGLES, 0, 6, n / 10); }
    gl.disable(gl.BLEND); gl.bindVertexArray(null); gl.disableVertexAttribArray(0); gl.activeTexture(gl.TEXTURE0);
    gl.useProgram(this.down.p); gl.uniform1i(this.down.u.t, 0);
    for (let i = 1; i < T.length; i++) { gl.bindFramebuffer(gl.FRAMEBUFFER, T[i].f); gl.viewport(0, 0, T[i].x, T[i].y); gl.bindTexture(gl.TEXTURE_2D, T[i - 1].t); gl.uniform2f(this.down.u.px, .75 / T[i].x, .75 / T[i].y); gl.drawArrays(gl.TRIANGLES, 0, 3); }
    gl.useProgram(this.up.p); gl.uniform1i(this.up.u.t, 0); gl.enable(gl.BLEND); gl.blendFunc(gl.ONE, gl.ONE);
    for (let i = T.length - 1; i > 1; i--) { gl.bindFramebuffer(gl.FRAMEBUFFER, T[i - 1].f); gl.viewport(0, 0, T[i - 1].x, T[i - 1].y); gl.bindTexture(gl.TEXTURE_2D, T[i].t); gl.uniform2f(this.up.u.px, .5 / T[i].x, .5 / T[i].y); gl.uniform1f(this.up.u.g, .62); gl.drawArrays(gl.TRIANGLES, 0, 3); }
    gl.disable(gl.BLEND); gl.bindFramebuffer(gl.FRAMEBUFFER, null); gl.viewport(0, 0, this.canvas.width, this.canvas.height); gl.clearColor(0, 0, 0, 0); gl.clear(gl.COLOR_BUFFER_BIT);
    const E = this.end; gl.useProgram(E.p); gl.uniform1i(E.u.t, 0); gl.uniform1i(E.u.g, 1); gl.uniform1f(E.u.time, time % 1000); gl.uniform1f(E.u.tube, this.tube ? 1 : 0); gl.uniform1f(E.u.power, power);
    gl.activeTexture(gl.TEXTURE1); gl.bindTexture(gl.TEXTURE_2D, T[1].t); gl.activeTexture(gl.TEXTURE0); gl.bindTexture(gl.TEXTURE_2D, T[0].t);
    gl.bindVertexArray(null); gl.bindBuffer(gl.ARRAY_BUFFER, this.quad); gl.enableVertexAttribArray(0); gl.vertexAttribPointer(0, 4, gl.FLOAT, false, 0, 0); gl.drawArrays(gl.TRIANGLES, 0, this.meshN);
  }
}
Vision.FONT = "0000000000 00005F0000 0007000700 147F147F14 242A7F2A12 2313086462 3649562050 0005030000 001C224100 0041221C00 2A1C7F1C2A 08083E0808 0050300000 0808080808 0000606000 2010080402 3E5149453E 00427F4000 4261514946 2141454B31 1814127F10 2745454539 3C4A494930 0171090503 3649494936 064949291E 0036360000 0056360000 0008142241 1414141414 4122140800 0201590906 3E415D594E 7E1111117E 7F49494936 3E41414122 7F4141413E 7F49494941 7F09090901 3E4149497A 7F0808087F 00417F4100 2040413F01 7F08142241 7F40404040 7F020C027F 7F0408107F 3E4141413E 7F09090906 3E4151215E 7F09192946 4649494931 01017F0101 3F4040403F 1F2040201F 3F4038403F 6314081463 0708700807 6151494543 007F414100 0204081020 0041417F00 0402010204 4040404040".split(" ");
