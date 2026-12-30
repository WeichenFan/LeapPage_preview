// gasray: one FP64 instruction per node
extern "C" __global__ void law_step(const int B, const int TT, const double* x0, const double* inp, double* xO, int* flag) {
  const int env = blockIdx.x * blockDim.x + threadIdx.x;
  if (env >= B) return;
  const long long p_x0 = (long long)x0, p_inp = (long long)inp, p_xO = (long long)xO, p_flag = (long long)flag;
  long long gp0, p0; asm("cvta.to.global.u64 %0, %1;" : "=l"(gp0) : "l"(p_x0)); asm("mad.wide.s32 %0, %1, 8, %2;" : "=l"(p0) : "r"(env), "l"(gp0));
  double s0; asm volatile("ld.global.f64 %0, [%1];" : "=d"(s0) : "l"(p0));
  long long gp1, p1; asm("cvta.to.global.u64 %0, %1;" : "=l"(gp1) : "l"(p_inp)); asm("mad.wide.s32 %0, %1, 16, %2;" : "=l"(p1) : "r"(env), "l"(gp1));
  double v1; asm volatile("ld.global.f64 %0, [%1];" : "=d"(v1) : "l"(p1));
  double v2; asm volatile("ld.global.f64 %0, [%1+8];" : "=d"(v2) : "l"(p1));
  int o1 = 1;
  double v3; v3 = __longlong_as_double(0x3fe0000000000000LL);
  double v5; v5 = __longlong_as_double(0x0000000000000000LL);
  double v7; v7 = __longlong_as_double(0x3ff0000000000000LL);
  double v12; asm("rcp.rn.f64 %0, %1;" : "=d"(v12) : "d"(v1));
  double v29; v29 = __longlong_as_double(0xbfe8000000000000LL);
  double v30; v30 = __longlong_as_double(0x3fe8000000000000LL);
  double v31; v31 = __longlong_as_double(0x3fb0000000000000LL);
  double v32; v32 = __longlong_as_double(0x3fd0000000000000LL);
  double v33; v33 = __longlong_as_double(0x4000000000000000LL);
  int c2; asm("{ .reg .pred p; setp.ge.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c2) : "d"(v1), "d"(v31)); asm("and.b32 %0, %1, %2;" : "=r"(o1) : "r"(o1), "r"(c2));
  int c3; asm("{ .reg .pred p; setp.le.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c3) : "d"(v1), "d"(v32)); asm("and.b32 %0, %1, %2;" : "=r"(o1) : "r"(o1), "r"(c3));
  int c4; asm("{ .reg .pred p; setp.ge.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c4) : "d"(v2), "d"(v7)); asm("and.b32 %0, %1, %2;" : "=r"(o1) : "r"(o1), "r"(c4));
  int c5; asm("{ .reg .pred p; setp.le.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c5) : "d"(v2), "d"(v33)); asm("and.b32 %0, %1, %2;" : "=r"(o1) : "r"(o1), "r"(c5));
  int o0 = 1;
#pragma unroll 1
  for (int t = 0; t < TT; ++t) {
    const double v0 = s0;
    asm("and.b32 %0, %1, %2;" : "=r"(o0) : "r"(o0), "r"(o1));
    double v4; asm("mul.rn.f64 %0, %1, %2;" : "=d"(v4) : "d"(v0), "d"(v1));
    double v6; asm("max.f64 %0, %1, %2;" : "=d"(v6) : "d"(v4), "d"(v5));
    double v8; asm("min.f64 %0, %1, %2;" : "=d"(v8) : "d"(v6), "d"(v7));
    double v9; asm("mul.rn.f64 %0, %1, %2;" : "=d"(v9) : "d"(v0), "d"(v8));
    double v10; asm("mul.rn.f64 %0, %1, %2;" : "=d"(v10) : "d"(v8), "d"(v8));
    double v11; asm("mul.rn.f64 %0, %1, %2;" : "=d"(v11) : "d"(v3), "d"(v10));
    double v13; asm("mul.rn.f64 %0, %1, %2;" : "=d"(v13) : "d"(v11), "d"(v12));
    double v14; asm("sub.rn.f64 %0, %1, %2;" : "=d"(v14) : "d"(v9), "d"(v13));
    double v15; asm("max.f64 %0, %1, %2;" : "=d"(v15) : "d"(v14), "d"(v5));
    double v16; asm("add.rn.f64 %0, %1, %2;" : "=d"(v16) : "d"(v4), "d"(v7));
    double v17; asm("max.f64 %0, %1, %2;" : "=d"(v17) : "d"(v16), "d"(v5));
    double v18; asm("min.f64 %0, %1, %2;" : "=d"(v18) : "d"(v17), "d"(v7));
    double v19; asm("mul.rn.f64 %0, %1, %2;" : "=d"(v19) : "d"(v0), "d"(v18));
    double v20; asm("sub.rn.f64 %0, %1, %2;" : "=d"(v20) : "d"(v18), "d"(v7));
    double v21; asm("mul.rn.f64 %0, %1, %2;" : "=d"(v21) : "d"(v20), "d"(v20));
    double v22; asm("mul.rn.f64 %0, %1, %2;" : "=d"(v22) : "d"(v3), "d"(v21));
    double v23; asm("mul.rn.f64 %0, %1, %2;" : "=d"(v23) : "d"(v12), "d"(v22));
    double v24; asm("sub.rn.f64 %0, %1, %2;" : "=d"(v24) : "d"(v19), "d"(v23));
    double v25; asm("sub.rn.f64 %0, %1, %2;" : "=d"(v25) : "d"(v24), "d"(v0));
    double v26; asm("max.f64 %0, %1, %2;" : "=d"(v26) : "d"(v25), "d"(v5));
    double v27; asm("add.rn.f64 %0, %1, %2;" : "=d"(v27) : "d"(v0), "d"(v26));
    double v28; asm("sub.rn.f64 %0, %1, %2;" : "=d"(v28) : "d"(v27), "d"(v15));
    int c0; asm("{ .reg .pred p; setp.ge.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c0) : "d"(v0), "d"(v29)); asm("and.b32 %0, %1, %2;" : "=r"(o0) : "r"(o0), "r"(c0));
    int c1; asm("{ .reg .pred p; setp.le.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c1) : "d"(v0), "d"(v30)); asm("and.b32 %0, %1, %2;" : "=r"(o0) : "r"(o0), "r"(c1));
    s0 = v28;
  }
  long long gq0, q0; asm("cvta.to.global.u64 %0, %1;" : "=l"(gq0) : "l"(p_xO)); asm("mad.wide.s32 %0, %1, 8, %2;" : "=l"(q0) : "r"(env), "l"(gq0));
  long long gq1, q1; asm("cvta.to.global.u64 %0, %1;" : "=l"(gq1) : "l"(p_flag)); asm("mad.wide.s32 %0, %1, 4, %2;" : "=l"(q1) : "r"(env), "l"(gq1));
  asm volatile("st.global.f64 [%0], %1;" : : "l"(q0), "d"(s0));
  asm volatile("st.global.u32 [%0], %1;" : : "l"(q1), "r"(o0));
}
