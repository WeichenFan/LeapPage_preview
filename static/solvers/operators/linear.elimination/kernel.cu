// matrixplan: one FP64 instruction per node
extern "C" __global__ void law_step(const int B, const int TT, const double* x0, const double* inp, double* xO, int* flag) {
  const int env = blockIdx.x * blockDim.x + threadIdx.x;
  if (env >= B) return;
  const long long p_x0 = (long long)x0, p_inp = (long long)inp, p_xO = (long long)xO, p_flag = (long long)flag;
  long long gp0, p0; asm("cvta.to.global.u64 %0, %1;" : "=l"(gp0) : "l"(p_x0)); asm("mad.wide.s32 %0, %1, 16, %2;" : "=l"(p0) : "r"(env), "l"(gp0));
  double s0; asm volatile("ld.global.f64 %0, [%1];" : "=d"(s0) : "l"(p0));
  double s1; asm volatile("ld.global.f64 %0, [%1+8];" : "=d"(s1) : "l"(p0));
  long long gp1, p1; asm("cvta.to.global.u64 %0, %1;" : "=l"(gp1) : "l"(p_inp)); asm("mad.wide.s32 %0, %1, 40, %2;" : "=l"(p1) : "r"(env), "l"(gp1));
  double v2; asm volatile("ld.global.f64 %0, [%1];" : "=d"(v2) : "l"(p1));
  double v3; asm volatile("ld.global.f64 %0, [%1+8];" : "=d"(v3) : "l"(p1));
  double v4; asm volatile("ld.global.f64 %0, [%1+16];" : "=d"(v4) : "l"(p1));
  double v5; asm volatile("ld.global.f64 %0, [%1+24];" : "=d"(v5) : "l"(p1));
  double v6; asm volatile("ld.global.f64 %0, [%1+32];" : "=d"(v6) : "l"(p1));
  int o1 = 1;
  double v7; asm("rcp.rn.f64 %0, %1;" : "=d"(v7) : "d"(v2));
  double v8; asm("mul.rn.f64 %0, %1, %2;" : "=d"(v8) : "d"(v5), "d"(v7));
  double v9; asm("mul.rn.f64 %0, %1, %2;" : "=d"(v9) : "d"(v4), "d"(v7));
  double v10; asm("mul.rn.f64 %0, %1, %2;" : "=d"(v10) : "d"(v4), "d"(v9));
  double v11; asm("sub.rn.f64 %0, %1, %2;" : "=d"(v11) : "d"(v3), "d"(v10));
  double v12; asm("mul.rn.f64 %0, %1, %2;" : "=d"(v12) : "d"(v4), "d"(v8));
  double v13; asm("sub.rn.f64 %0, %1, %2;" : "=d"(v13) : "d"(v6), "d"(v12));
  double v14; asm("rcp.rn.f64 %0, %1;" : "=d"(v14) : "d"(v11));
  double v15; asm("mul.rn.f64 %0, %1, %2;" : "=d"(v15) : "d"(v13), "d"(v14));
  double v16; asm("mul.rn.f64 %0, %1, %2;" : "=d"(v16) : "d"(v9), "d"(v15));
  double v17; asm("sub.rn.f64 %0, %1, %2;" : "=d"(v17) : "d"(v8), "d"(v16));
  double v18; v18 = __longlong_as_double(0x3ff0000000000000LL);
  double v19; v19 = __longlong_as_double(0x4000000000000000LL);
  double v20; v20 = __longlong_as_double(0x0000000000000000LL);
  double v21; v21 = __longlong_as_double(0x3fe0000000000000LL);
  double v22; v22 = __longlong_as_double(0xbfe0000000000000LL);
  int c0; asm("{ .reg .pred p; setp.ge.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c0) : "d"(v2), "d"(v18)); asm("and.b32 %0, %1, %2;" : "=r"(o1) : "r"(o1), "r"(c0));
  int c1; asm("{ .reg .pred p; setp.le.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c1) : "d"(v2), "d"(v19)); asm("and.b32 %0, %1, %2;" : "=r"(o1) : "r"(o1), "r"(c1));
  int c2; asm("{ .reg .pred p; setp.ge.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c2) : "d"(v3), "d"(v18)); asm("and.b32 %0, %1, %2;" : "=r"(o1) : "r"(o1), "r"(c2));
  int c3; asm("{ .reg .pred p; setp.le.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c3) : "d"(v3), "d"(v19)); asm("and.b32 %0, %1, %2;" : "=r"(o1) : "r"(o1), "r"(c3));
  int c4; asm("{ .reg .pred p; setp.ge.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c4) : "d"(v4), "d"(v20)); asm("and.b32 %0, %1, %2;" : "=r"(o1) : "r"(o1), "r"(c4));
  int c5; asm("{ .reg .pred p; setp.le.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c5) : "d"(v4), "d"(v21)); asm("and.b32 %0, %1, %2;" : "=r"(o1) : "r"(o1), "r"(c5));
  int c6; asm("{ .reg .pred p; setp.ge.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c6) : "d"(v5), "d"(v22)); asm("and.b32 %0, %1, %2;" : "=r"(o1) : "r"(o1), "r"(c6));
  int c7; asm("{ .reg .pred p; setp.le.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c7) : "d"(v5), "d"(v21)); asm("and.b32 %0, %1, %2;" : "=r"(o1) : "r"(o1), "r"(c7));
  int c8; asm("{ .reg .pred p; setp.ge.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c8) : "d"(v6), "d"(v22)); asm("and.b32 %0, %1, %2;" : "=r"(o1) : "r"(o1), "r"(c8));
  int c9; asm("{ .reg .pred p; setp.le.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c9) : "d"(v6), "d"(v21)); asm("and.b32 %0, %1, %2;" : "=r"(o1) : "r"(o1), "r"(c9));
  int o0 = 1;
#pragma unroll 1
  for (int t = 0; t < TT; ++t) {
    const double v0 = s0;
    const double v1 = s1;
    asm("and.b32 %0, %1, %2;" : "=r"(o0) : "r"(o0), "r"(o1));
    s0 = v17;
    s1 = v15;
  }
  long long gq0, q0; asm("cvta.to.global.u64 %0, %1;" : "=l"(gq0) : "l"(p_xO)); asm("mad.wide.s32 %0, %1, 16, %2;" : "=l"(q0) : "r"(env), "l"(gq0));
  long long gq1, q1; asm("cvta.to.global.u64 %0, %1;" : "=l"(gq1) : "l"(p_flag)); asm("mad.wide.s32 %0, %1, 4, %2;" : "=l"(q1) : "r"(env), "l"(gq1));
  asm volatile("st.global.f64 [%0], %1;" : : "l"(q0), "d"(s0));
  asm volatile("st.global.f64 [%0+8], %1;" : : "l"(q0), "d"(s1));
  asm volatile("st.global.u32 [%0], %1;" : : "l"(q1), "r"(o0));
}
