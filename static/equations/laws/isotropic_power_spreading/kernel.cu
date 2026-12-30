// isotropic_power_spreading: one FP64 instruction per node
extern "C" __global__ void law_step(const int B, const int TT, const double* x0, const double* inp, double* xO, int* flag) {
  const int env = blockIdx.x * blockDim.x + threadIdx.x;
  if (env >= B) return;
  const long long p_x0 = (long long)x0, p_inp = (long long)inp, p_xO = (long long)xO, p_flag = (long long)flag;
  long long gp0, p0; asm("cvta.to.global.u64 %0, %1;" : "=l"(gp0) : "l"(p_x0)); asm("mad.wide.s32 %0, %1, 16, %2;" : "=l"(p0) : "r"(env), "l"(gp0));
  double s0; asm volatile("ld.global.f64 %0, [%1];" : "=d"(s0) : "l"(p0));
  double s1; asm volatile("ld.global.f64 %0, [%1+8];" : "=d"(s1) : "l"(p0));
  long long gp1, p1; asm("cvta.to.global.u64 %0, %1;" : "=l"(gp1) : "l"(p_inp)); asm("mad.wide.s32 %0, %1, 16, %2;" : "=l"(p1) : "r"(env), "l"(gp1));
  double v2; asm volatile("ld.global.f64 %0, [%1];" : "=d"(v2) : "l"(p1));
  double v3; asm volatile("ld.global.f64 %0, [%1+8];" : "=d"(v3) : "l"(p1));
  int o1 = 1;
  double v4; v4 = __longlong_as_double(0x402921fb54442d18LL);
  double v5; asm("mul.rn.f64 %0, %1, %2;" : "=d"(v5) : "d"(v3), "d"(v3));
  double v6; asm("mul.rn.f64 %0, %1, %2;" : "=d"(v6) : "d"(v4), "d"(v5));
  double v7; asm("rcp.rn.f64 %0, %1;" : "=d"(v7) : "d"(v6));
  double v8; asm("mul.rn.f64 %0, %1, %2;" : "=d"(v8) : "d"(v2), "d"(v7));
  double v9; v9 = __longlong_as_double(0x0000000000000000LL);
  double v10; asm("neg.f64 %0, %1;" : "=d"(v10) : "d"(v2));
  double v11; v11 = __longlong_as_double(0x3ff0000000000000LL);
  double v12; asm("{ .reg .pred p; setp.gt.f64 p, %1, %2; selp.f64 %0, %3, %4, p; }" : "=d"(v12) : "d"(v10), "d"(v9), "d"(v11), "d"(v9));
  double v13; asm("sub.rn.f64 %0, %1, %2;" : "=d"(v13) : "d"(v11), "d"(v12));
  double v14; v14 = __longlong_as_double(0x4040000000000000LL);
  double v15; asm("sub.rn.f64 %0, %1, %2;" : "=d"(v15) : "d"(v2), "d"(v14));
  double v16; asm("{ .reg .pred p; setp.gt.f64 p, %1, %2; selp.f64 %0, %3, %4, p; }" : "=d"(v16) : "d"(v15), "d"(v9), "d"(v9), "d"(v13));
  double v17; v17 = __longlong_as_double(0x3fe0000000000000LL);
  double v18; asm("sub.rn.f64 %0, %1, %2;" : "=d"(v18) : "d"(v17), "d"(v3));
  double v19; asm("{ .reg .pred p; setp.gt.f64 p, %1, %2; selp.f64 %0, %3, %4, p; }" : "=d"(v19) : "d"(v18), "d"(v9), "d"(v9), "d"(v16));
  double v20; v20 = __longlong_as_double(0x4030000000000000LL);
  double v21; asm("sub.rn.f64 %0, %1, %2;" : "=d"(v21) : "d"(v3), "d"(v20));
  double v22; asm("{ .reg .pred p; setp.gt.f64 p, %1, %2; selp.f64 %0, %3, %4, p; }" : "=d"(v22) : "d"(v21), "d"(v9), "d"(v9), "d"(v19));
  double v24; asm("abs.f64 %0, %1;" : "=d"(v24) : "d"(v2));
  double v26; asm("abs.f64 %0, %1;" : "=d"(v26) : "d"(v3));
  double v28; v28 = __longlong_as_double(0x7e37e43c8800759cLL);
  int c2; asm("{ .reg .pred p; setp.ge.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c2) : "d"(v2), "d"(v9)); asm("and.b32 %0, %1, %2;" : "=r"(o1) : "r"(o1), "r"(c2));
  int c3; asm("{ .reg .pred p; setp.le.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c3) : "d"(v2), "d"(v14)); asm("and.b32 %0, %1, %2;" : "=r"(o1) : "r"(o1), "r"(c3));
  int c4; asm("{ .reg .pred p; setp.ge.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c4) : "d"(v3), "d"(v17)); asm("and.b32 %0, %1, %2;" : "=r"(o1) : "r"(o1), "r"(c4));
  int c5; asm("{ .reg .pred p; setp.le.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c5) : "d"(v3), "d"(v20)); asm("and.b32 %0, %1, %2;" : "=r"(o1) : "r"(o1), "r"(c5));
  int o0 = 1;
#pragma unroll 1
  for (int t = 0; t < TT; ++t) {
    const double v0 = s0;
    const double v1 = s1;
    asm("and.b32 %0, %1, %2;" : "=r"(o0) : "r"(o0), "r"(o1));
    double v23; asm("abs.f64 %0, %1;" : "=d"(v23) : "d"(v1));
    double v25; asm("add.rn.f64 %0, %1, %2;" : "=d"(v25) : "d"(v23), "d"(v24));
    double v27; asm("add.rn.f64 %0, %1, %2;" : "=d"(v27) : "d"(v25), "d"(v26));
    double v29; asm("sub.rn.f64 %0, %1, %2;" : "=d"(v29) : "d"(v28), "d"(v27));
    double v30; asm("{ .reg .pred p; setp.gt.f64 p, %1, %2; selp.f64 %0, %3, %4, p; }" : "=d"(v30) : "d"(v29), "d"(v9), "d"(v11), "d"(v9));
    double v31; asm("neg.f64 %0, %1;" : "=d"(v31) : "d"(v1));
    double v32; asm("{ .reg .pred p; setp.gt.f64 p, %1, %2; selp.f64 %0, %3, %4, p; }" : "=d"(v32) : "d"(v31), "d"(v9), "d"(v9), "d"(v30));
    double v33; asm("{ .reg .pred p; setp.gt.f64 p, %1, %2; selp.f64 %0, %3, %4, p; }" : "=d"(v33) : "d"(v1), "d"(v9), "d"(v9), "d"(v32));
    double v34; asm("{ .reg .pred p; setp.gt.f64 p, %1, %2; selp.f64 %0, %3, %4, p; }" : "=d"(v34) : "d"(v33), "d"(v9), "d"(v22), "d"(v9));
    double v35; asm("{ .reg .pred p; setp.gt.f64 p, %1, %2; selp.f64 %0, %3, %4, p; }" : "=d"(v35) : "d"(v34), "d"(v9), "d"(v8), "d"(v0));
    double v36; asm("{ .reg .pred p; setp.gt.f64 p, %1, %2; selp.f64 %0, %3, %4, p; }" : "=d"(v36) : "d"(v34), "d"(v9), "d"(v9), "d"(v11));
    int c0; asm("{ .reg .pred p; setp.ge.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c0) : "d"(v1), "d"(v9)); asm("and.b32 %0, %1, %2;" : "=r"(o0) : "r"(o0), "r"(c0));
    int c1; asm("{ .reg .pred p; setp.le.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c1) : "d"(v1), "d"(v9)); asm("and.b32 %0, %1, %2;" : "=r"(o0) : "r"(o0), "r"(c1));
    s0 = v35;
    s1 = v36;
  }
  long long gq0, q0; asm("cvta.to.global.u64 %0, %1;" : "=l"(gq0) : "l"(p_xO)); asm("mad.wide.s32 %0, %1, 16, %2;" : "=l"(q0) : "r"(env), "l"(gq0));
  long long gq1, q1; asm("cvta.to.global.u64 %0, %1;" : "=l"(gq1) : "l"(p_flag)); asm("mad.wide.s32 %0, %1, 4, %2;" : "=l"(q1) : "r"(env), "l"(gq1));
  asm volatile("st.global.f64 [%0], %1;" : : "l"(q0), "d"(s0));
  asm volatile("st.global.f64 [%0+8], %1;" : : "l"(q0), "d"(s1));
  asm volatile("st.global.u32 [%0], %1;" : : "l"(q1), "r"(o0));
}
