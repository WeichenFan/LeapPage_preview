// thermal_touch: one FP64 instruction per node
extern "C" __global__ void law_step(const int B, const int TT, const double* x0, const double* inp, double* xO, int* flag) {
  const int env = blockIdx.x * blockDim.x + threadIdx.x;
  if (env >= B) return;
  const long long p_x0 = (long long)x0, p_inp = (long long)inp, p_xO = (long long)xO, p_flag = (long long)flag;
  long long gp0, p0; asm("cvta.to.global.u64 %0, %1;" : "=l"(gp0) : "l"(p_x0)); asm("mad.wide.s32 %0, %1, 32, %2;" : "=l"(p0) : "r"(env), "l"(gp0));
  double s0; asm volatile("ld.global.f64 %0, [%1];" : "=d"(s0) : "l"(p0));
  double s1; asm volatile("ld.global.f64 %0, [%1+8];" : "=d"(s1) : "l"(p0));
  double s2; asm volatile("ld.global.f64 %0, [%1+16];" : "=d"(s2) : "l"(p0));
  double s3; asm volatile("ld.global.f64 %0, [%1+24];" : "=d"(s3) : "l"(p0));
  int o1 = 1;
  const double v0 = s0;
  const double v1 = s1;
  const double v2 = s2;
  double v4; v4 = __longlong_as_double(0x0000000000000000LL);
  double v5; v5 = __longlong_as_double(0x3ff0000000000000LL);
  double v6; asm("{ .reg .pred p; setp.gt.f64 p, %1, %2; selp.f64 %0, %3, %4, p; }" : "=d"(v6) : "d"(v0), "d"(v4), "d"(v5), "d"(v4));
  double v8; asm("sub.rn.f64 %0, %1, %2;" : "=d"(v8) : "d"(v1), "d"(v2));
  double v9; asm("{ .reg .pred p; setp.gt.f64 p, %1, %2; selp.f64 %0, %3, %4, p; }" : "=d"(v9) : "d"(v8), "d"(v4), "d"(v5), "d"(v4));
  double v10; asm("sub.rn.f64 %0, %1, %2;" : "=d"(v10) : "d"(v5), "d"(v9));
  double v12; v12 = __longlong_as_double(0x4090000000000000LL);
  double v13; v13 = __longlong_as_double(0xc090000000000000LL);
  int c0; asm("{ .reg .pred p; setp.ge.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c0) : "d"(v0), "d"(v4)); asm("and.b32 %0, %1, %2;" : "=r"(o1) : "r"(o1), "r"(c0));
  int c1; asm("{ .reg .pred p; setp.le.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c1) : "d"(v0), "d"(v12)); asm("and.b32 %0, %1, %2;" : "=r"(o1) : "r"(o1), "r"(c1));
  int c2; asm("{ .reg .pred p; setp.ge.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c2) : "d"(v1), "d"(v13)); asm("and.b32 %0, %1, %2;" : "=r"(o1) : "r"(o1), "r"(c2));
  int c3; asm("{ .reg .pred p; setp.le.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c3) : "d"(v1), "d"(v12)); asm("and.b32 %0, %1, %2;" : "=r"(o1) : "r"(o1), "r"(c3));
  int c4; asm("{ .reg .pred p; setp.ge.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c4) : "d"(v2), "d"(v4)); asm("and.b32 %0, %1, %2;" : "=r"(o1) : "r"(o1), "r"(c4));
  int c5; asm("{ .reg .pred p; setp.le.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c5) : "d"(v2), "d"(v12)); asm("and.b32 %0, %1, %2;" : "=r"(o1) : "r"(o1), "r"(c5));
  int o0 = 1;
#pragma unroll 1
  for (int t = 0; t < TT; ++t) {
    const double v3 = s3;
    asm("and.b32 %0, %1, %2;" : "=r"(o0) : "r"(o0), "r"(o1));
    double v7; asm("mul.rn.f64 %0, %1, %2;" : "=d"(v7) : "d"(v3), "d"(v6));
    double v11; asm("mul.rn.f64 %0, %1, %2;" : "=d"(v11) : "d"(v7), "d"(v10));
    double v14; asm("sub.rn.f64 %0, %1, %2;" : "=d"(v14) : "d"(v5), "d"(v3));
    double v15; asm("mul.rn.f64 %0, %1, %2;" : "=d"(v15) : "d"(v3), "d"(v14));
    double v16; asm("mul.rn.f64 %0, %1, %2;" : "=d"(v16) : "d"(v0), "d"(v14));
    double v17; asm("mul.rn.f64 %0, %1, %2;" : "=d"(v17) : "d"(v1), "d"(v14));
    int c6; asm("{ .reg .pred p; setp.ge.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c6) : "d"(v3), "d"(v4)); asm("and.b32 %0, %1, %2;" : "=r"(o0) : "r"(o0), "r"(c6));
    int c7; asm("{ .reg .pred p; setp.le.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c7) : "d"(v3), "d"(v5)); asm("and.b32 %0, %1, %2;" : "=r"(o0) : "r"(o0), "r"(c7));
    int c8; asm("{ .reg .pred p; setp.ge.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c8) : "d"(v15), "d"(v4)); asm("and.b32 %0, %1, %2;" : "=r"(o0) : "r"(o0), "r"(c8));
    int c9; asm("{ .reg .pred p; setp.le.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c9) : "d"(v15), "d"(v4)); asm("and.b32 %0, %1, %2;" : "=r"(o0) : "r"(o0), "r"(c9));
    int c10; asm("{ .reg .pred p; setp.ge.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c10) : "d"(v16), "d"(v4)); asm("and.b32 %0, %1, %2;" : "=r"(o0) : "r"(o0), "r"(c10));
    int c11; asm("{ .reg .pred p; setp.le.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c11) : "d"(v16), "d"(v4)); asm("and.b32 %0, %1, %2;" : "=r"(o0) : "r"(o0), "r"(c11));
    int c12; asm("{ .reg .pred p; setp.ge.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c12) : "d"(v17), "d"(v4)); asm("and.b32 %0, %1, %2;" : "=r"(o0) : "r"(o0), "r"(c12));
    int c13; asm("{ .reg .pred p; setp.le.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c13) : "d"(v17), "d"(v4)); asm("and.b32 %0, %1, %2;" : "=r"(o0) : "r"(o0), "r"(c13));
    s3 = v11;
  }
  long long gq0, q0; asm("cvta.to.global.u64 %0, %1;" : "=l"(gq0) : "l"(p_xO)); asm("mad.wide.s32 %0, %1, 32, %2;" : "=l"(q0) : "r"(env), "l"(gq0));
  long long gq1, q1; asm("cvta.to.global.u64 %0, %1;" : "=l"(gq1) : "l"(p_flag)); asm("mad.wide.s32 %0, %1, 4, %2;" : "=l"(q1) : "r"(env), "l"(gq1));
  asm volatile("st.global.f64 [%0], %1;" : : "l"(q0), "d"(s0));
  asm volatile("st.global.f64 [%0+8], %1;" : : "l"(q0), "d"(s1));
  asm volatile("st.global.f64 [%0+16], %1;" : : "l"(q0), "d"(s2));
  asm volatile("st.global.f64 [%0+24], %1;" : : "l"(q0), "d"(s3));
  asm volatile("st.global.u32 [%0], %1;" : : "l"(q1), "r"(o0));
}
