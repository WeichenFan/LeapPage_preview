// motor_command: one FP64 instruction per node
extern "C" __global__ void law_step(const int B, const int TT, const double* x0, const double* inp, double* xO, int* flag) {
  const int env = blockIdx.x * blockDim.x + threadIdx.x;
  if (env >= B) return;
  const long long p_x0 = (long long)x0, p_inp = (long long)inp, p_xO = (long long)xO, p_flag = (long long)flag;
  long long gp0, p0; asm("cvta.to.global.u64 %0, %1;" : "=l"(gp0) : "l"(p_x0)); asm("mad.wide.s32 %0, %1, 8, %2;" : "=l"(p0) : "r"(env), "l"(gp0));
  double s0; asm volatile("ld.global.f64 %0, [%1];" : "=d"(s0) : "l"(p0));
  long long gp1, p1; asm("cvta.to.global.u64 %0, %1;" : "=l"(gp1) : "l"(p_inp)); asm("mad.wide.s32 %0, %1, 24, %2;" : "=l"(p1) : "r"(env), "l"(gp1));
  double v1; asm volatile("ld.global.f64 %0, [%1];" : "=d"(v1) : "l"(p1));
  double v2; asm volatile("ld.global.f64 %0, [%1+8];" : "=d"(v2) : "l"(p1));
  double v3; asm volatile("ld.global.f64 %0, [%1+16];" : "=d"(v3) : "l"(p1));
  int o1 = 1;
  double v4; v4 = __longlong_as_double(0x3ff0000000000000LL);
  double v5; v5 = __longlong_as_double(0x0000000000000000LL);
  double v6; asm("max.f64 %0, %1, %2;" : "=d"(v6) : "d"(v2), "d"(v5));
  double v7; v7 = __longlong_as_double(0x3f80000000000000LL);
  double v8; asm("mul.rn.f64 %0, %1, %2;" : "=d"(v8) : "d"(v6), "d"(v7));
  double v9; asm("sub.rn.f64 %0, %1, %2;" : "=d"(v9) : "d"(v4), "d"(v8));
  double v10; asm("max.f64 %0, %1, %2;" : "=d"(v10) : "d"(v9), "d"(v5));
  double v11; asm("min.f64 %0, %1, %2;" : "=d"(v11) : "d"(v10), "d"(v4));
  double v12; v12 = __longlong_as_double(0x4030000000000000LL);
  double v13; asm("mul.rn.f64 %0, %1, %2;" : "=d"(v13) : "d"(v11), "d"(v12));
  double v14; asm("mul.rn.f64 %0, %1, %2;" : "=d"(v14) : "d"(v7), "d"(v13));
  double v15; asm("add.rn.f64 %0, %1, %2;" : "=d"(v15) : "d"(v6), "d"(v14));
  double v16; asm("mul.rn.f64 %0, %1, %2;" : "=d"(v16) : "d"(v13), "d"(v15));
  double v17; asm("{ .reg .pred p; setp.gt.f64 p, %1, %2; selp.f64 %0, %3, %4, p; }" : "=d"(v17) : "d"(v16), "d"(v5), "d"(v4), "d"(v5));
  double v18; asm("sub.rn.f64 %0, %1, %2;" : "=d"(v18) : "d"(v4), "d"(v17));
  double v19; asm("add.rn.f64 %0, %1, %2;" : "=d"(v19) : "d"(v16), "d"(v18));
  double v20; asm("mul.rn.f64 %0, %1, %2;" : "=d"(v20) : "d"(v3), "d"(v13));
  double v21; asm("rcp.rn.f64 %0, %1;" : "=d"(v21) : "d"(v19));
  double v22; asm("mul.rn.f64 %0, %1, %2;" : "=d"(v22) : "d"(v1), "d"(v21));
  double v23; asm("max.f64 %0, %1, %2;" : "=d"(v23) : "d"(v22), "d"(v5));
  double v24; asm("min.f64 %0, %1, %2;" : "=d"(v24) : "d"(v23), "d"(v4));
  double v25; asm("mul.rn.f64 %0, %1, %2;" : "=d"(v25) : "d"(v20), "d"(v24));
  double v26; v26 = __longlong_as_double(0x40b0000000000000LL);
  double v27; v27 = __longlong_as_double(0xc060000000000000LL);
  double v28; v28 = __longlong_as_double(0x405fc00000000000LL);
  int c0; asm("{ .reg .pred p; setp.ge.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c0) : "d"(v1), "d"(v5)); asm("and.b32 %0, %1, %2;" : "=r"(o1) : "r"(o1), "r"(c0));
  int c1; asm("{ .reg .pred p; setp.le.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c1) : "d"(v1), "d"(v26)); asm("and.b32 %0, %1, %2;" : "=r"(o1) : "r"(o1), "r"(c1));
  int c2; asm("{ .reg .pred p; setp.ge.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c2) : "d"(v2), "d"(v27)); asm("and.b32 %0, %1, %2;" : "=r"(o1) : "r"(o1), "r"(c2));
  int c3; asm("{ .reg .pred p; setp.le.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c3) : "d"(v2), "d"(v28)); asm("and.b32 %0, %1, %2;" : "=r"(o1) : "r"(o1), "r"(c3));
  int c4; asm("{ .reg .pred p; setp.ge.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c4) : "d"(v3), "d"(v5)); asm("and.b32 %0, %1, %2;" : "=r"(o1) : "r"(o1), "r"(c4));
  int c5; asm("{ .reg .pred p; setp.le.f64 p, %1, %2; selp.u32 %0, 1, 0, p; }" : "=r"(c5) : "d"(v3), "d"(v4)); asm("and.b32 %0, %1, %2;" : "=r"(o1) : "r"(o1), "r"(c5));
  int o0 = 1;
#pragma unroll 1
  for (int t = 0; t < TT; ++t) {
    const double v0 = s0;
    asm("and.b32 %0, %1, %2;" : "=r"(o0) : "r"(o0), "r"(o1));
    s0 = v25;
  }
  long long gq0, q0; asm("cvta.to.global.u64 %0, %1;" : "=l"(gq0) : "l"(p_xO)); asm("mad.wide.s32 %0, %1, 8, %2;" : "=l"(q0) : "r"(env), "l"(gq0));
  long long gq1, q1; asm("cvta.to.global.u64 %0, %1;" : "=l"(gq1) : "l"(p_flag)); asm("mad.wide.s32 %0, %1, 4, %2;" : "=l"(q1) : "r"(env), "l"(gq1));
  asm volatile("st.global.f64 [%0], %1;" : : "l"(q0), "d"(s0));
  asm volatile("st.global.u32 [%0], %1;" : : "l"(q1), "r"(o0));
}
