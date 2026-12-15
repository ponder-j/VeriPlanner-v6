#ifndef VP_ORACLE_RUNTIME_H
#define VP_ORACLE_RUNTIME_H
#include <errno.h>
#include <fenv.h>
#include <float.h>
#include <inttypes.h>
#include <limits.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

/* Public, minimal GMP 6 / MPFR 4 declarations for the pinned LP64 image.
   No library code is copied here. The image is bound by ID in the receipt. */
typedef struct { int allocated, size; unsigned long *limbs; } vp_z;
typedef struct { vp_z num, den; } vp_q;
typedef struct { long prec; int sign; long exp; unsigned long *limbs; } vp_f;
enum { VP_RNDN = 0, VP_RNDU = 2, VP_RNDD = 3 };
_Static_assert(sizeof(vp_q)==32 && sizeof(vp_f)==32 && sizeof(long)==8 &&
               LLONG_MIN==LONG_MIN && LLONG_MAX==LONG_MAX && ULLONG_MAX==ULONG_MAX &&
               sizeof(float)==4 && sizeof(double)==8 && sizeof(long double)==16 &&
               FLT_RADIX==2 && FLT_MANT_DIG==24 &&
               DBL_MANT_DIG==53 && FLT_MAX_EXP==128 && DBL_MAX_EXP==1024 && FLT_EVAL_METHOD==0,
               "oracle needs LP64 and strict IEEE binary32 and binary64");
extern void __gmpq_init(vp_q *);
extern void __gmpq_clear(vp_q *);
extern void __gmpq_set(vp_q *, const vp_q *);
extern int __gmpq_set_str(vp_q *, const char *, int);
extern void __gmpq_set_d(vp_q *, double);
extern void __gmpq_set_si(vp_q *, signed long, unsigned long);
extern void __gmpq_set_ui(vp_q *, unsigned long, unsigned long);
extern double __gmpq_get_d(const vp_q *);
extern void __gmpq_canonicalize(vp_q *);
extern int __gmpq_cmp(const vp_q *, const vp_q *);
extern int __gmpq_cmp_ui(const vp_q *, unsigned long, unsigned long);
extern void __gmpq_div_2exp(vp_q *, const vp_q *, unsigned long);
extern void __gmpz_set_ui(vp_z *, unsigned long);
extern void __gmpz_fdiv_q(vp_z *, const vp_z *, const vp_z *);
extern void __gmpz_cdiv_q(vp_z *, const vp_z *, const vp_z *);
extern void __gmpz_tdiv_q(vp_z *, const vp_z *, const vp_z *);
#define VP_Q2(n) extern void __gmpq_##n(vp_q *, const vp_q *)
VP_Q2(neg); VP_Q2(abs);
#define VP_Q3(n) extern void __gmpq_##n(vp_q *, const vp_q *, const vp_q *)
VP_Q3(add); VP_Q3(sub); VP_Q3(mul); VP_Q3(div);
extern void mpfr_init2(vp_f *, long);
extern void mpfr_clear(vp_f *);
extern void mpfr_set_prec(vp_f *, long);
extern void mpfr_nextabove(vp_f *);
extern const char *mpfr_get_version(void);
extern int mpfr_set(vp_f *, const vp_f *, int);
extern int mpfr_set_d(vp_f *, double, int);
extern int mpfr_set_si(vp_f *, long, int);
extern int mpfr_set_ui(vp_f *, unsigned long, int);
extern int mpfr_set_q(vp_f *, const vp_q *, int);
extern int mpfr_cmp(const vp_f *, const vp_f *);
extern int mpfr_cmp_ui(const vp_f *, unsigned long);
extern int mpfr_number_p(const vp_f *);
extern long mpfr_get_exp(const vp_f *);
extern double mpfr_get_d(const vp_f *, int);
extern float mpfr_get_flt(const vp_f *, int);
extern int mpfr_set_ui_2exp(vp_f *, unsigned long, long, int);
extern int mpfr_floor(vp_f *, const vp_f *);
extern int mpfr_ceil(vp_f *, const vp_f *);
extern int mpfr_trunc(vp_f *, const vp_f *);
extern int mpfr_round(vp_f *, const vp_f *);
extern int mpfr_roundeven(vp_f *, const vp_f *);
extern int mpfr_lgamma(vp_f *, int *, const vp_f *, int);
#define VP_F2(n) extern int mpfr_##n(vp_f *, const vp_f *, int)
VP_F2(neg); VP_F2(abs); VP_F2(sqrt); VP_F2(cbrt); VP_F2(exp); VP_F2(exp2); VP_F2(expm1);
VP_F2(log); VP_F2(log2); VP_F2(log10); VP_F2(log1p); VP_F2(sin); VP_F2(cos); VP_F2(tan);
VP_F2(asin); VP_F2(acos); VP_F2(atan); VP_F2(sinh); VP_F2(cosh); VP_F2(tanh);
VP_F2(acosh); VP_F2(asinh); VP_F2(atanh); VP_F2(erf); VP_F2(erfc); VP_F2(exp10);
VP_F2(gamma); VP_F2(j0); VP_F2(j1);
#define VP_F3(n) extern int mpfr_##n(vp_f *, const vp_f *, const vp_f *, int)
VP_F3(add); VP_F3(sub); VP_F3(mul); VP_F3(div); VP_F3(pow);
VP_F3(min); VP_F3(max);

enum { VP_EQ, VP_NE, VP_LT, VP_GT, VP_LE, VP_GE };
static long vp_precision = VP_PREC;
static int vp_prepared;
static int vp_measured_error;
static double vp_max_error_low, vp_max_error_high;

static int vp_unreachable(void)
{
    fputs("oracle reached a C block outside its executable subset\n", stderr);
    exit(3);
}

static uint32_t vp_get_bits(int64_t code)
{
    uint32_t b = (uint32_t)code;
    return b ^ (b & UINT32_C(0x80000000) ? UINT32_C(0x80000000) : UINT32_MAX);
}
static float vp_get_f(int64_t code)
{
    uint32_t b = vp_get_bits(code);
    float value;
    memcpy(&value, &b, sizeof value);
    return value;
}
static uint64_t vp_get_bits64(int64_t code)
{
    return code < 0 ? ~(uint64_t)code | (UINT64_C(1) << 63) : (uint64_t)code;
}
static double vp_get_d(int64_t code)
{
    uint64_t bits = vp_get_bits64(code);
    double value;
    memcpy(&value, &bits, sizeof value);
    return value;
}
static uint64_t vp_next_bits(uint64_t from, uint64_t toward, uint64_t sign)
{
    uint64_t from_mag = from & (sign - 1), toward_mag = toward & (sign - 1);
    if (from == toward || !(from_mag | toward_mag)) return toward;
    if (!from_mag) return (toward & sign) | 1;
    return ((from ^ toward) & sign) || from_mag > toward_mag ? from - 1 : from + 1;
}
static int64_t vp_get_i(int64_t code) { return code; }
static uint64_t vp_float_bits(float x)
{
    uint32_t r;
    memcpy(&r, &x, sizeof r);
    return r;
}
static uint64_t vp_double_bits(double x)
{
    uint64_t r;
    memcpy(&r, &x, sizeof r);
    return r;
}
static void vp_merge(int *status, int check)
{
    if (!check || (*status && check < *status))
        *status = check;
}

#if VP_INTERVAL
typedef struct { vp_f low, high; int valid; } vp_num;
static vp_f vp_corner_scratch;

static void vp_prepare_f(vp_f *v)
{
    if (!v->limbs) mpfr_init2(v, vp_precision);
    else if (v->prec != vp_precision) mpfr_set_prec(v, vp_precision);
}
static void vp_prepare_num(vp_num *v)
{
    vp_prepare_f(&v->low);
    vp_prepare_f(&v->high);
    v->valid = 0;
}
static void vp_clear(vp_num *v) { mpfr_clear(&v->low); mpfr_clear(&v->high); }
static void vp_release_scratch(void)
{
    if (vp_corner_scratch.limbs) mpfr_clear(&vp_corner_scratch);
}
static void vp_set(vp_num *v, double x)
{
    mpfr_set_d(&v->low, x, VP_RNDN);
    mpfr_set(&v->high, &v->low, VP_RNDN);
    v->valid = isfinite(x);
}
#define VP_INT_SET(n,c_type,m) \
    static void vp_set_##n(vp_num *v,c_type x) { \
        mpfr_set_##m(&v->low,x,VP_RNDD); mpfr_set_##m(&v->high,x,VP_RNDU); v->valid=1; \
    }
VP_INT_SET(i,int64_t,si) VP_INT_SET(u,uint64_t,ui)
static void vp_rat(vp_num *v, const char *s)
{
    vp_q q;
    __gmpq_init(&q);
    if (__gmpq_set_str(&q, s, 10) != 0) abort();
    __gmpq_canonicalize(&q);
    mpfr_set_q(&v->low, &q, VP_RNDD);
    mpfr_set_q(&v->high, &q, VP_RNDU);
    __gmpq_clear(&q);
    v->valid = mpfr_number_p(&v->low) && mpfr_number_p(&v->high);
}
static void vp_identity(vp_num *r, const vp_num *a)
{
    r->valid = 0;
    if (!a->valid) return;
    mpfr_set(&r->low, &a->low, VP_RNDD);
    mpfr_set(&r->high, &a->high, VP_RNDU);
    r->valid = 1;
}
static void vp_neg(vp_num *r, const vp_num *a)
{
    r->valid = 0;
    if (!a->valid) return;
    mpfr_neg(&r->low, &a->high, VP_RNDD);
    mpfr_neg(&r->high, &a->low, VP_RNDU);
    r->valid = 1;
}
static void vp_abs(vp_num *r, const vp_num *a)
{
    r->valid = 0;
    if (!a->valid) return;
    if (mpfr_cmp_ui(&a->low, 0) >= 0) { vp_identity(r, a); return; }
    if (mpfr_cmp_ui(&a->high, 0) <= 0) { vp_neg(r, a); return; }
    mpfr_set_d(&r->low, 0, VP_RNDN);
    mpfr_abs(&r->high, &a->low, VP_RNDU);
    if (mpfr_cmp(&r->high, &a->high) < 0) mpfr_set(&r->high, &a->high, VP_RNDU);
    r->valid = 1;
}
/* A correctly rounded downward result and the MPFR ternary return code
   determine the upward result for the same operation on exact arguments. */
static void vp_point_upper(vp_num *r, int inexact)
{
    mpfr_set(&r->high, &r->low, VP_RNDN);
    if (inexact < 0 && mpfr_number_p(&r->low)) mpfr_nextabove(&r->high);
    r->valid = mpfr_number_p(&r->low) && mpfr_number_p(&r->high);
}
#define VP_MONOTONE(n, upper, lower) \
    static void vp_##n(vp_num *r, const vp_num *a){ \
        r->valid=0; \
        if (!a->valid) return; \
        int inexact=mpfr_##n(&r->low, &a->lower, VP_RNDD); \
        if (!mpfr_cmp(&a->low,&a->high)) { vp_point_upper(r,inexact); return; } \
        mpfr_##n(&r->high, &a->upper, VP_RNDU); \
        r->valid = mpfr_number_p(&r->low) && mpfr_number_p(&r->high); \
    }
#define VP_ASC(n) VP_MONOTONE(n,high,low)
VP_ASC(sqrt) VP_ASC(cbrt) VP_ASC(exp) VP_ASC(exp2) VP_ASC(expm1)
VP_ASC(log) VP_ASC(log2) VP_ASC(log10) VP_ASC(log1p)
VP_ASC(asin) VP_ASC(atan) VP_ASC(sinh) VP_ASC(tanh)
VP_ASC(acosh) VP_ASC(asinh) VP_ASC(atanh) VP_ASC(erf) VP_ASC(exp10)
VP_MONOTONE(acos,low,high) VP_MONOTONE(erfc,low,high)
/* These nonmonotone operations are evaluated only for a point argument. */
#define VP_POINT_AS(n, mpfr_op) \
    static void vp_##n(vp_num *r, const vp_num *a){ \
        r->valid=0; \
        if (!a->valid || mpfr_cmp(&a->low,&a->high)) return; \
        vp_point_upper(r,mpfr_op(&r->low,&a->low,VP_RNDD)); \
    }
#define VP_POINT(n) VP_POINT_AS(n, mpfr_##n)
VP_POINT(sin) VP_POINT(cos) VP_POINT(tan) VP_POINT(cosh)
VP_POINT(j0) VP_POINT(j1) VP_POINT_AS(tgamma, mpfr_gamma)

static int vp_log_abs_gamma(vp_f *out, const vp_f *x, int rounding)
{
    int sign;
    return mpfr_lgamma(out, &sign, x, rounding);
}
VP_POINT_AS(lgamma, vp_log_abs_gamma)

static void vp_logb(vp_num *r, const vp_num *a)
{
    r->valid = 0;
    if (!a->valid || mpfr_cmp(&a->low, &a->high) || !mpfr_cmp_ui(&a->low, 0)) return;
    vp_set_i(r, mpfr_get_exp(&a->low) - 1);
}

#define VP_INTEGER_ROUND_AS(n, mpfr_op) \
    static void vp_##n(vp_num *r,const vp_num *a) { \
        r->valid=a->valid; \
        if (!r->valid) return; \
        mpfr_op(&r->low,&a->low); \
        mpfr_op(&r->high,&a->high); \
    }
#define VP_INTEGER_ROUND(n) VP_INTEGER_ROUND_AS(n, mpfr_##n)
VP_INTEGER_ROUND(floor) VP_INTEGER_ROUND(ceil) VP_INTEGER_ROUND(trunc)
VP_INTEGER_ROUND(round) VP_INTEGER_ROUND_AS(rint, mpfr_roundeven)

static void vp_round32(vp_num *r,const vp_num *a)
{
    r->valid=0;
    if (!a->valid) return;
    float low=mpfr_get_flt(&a->low,VP_RNDN), high=mpfr_get_flt(&a->high,VP_RNDN);
    if (!isfinite(low) || !isfinite(high)) return;
    mpfr_set_d(&r->low,low,VP_RNDN);
    mpfr_set_d(&r->high,high,VP_RNDN);
    r->valid=1;
}
static void vp_round64(vp_num *r, const vp_num *a)
{
    r->valid = 0;
    if (!a->valid) return;
    double low = mpfr_get_d(&a->low, VP_RNDN), high = mpfr_get_d(&a->high, VP_RNDN);
    if (!isfinite(low) || !isfinite(high)) return;
    mpfr_set_d(&r->low, low, VP_RNDN);
    mpfr_set_d(&r->high, high, VP_RNDN);
    r->valid = 1;
}

#define VP_MINMAX(n) \
    static void vp_##n(vp_num *r, const vp_num *a, const vp_num *b) { \
        r->valid = a->valid && b->valid; \
        if (!r->valid) return; \
        mpfr_##n(&r->low, &a->low, &b->low, VP_RNDD); \
        mpfr_##n(&r->high, &a->high, &b->high, VP_RNDU); \
    }
VP_MINMAX(min) VP_MINMAX(max)

static long vp_ulp_exponent(const vp_f *x)
{
    if (!mpfr_cmp_ui(x,0)) return -149;
    long exponent=mpfr_get_exp(x)-24;
    return exponent < -149 ? -149 : exponent;
}
static void vp_ulp32(vp_num *r,const vp_num *a)
{
    r->valid=a->valid;
    if (!r->valid) return;
    long first=vp_ulp_exponent(&a->low), last=vp_ulp_exponent(&a->high);
    long low=first<last ? first : last, high=first>last ? first : last;
    if (mpfr_cmp_ui(&a->low,0)<=0 && mpfr_cmp_ui(&a->high,0)>=0) low=-149;
    mpfr_set_ui_2exp(&r->low,1,low,VP_RNDD);
    mpfr_set_ui_2exp(&r->high,1,high,VP_RNDU);
}

static void vp_add(vp_num *r, const vp_num *a, const vp_num *b)
{
    r->valid = 0;
    if (!a->valid || !b->valid) return;
    mpfr_add(&r->low, &a->low, &b->low, VP_RNDD);
    mpfr_add(&r->high, &a->high, &b->high, VP_RNDU);
    r->valid = mpfr_number_p(&r->low) && mpfr_number_p(&r->high);
}
static void vp_sub(vp_num *r, const vp_num *a, const vp_num *b)
{
    r->valid = 0;
    if (!a->valid || !b->valid) return;
    mpfr_sub(&r->low, &a->low, &b->high, VP_RNDD);
    mpfr_sub(&r->high, &a->high, &b->low, VP_RNDU);
    r->valid = mpfr_number_p(&r->low) && mpfr_number_p(&r->high);
}
typedef int (*vp_operation)(vp_f *,const vp_f *,const vp_f *,int);
static void vp_corners(vp_num *r, const vp_num *a, const vp_num *b, vp_operation op)
{
    const vp_f *aa[] = {&a->low,&a->high}, *bb[] = {&b->low,&b->high};
    int na=mpfr_cmp(aa[0],aa[1]) ? 2 : 1, nb=mpfr_cmp(bb[0],bb[1]) ? 2 : 1;
    if (na==1 && nb==1) {
        vp_point_upper(r,op(&r->low,aa[0],bb[0],VP_RNDD));
        return;
    }
    vp_f *scratch = &vp_corner_scratch;
    vp_prepare_f(scratch);
    r->valid = 1;
    for (int i=0; i<na && r->valid; ++i)
        for (int j=0; j<nb && r->valid; ++j) {
            int inexact=op(scratch,aa[i],bb[j],VP_RNDD);
            if (!mpfr_number_p(scratch)) { r->valid=0; break; }
            if ((!i&&!j) || mpfr_cmp(scratch,&r->low)<0) mpfr_set(&r->low,scratch,VP_RNDD);
            if (inexact < 0) mpfr_nextabove(scratch);
            if (!mpfr_number_p(scratch)) { r->valid=0; break; }
            if ((!i&&!j) || mpfr_cmp(scratch,&r->high)>0) mpfr_set(&r->high,scratch,VP_RNDU);
        }
}
static void vp_mul(vp_num *r,const vp_num *a,const vp_num *b)
{ r->valid=0; if (a->valid && b->valid) vp_corners(r,a,b,mpfr_mul); }
static void vp_div(vp_num *r,const vp_num *a,const vp_num *b)
{
    r->valid=0;
    if (a->valid && b->valid && (mpfr_cmp_ui(&b->low,0)>0 || mpfr_cmp_ui(&b->high,0)<0))
        vp_corners(r,a,b,mpfr_div);
}
static void vp_pow(vp_num *r,const vp_num *a,const vp_num *b)
{
    r->valid=0;
    if (!a->valid || !b->valid || mpfr_cmp_ui(&a->low,0)<=0) return;
    if (!mpfr_cmp_ui(&a->low,2) && !mpfr_cmp_ui(&a->high,2)) vp_exp2(r,b);
    else vp_corners(r,a,b,mpfr_pow);
}
static int vp_cmp(const vp_num *a, const vp_num *b, int op)
{
    if (!a->valid || !b->valid) return -1;
    int uh = mpfr_cmp(&a->high,&b->low), ll = mpfr_cmp(&a->low,&b->high);
    if (op == VP_LE) return uh<=0 ? 1 : ll>0 ? 0 : -1;
    if (op == VP_LT) return uh<0 ? 1 : ll>=0 ? 0 : -1;
    if (op == VP_GE) return vp_cmp(b,a,VP_LE);
    if (op == VP_GT) return vp_cmp(b,a,VP_LT);
    int eq = uh==0 && ll==0 ? 1 : uh<0 || ll>0 ? 0 : -1;
    return op == VP_NE && eq >= 0 ? !eq : eq;
}
static int vp_error_cmp(const vp_num *a,const vp_num *b)
{
    if (a->valid) {
        double low=mpfr_get_d(&a->low, VP_RNDD), high=mpfr_get_d(&a->high, VP_RNDU);
        vp_measured_error = 1;
        if (low>vp_max_error_low) vp_max_error_low=low;
        if (high>vp_max_error_high) vp_max_error_high=high;
    }
    return vp_cmp(a,b,VP_LE);
}
#else
typedef struct { vp_q q; int valid; } vp_num;
static void vp_init(vp_num *r) { __gmpq_init(&r->q); r->valid=0; }
static void vp_clear(vp_num *r) { __gmpq_clear(&r->q); }
static void vp_prepare_num(vp_num *r) { vp_init(r); }
static void vp_release_scratch(void) {}
static void vp_set(vp_num *r,double x)
{ r->valid=isfinite(x); if (r->valid) __gmpq_set_d(&r->q,x); }
static void vp_set_i(vp_num *r,int64_t x) { __gmpq_set_si(&r->q,x,1); r->valid=1; }
static void vp_set_u(vp_num *r,uint64_t x) { __gmpq_set_ui(&r->q,x,1); r->valid=1; }
static void vp_rat(vp_num *r,const char *s)
{
    if (__gmpq_set_str(&r->q,s,10)!=0) abort();
    __gmpq_canonicalize(&r->q);
    r->valid=1;
}
#define VP_QU(n,qop) \
    static void vp_##n(vp_num *r,const vp_num *a) \
    { r->valid=a->valid; if (r->valid) __gmpq_##qop(&r->q,&a->q); }
VP_QU(identity,set) VP_QU(neg,neg) VP_QU(abs,abs)
#define VP_Q_ROUND(n,zop) \
    static void vp_##n(vp_num *r,const vp_num *a) { \
        r->valid=a->valid; \
        if (!r->valid) return; \
        __gmpz_##zop(&r->q.num,&a->q.num,&a->q.den); \
        __gmpz_set_ui(&r->q.den,1); \
    }
VP_Q_ROUND(floor,fdiv_q) VP_Q_ROUND(ceil,cdiv_q) VP_Q_ROUND(trunc,tdiv_q)
#define VP_QB(n) \
    static void vp_##n(vp_num *r,const vp_num *a,const vp_num *b) \
    { r->valid=a->valid && b->valid; if (r->valid) __gmpq_##n(&r->q,&a->q,&b->q); }
VP_QB(add) VP_QB(sub) VP_QB(mul)
#define VP_Q_MINMAX(n, relation) \
    static void vp_##n(vp_num *r, const vp_num *a, const vp_num *b) { \
        r->valid = a->valid && b->valid; \
        if (r->valid) __gmpq_set(&r->q, __gmpq_cmp(&a->q, &b->q) relation 0 ? &a->q : &b->q); \
    }
VP_Q_MINMAX(min, <=) VP_Q_MINMAX(max, >=)
static void vp_div(vp_num *r,const vp_num *a,const vp_num *b)
{
    r->valid=a->valid && b->valid && __gmpq_cmp_ui(&b->q,0,1);
    if (r->valid) __gmpq_div(&r->q,&a->q,&b->q);
}
static int vp_cmp(const vp_num *a,const vp_num *b,int op)
{
    if (!a->valid || !b->valid) return -1;
    int c=__gmpq_cmp(&a->q,&b->q);
    switch (op) {
        case VP_EQ: return c==0; case VP_NE: return c!=0;
        case VP_LT: return c<0;  case VP_GT: return c>0;
        case VP_LE: return c<=0; default: return c>=0;
    }
}
static int vp_error_cmp(const vp_num *a,const vp_num *b)
{
    if (a->valid) {
        double down=__gmpq_get_d(&a->q);
        vp_measured_error=1;
        vp_max_error_low=fmax(vp_max_error_low,down);
        vp_max_error_high=fmax(vp_max_error_high,nextafter(down,INFINITY));
    }
    return vp_cmp(a,b,VP_LE);
}
static void vp_small_power(vp_q *out,const vp_q *x,int power)
{
    __gmpq_mul(out,x,x);
    if (power==3) __gmpq_mul(out,out,x);
}
static int vp_radical_compare(const vp_q *bound,const vp_q *argument,int power)
{
    if (power==2 && __gmpq_cmp_ui(bound,0,1)<0) return -1;
    vp_q result;
    __gmpq_init(&result);
    vp_small_power(&result,bound,power);
    int relation=__gmpq_cmp(&result,argument);
    __gmpq_clear(&result);
    return relation;
}
static int vp_radical_error(const vp_num *r,const vp_num *a,const vp_num *eps,int power)
{
    if (!r->valid || !a->valid || !eps->valid) return -1;
    if (power==2 && __gmpq_cmp_ui(&a->q,0,1)<0) return -1;
    if (__gmpq_cmp_ui(&eps->q,0,1)<0) return 0;
    vp_q lo,hi;
    __gmpq_init(&lo);
    __gmpq_init(&hi);
    __gmpq_sub(&lo,&r->q,&eps->q);
    __gmpq_add(&hi,&r->q,&eps->q);
    int yes=vp_radical_compare(&lo,&a->q,power)<=0 && vp_radical_compare(&hi,&a->q,power)>=0;
    if (yes) {
        /* Exact comparison determined the verdict. Report a conservative
           error envelope from the certified per-point upper bound. */
        vp_measured_error=1;
        vp_max_error_high=fmax(vp_max_error_high,nextafter(__gmpq_get_d(&eps->q),INFINITY));
    }
    __gmpq_clear(&lo);
    __gmpq_clear(&hi);
    return yes;
}
static void vp_midpoint(vp_q *out,double left,double right)
{
    vp_q bound;
    __gmpq_init(&bound);
    __gmpq_set_d(out,left);
    __gmpq_set_d(&bound,right);
    __gmpq_add(out,out,&bound);
    __gmpq_div_2exp(out,out,1);
    __gmpq_clear(&bound);
}
static int vp_radical_round(float r,const vp_num *a,int power)
{
    if (!isfinite(r) || !a->valid || (power==2 && __gmpq_cmp_ui(&a->q,0,1)<0)) return -1;
    vp_q lo,hi;
    __gmpq_init(&lo);
    __gmpq_init(&hi);
    float prev=nextafterf(r,-INFINITY), next=nextafterf(r,INFINITY);
    vp_midpoint(&lo,r,isfinite(prev)? (double)prev : -0x1p128);
    vp_midpoint(&hi,r,isfinite(next)? (double)next : 0x1p128);
    int a_lo=vp_radical_compare(&lo,&a->q,power), a_hi=vp_radical_compare(&hi,&a->q,power);
    int even=(vp_float_bits(r)&1)==0;
    __gmpq_clear(&lo);
    __gmpq_clear(&hi);
    return (a_lo<0 || (even&&a_lo==0)) && (a_hi>0 || (even&&a_hi==0));
}

static unsigned __int128 vp_wide_power(uint64_t z, int power)
{
    unsigned __int128 square=(unsigned __int128)z*z;
    return power==2 ? square : square*z;
}

static float vp_float_from_bits(uint32_t bits)
{
    float r;
    memcpy(&r,&bits,sizeof r);
    return r;
}

static int vp_radical_round_binary32(float r,float x,int power)
{
    uint32_t bits=(uint32_t)vp_float_bits(r), arg=(uint32_t)vp_float_bits(x);
    /* For this common exponent envelope, both midpoints are integers scaled
       by 2^-25 and their squares/cubes fit within 128 bits. */
    if (bits>=UINT32_C(0x3f800000) && bits<=UINT32_C(0x40000000) &&
        arg>=UINT32_C(0x3f800000) && arg<UINT32_C(0x41000000)) {
        uint64_t v=(uint64_t)((double)r*0x1p24);
        uint64_t lo=v+(uint64_t)((double)vp_float_from_bits(bits-1)*0x1p24);
        uint64_t hi=v+(uint64_t)((double)vp_float_from_bits(bits+1)*0x1p24);
        unsigned __int128 exact=(unsigned __int128)((arg&0x7fffff)|0x800000)
                               << (25*power-23+(arg>>23)-127);
        unsigned __int128 a=vp_wide_power(lo,power), b=vp_wide_power(hi,power);
        return a<exact && exact<b || (!(bits&1) && (exact==a || exact==b));
    }
    vp_num a;
    vp_init(&a);
    vp_set(&a,(double)x);
    int result=vp_radical_round(r,&a,power);
    vp_clear(&a);
    return result;
}
#endif
#endif
