# Arb certificate for FKSNumerics.v1.psi_classical_mid_range, following FKS (arXiv:2204.02588v3,
# numbering of that version):
#   E_psi(x) <= A F(log x),  F(L) = (L/R)^{3/2} exp(-2 sqrt(L/R)),  R = 5.5666305,  A = 121.096,
# on cells L = log x in [Llo, Lhi]. For every x in a cell (all parameters fixed per cell):
#   E_psi(x) <= eps1(x,T) + eps2(x,T) + eps3(x,T) + eps4(x,T)      (FKS Props 3.4, 3.6, 3.8, 3.11)
#   eps1 = 2 L^2/T                                       increasing in L  -> at Lhi
#   eps2 = 2 x^{-1/2}(S0+B1(T0,T)) + (x^{-0.1}-x^{-1/2}) B1(H0,T)   decreasing (x^{0.4} > 5) -> at Llo
#   eps3 = 2 x^{s1-1} B0(s0) + 2 sum_{n>=1} x^{s_{n+1}-1}(1-x^{-(s_{n+1}-s_n)}) B0(s_n)
#          (Prop 3.8 for an arbitrary partition 0.9 = s0 < ... < sN = sigma2, same telescoping proof);
#          x^{s_{n+1}-1} decreasing -> Llo, (1 - x^{-D}) increasing -> Lhi.
#          B0(s) <= B0inf(s) + c1 (log T)^q T^{p-1} + c2 (log T)^2/T (FKS Lemma 2.5, -Gamma(.,(1-p)log T) dropped)
#   eps4 = 2 [ M0 Ntilde(sigma2, a) + int_a^T f_x(t) dNtilde(sigma2, t) ],  f_x(t) = x^{-1/(R log t)}/t,
#          a >= max(H_sigma2, exp(sqrt(Lhi/R))) fixed, M0 = max_{[H_sigma2, a]} f_x.  This is Prop 3.11's
#          Riemann-Stieltjes argument without discretising (K -> infinity); every term decreases in x
#          (f_x(t) decreases in x for each t, a fixed) -> at Llo.
# The integral is a rigorous acb.integral; c1, c2 are exact Arb evaluations of KLN Lemma 4.14.
# The environment variable FKS_A sets A (default 121.096); it is used by run.py when choosing cells.
import os, sys, math, bisect
from flint import arb, acb, ctx
import kln_arb as K
from kln_arb import Params, opt_c1, H0, LH0, PI
ctx.prec = 128
R = arb('5.5666305'); Rf = 5.5666305
T0 = arb(30610046000); S0 = arb('39.5797647802')
bH = (arb('0.1038'), arb('0.2573'), arb('9.3675'))
AF = float(os.environ.get('FKS_A', '121.096')); A = arb(os.environ.get('FKS_A', '121.096'))
LOG3 = arb(3).log()

# ---------------- B0 table ----------------
import gen_b0
TAB = gen_b0.table()
BLOCKS = gen_b0.read_blocks()
TJ = [t[0] for t in TAB]
TB = [t[1] for t in TAB]; TC1 = [t[2] for t in TAB]; TC2 = [t[3] for t in TAB]
TS = [j/1e7 for j in TJ]
B0MAX = max(TB); C1MAX = max(TC1); C2MAX = max(TC2)

def F(L): return (L/R)**1.5*(-2*(L/R).sqrt()).exp()
def Ff(L): return (L/Rf)**1.5*math.exp(-2*math.sqrt(L/Rf))

def B1(LU, LV):
    U = LU.exp(); Rr = bH[0]*LU + bH[1]*LU.log() + bH[2]
    return (1/(2*PI) + (bH[0]*LU + bH[1])/(U*LU*(LU - (2*PI).log())))*((LV-LU)*((LV+LU)/2 - (2*PI).log())) + 2*Rr/U

def LHs(s):  # float
    return max(math.log(3e12), 1/(Rf*(1-s))) if s < 1 else float('inf')

# ---------------- KLN parameters at sigma2 (cached) ----------------
_PC = {}
def params_at(s2):
    key = round(s2, 5)
    if key not in _PC:
        b = min(int((key - 0.9)//0.0025), 39)
        x0 = BLOCKS[b]
        x, fx = opt_c1(arb(key), x0=x0)
        P = Params(*x)
        ok, why = P.check(min(key, s2) - 1e-4)
        if not ok: raise RuntimeError('KLN hypotheses fail at %r: %r' % (key, why))
        _PC[key] = (P, x)
    return _PC[key]

# ---------------- float model (for choosing sigma2, T) ----------------
def eps_float(Llo, Lhi, s2, LT, c1, c2):
    e1 = 2*Lhi**2*math.exp(-LT)
    e2 = 2*math.exp(-Llo/2)*(39.58 + 0.16*LT**2) + math.exp(-0.1*Llo)*0.16*LT**2
    i = bisect.bisect_left(TS, s2)          # partition: TS[:i] then s2
    # skip negligible low part
    e3 = 0.0
    lo = min(max(0, bisect.bisect_right(TS, 1 - (2*math.sqrt(Llo/Rf) + 80)/Llo) - 1), max(i-1, 0))
    e3 += 2*B0MAX*math.exp(-Llo*(1-TS[lo]))
    for n in range(lo, i):
        snext = TS[n+1] if n+1 < i else s2
        e3 += 2*math.exp(-Llo*(1-snext))*(1-math.exp(-Lhi*(snext-TS[n])))*TB[n]
    p = 8*(1-s2)/3; q = 5-2*s2
    ua = max(LHs(s2), math.sqrt(Lhi/Rf))
    if ua + 1 >= LT: return float('inf'), None
    tau = math.sqrt(Llo/Rf)
    M0 = math.exp(-2*tau) if tau >= LHs(s2) else math.exp(-Llo/(Rf*LHs(s2)) - LHs(s2))
    Nt = c1*math.exp(p*ua)*ua**q + c2*ua*ua
    g = lambda u: math.exp(-Llo/(Rf*u) - u)*(c1*math.exp(p*u)*u**(q-1)*(p*u+q) + 2*c2*u)
    ub = min(LT, ua + 40*math.sqrt(ua) + 40)
    n = 4000; hh = (ub-ua)/n
    I = g(ua) + g(ub) + sum((4 if k % 2 else 2)*g(ua+k*hh) for k in range(1, n))
    I *= hh/3
    e4 = 2*(M0*Nt + I)
    return e1 + e2 + e3 + e4, (e1, e2, e3, e4)

def choose_LT(Llo, Lhi, eps_guess):
    lt = math.log(2*Lhi**2/(eps_guess*1e-12))
    return min(lt, Llo/2 - math.log(3) - 1)

def block_params(s):
    b = min(int((s - 0.9)//0.0025), 39)
    return Params(*BLOCKS[b])

def opt_sigma2(Llo, Lhi, s_guess=None, width=None, P0=None):
    if s_guess is None:
        s_guess = 1 - 2/math.sqrt(Rf*Llo); width = 0.012
    if P0 is None: P0 = block_params(s_guess)
    LT = choose_LT(Llo, Lhi, Ff(Llo)*121)
    def obj(s):
        c1, c2 = float(P0.c1(arb(s)).mid()), float(P0.c2(arb(s)).mid())
        return eps_float(Llo, Lhi, s, LT, c1, c2)[0]
    lo, hi = max(0.9005, s_guess - width), min(0.99985, s_guess + width)
    for _ in range(60):
        a = lo + (hi-lo)*0.381966; b = lo + (hi-lo)*0.618034
        if obj(a) < obj(b): hi = b
        else: lo = a
        if hi - lo < 1e-8: break
    return (lo+hi)/2

# ---------------- rigorous cell bound ----------------
def cell(Llo_s, Lhi_s, s2_f, LT_f, verbose=False):
    """Rigorous Arb upper bound of sup_{x in cell} E_psi(x) and of that over 121.096 * min F."""
    Llo, Lhi = arb(Llo_s), arb(Lhi_s)   # floats -> exact
    s2 = arb(s2_f); LT = arb(LT_f)              # exact binary values
    P, _ = params_at(s2_f)
    c1, c2 = P.c1(s2), P.c2(s2)
    # hypotheses: Prop 3.4 (x > e^50, 3 log x < T < sqrt(x)/3), T >= H0, T > a, s2 in (0.9, 1)
    assert Llo > 50 and LT > (3*Lhi).log() and LT < Llo/2 - LOG3 and LT >= LH0
    assert s2 > arb('0.9') and s2 < 1
    e1 = 2*Lhi**2*(-LT).exp()
    e2 = 2*(-Llo/2).exp()*(S0 + B1(T0.log(), LT)) + ((-Llo/10).exp() - (-Llo/2).exp())*B1(LH0, LT)
    # eps3
    i = bisect.bisect_left(TS, s2_f)
    while i > 0 and arb(TJ[i-1])/10**7 >= s2: i -= 1
    while i < len(TJ) and arb(TJ[i])/10**7 < s2: i += 1
    lo = min(max(0, bisect.bisect_right(TS, 1 - (2*math.sqrt(Llo_s/Rf) + 80)/Llo_s) - 1), max(i-1, 0))
    tailB = arb(C1MAX)*LT**arb('4.2')*(-arb(11)/15*LT).exp() + arb(C2MAX)*LT**2*(-LT).exp()   # p<=4/15 (s>=0.9), q<=4.2
    sl = arb(TJ[lo])/10**7
    e3 = 2*(arb(B0MAX) + tailB)*(-Llo*(1-sl)).exp()       # first term and all n with s_{n+1} <= s_lo
    for n in range(lo, i):
        sn = arb(TJ[n])/10**7
        snext = arb(TJ[n+1])/10**7 if n+1 < i else s2
        e3 += 2*(-Llo*(1-snext)).exp()*(1-(-Lhi*(snext-sn)).exp())*(arb(TB[n]) + tailB)
    # eps4
    p = 8*(1-s2)/3; q = 5-2*s2
    LHs2 = arb(max(LH0.lower(), (1/(R*(1-s2))).lower()))       # <= log H_sigma2
    LHs2u = max(float(LH0.upper()), float((1/(R*(1-s2))).upper()))
    ua = arb(math.nextafter(max(LHs2u, float((Lhi/R).sqrt().upper())), math.inf))   # exact, >= both
    tau = (Llo/R).sqrt()
    if tau.upper() < LHs2.lower():
        M0 = (-Llo/(R*LHs2) - LHs2).exp()        # f decreasing on [H_s2, a]
    else:
        M0 = (-2*tau).exp()                      # global max of f_x
    Nt = c1*(p*ua).exp()*ua**q + c2*ua**2
    assert LT > ua
    def g(u, an):
        lu = u.log(analytic=an)
        base = (-Llo/(R*u) - u + 2*tau).exp()      # scaled by exp(2 tau); <= 1 on the real axis
        return base*(c1*(p*u + (q-1)*lu).exp()*(p*u + q) + 2*c2*u)
    I = acb.integral(g, acb(ua), acb(LT), rel_tol=arb(2)**-60, abs_tol=arb(2)**-90)
    I = I.real*(-2*tau).exp()
    assert I.is_finite()
    e4 = 2*(M0*Nt + I)
    tot = e1 + e2 + e3 + e4
    bound = A*F(Lhi)
    ratio = tot/F(Lhi)
    ok = tot < bound
    if verbose:
        print('  c1 %s c2 %s ua %s M0 %s' % (c1.str(10), c2.str(8), ua.str(8), M0.str(6)))
        print('  e1 %s e2 %s e3 %s e4 %s' % tuple(v.str(6) for v in (e1, e2, e3, e4)))
    return ok, ratio, tot, (e1, e2, e3, e4)

if __name__ == '__main__':
    Llo, Lhi = float(sys.argv[1]), float(sys.argv[2])
    import time; t = time.time()
    s2 = opt_sigma2(Llo, Lhi)
    LT = choose_LT(Llo, Lhi, Ff(Llo)*121)
    t1 = time.time()
    ok, ratio, tot, parts = cell(Llo, Lhi, s2, LT, verbose=True)
    print(Llo, Lhi, 'sigma2 %.9f LT %.4f ok %s eps/F(Lhi) %s  eps/F(Llo) %s  times %.2f %.2f' % (
        s2, LT, ok, ratio.str(10), (tot/F(arb(Llo))).str(10), t1-t, time.time()-t1))
