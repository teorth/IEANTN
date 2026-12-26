# KLN (arXiv:2101.12263) Lemma 4.14 zero-density constants in Arb, with H0 = 3e12 as in FKS Theorem 2.7.
# N(s,T) <= c1 T^p (log T)^q + c2 (log T)^2 for T >= H0, p = 8(1-s)/3, q = 5-2s,
# c1 = C1/(2 pi d), c2 = C2/(2 pi d)  ((log kT)^{2s} <= (log T)^{2s} since k <= 1).
# C2 uses KLN's full C8 (not FKS's C8/2), and a2 = 6 a1/e + 1.461 (KLN's own bound on [0,3]).
# Every hypothesis of Lemma 4.14 is checked in check(); C1 and C2 are exact Arb evaluations of
# KLN's formulas at the given parameters.
from flint import arb, arb_series, ctx
ctx.prec = 128
PI = arb.pi(); E = arb.const_e(); EG = arb.const_euler(); LOG2 = arb.const_log2()
H0 = arb(3) * arb(10)**12
LH0 = H0.log(); LLH0 = LH0.log()
a1 = arb('0.77'); a2 = 6*a1/E + arb('1.461')
b1, b2, b3, b4 = arb('0.62'), arb('1.048'), arb('0.605'), arb('0.529')
m0 = (1 + arb(2)/3*(arb(6)/5).sqrt()).sqrt()
BETA = 2

def gamma_derivs(z):
    c = arb_series([z, 1], prec=3).gamma().coeffs()
    return [c[0], c[1], 2*c[2]]          # Gamma, Gamma', Gamma''

def I(A, n, al):
    z = (A + 1)/2
    g = gamma_derivs(z)
    l = -(2*al).log()
    tot = [g[0], g[1] + l*g[0], g[2] + 2*l*g[1] + l*l*g[0]][n]
    return (2*al)**(-z) * arb(2)**(-(n+1)) * tot

def UV(al, de, k):
    """U(al,k,H0), V(al,k,de,H0), M(k,de), plus the sign data needed for KLN's hypotheses."""
    L0 = (k*H0).log()
    Ck1 = 6/PI**2 + b2/L0
    Ck2 = PI*m0*b1/L0 + 6*m0/(PI*k*H0) + PI*m0*b2/(k*H0*L0)
    a3 = -6*a1/E + a2
    C3 = a3**2*Ck1*L0
    C4 = Ck1*a1**2*(1 + 1/C3.sqrt())**2
    T = H0; LT = LH0; r = Ck2/Ck1*k
    th = arb(1)/3; si = arb(1)/6
    i1a = I(2+th, 1, al) + r*I(2-2*th, 1, al)          # I(beta+1/3,1)+r I(beta-2/3,1)
    i1b = I(2+si, 1, al) + r*I(2-5*si, 1, al)          # I(beta+1/6,1)+r I(beta-5/6,1)
    J = (I(2+th, 0, al) + r*I(2-2*th, 0, al) + 2*i1a/LT
         + (I(2+th, 2, al) + r*I(2-2*th, 2, al))/LT**2
         + 2*a2*(I(2+si, 0, al) + r*I(2-5*si, 0, al))/(a1*T**si*LT)
         + 2*a2*i1b/(a1*T**si*LT**2)
         + a2**2*(I(arb(2), 0, al) + r*I(arb(1), 0, al))/(a1**2*T**(2*si)*LT**2))
    om1 = lambda sg: (al*(sg/T)**2).exp()
    U = 4*al*BETA*C4*om1(arb(1)/2)**2*J
    C5 = PI*m0*b4/(2*de)*(1 + 2*de/L0)**2*(2*de*EG/L0).exp()
    C6 = b4/(5*de*de.exp())*(1 + de/L0)**2 + b3*(-2*de).exp()/L0**2
    I10, I20 = I(arb(1), 0, al), I(arb(2), 0, al)
    K = (C5 + C6*PI*m0/(k*T))*I10 + C6/k*I20
    s2 = 1 + de/L0
    V = 8*al*om1(s2)**2*K
    Vinf = 8*al*(C5*I10 + C6/k*I20)              # V(T) >= this for every T >= H0
    M = LH0/(L0 + 2*de)
    if not (M > 1): M = arb(1) if M < 1 else max(M, arb(1))
    return dict(U=U, V=V, M=M, L0=L0, i1a=i1a, i1b=i1b, Vinf=Vinf)

def C1_from(uv, al, d, de, H, s):
    U, V, M, L0 = uv['U'], uv['V'], uv['M'], uv['L0']
    b12 = 1/(2*(1 - 1/H)**2)
    ex = arb(8)/3*de*(2*s-1)*M + 4*de*(2*s-1)*LLH0/(L0 + 2*de)
    Ue = 2*(1-s) + 2*d/LH0 + 2*de*(2*s-1)/(L0 + 2*de)
    tail = 2*d*(2*LLH0 - L0.log())/LH0 + arb(8)*d/3 + 2*al
    return b12*ex.exp()*U**Ue*V**(2*s-1)*tail.exp()

def zeta(x): return x.zeta()

def b6(X, eta):
    LX = X.log()
    return (1+eta)*LX/(eta*X**eta)*(1 + 1/(eta*LX) + EG/LX + 7*eta/(12*(1+eta)*X*LX))

def C7(eta, H, k):
    z1, z2 = zeta(1+eta), zeta(2+2*eta)
    b5 = z1**4/z2**2 + 2*z1**2/z2
    b7 = (1 + 2/(arb('3.006')*z1*(k*H0)**(1+eta)))*(arb('3.006')*z1)**2
    b8 = ((2+eta)**2/H**2 + ((1+2*eta)/H + 1)**2).sqrt()
    b6e = b6(arb(10)**9, eta)
    b9 = (PI*b7.log()/LOG2 + PI*b5.log()/LOG2 - 2*PI*(1 - b6e**2).log()/LOG2 + PI
          + 2*(1+2*eta)/LOG2*(b8/(2*PI)).log())
    return (2*(1+2*eta) + 2*PI*(1+eta))/LOG2 + b9/LH0

def b11(X, tau):
    LX = X.log(); u = (tau-1)*LX
    return 1 + 3/u + 6/u**2 + 6/u**3

def C8(k, mu):
    X = k*H0
    bb = b6(X, mu-1)
    b10 = -(1 - bb**2).log()/bb**2
    return b10*X.log()**2/X**(2*mu-2)*(4*mu*b11(X, 2*mu)/(k*(2*mu-1)) + 2*PI*m0*(2*mu-1)*b11(X, 2*mu-1)/(mu-1))

def C2(d, eta, k, H, mu, s):
    return C7(eta, H, k)*(mu - s + d/LH0) + C8(k, mu)

class Params:
    """One admissible KLN parameter set; c1(s), c2(s) are then exact closed forms in s."""
    def __init__(self, al, d, de, k, H=None, eta=None, mu=None):
        self.al, self.d, self.de, self.k = arb(al), arb(d), arb(de), arb(k)
        self.H = H0 - 1 if H is None else arb(H)
        self.eta = arb(eta) if eta is not None else arb(2535)/10000
        self.mu = arb(mu) if mu is not None else arb(12363)/10000
        self.uv = UV(self.al, self.de, self.k)
        self.c7 = C7(self.eta, self.H, self.k); self.c8 = C8(self.k, self.mu)
    def check(self, smin):
        """KLN Lemma 4.14 hypotheses (H0 = 3e12, delta > 0 as in the lemma) for all s >= smin."""
        u = self.uv; al, d, de, k, H, eta, mu = self.al, self.d, self.de, self.k, self.H, self.eta, self.mu
        ok = {
            'al>0': al > 0, 'd>0': d > 0, 'de>0': de > 0,
            'de<logH0(loglogH0-1)/2': de < LH0*(LLH0 - 1)/2,
            'k>=1e9/H0': k*H0 >= arb(10)**9, 'k<=1': k <= 1,
            '1002<=H<H0': (H >= 1002) and (H < H0) and (H >= 2*PI*m0),
            'eta<1/2': eta < arb(1)/2,
            'eta>=eta0 (b6(1e9,eta)<1)': b6(arb(10)**9, eta) < 1,
            'mu-1>=eta0 (b6(1e9,mu-1)<=1)': b6(arb(10)**9, mu-1) < 1,
            'mu<=1+eta': mu <= 1 + eta,
            'b6(kH0,mu-1)<1': b6(k*H0, mu-1) < 1,
            's>1/2+d/logH0': arb(smin) > arb(1)/2 + d/LH0,
            'U(H0)>1': u['U'] > 1,
            'U decreasing (I1 sums >=0)': (u['i1a'] > 0) and (u['i1b'] > 0),
            'V(T)>1 all T>=H0': u['Vinf'] > 1,
        }
        return all(ok.values()), ok
    def C1(self, s): return C1_from(self.uv, self.al, self.d, self.de, self.H, arb(s))
    def c1(self, s): return self.C1(s)/(2*PI*self.d)
    def c2(self, s): return (self.c7*(self.mu - arb(s) + self.d/LH0) + self.c8)/(2*PI*self.d)

def opt_c1(s, x0=(0.0587, 0.333, 0.31, 1.0), prec=64):
    """Float-level coordinate search for (alpha, d, delta, k) minimising c1(s). Not rigorous; the
    result is just a parameter choice."""
    old = ctx.prec; ctx.prec = prec
    def f(v):
        al, d, de, k = v
        if al <= 0 or d <= 0 or de <= 0 or not (1e9/3e12 <= k <= 1): return 1e9
        try:
            P = Params(al, d, de, k)
            return float(P.c1(s).mid())
        except Exception:
            return 1e9
    x = list(x0); fx = f(x)
    steps = [0.004, 0.01, 0.02, 0.05]
    for _ in range(60):
        improved = False
        for i in range(4):
            for sg in (1, -1):
                y = list(x); y[i] += sg*steps[i]
                if i == 3: y[3] = min(y[3], 1.0)
                fy = f(y)
                if fy < fx: x, fx, improved = y, fy, True; break
        if not improved:
            steps = [t/2 for t in steps]
            if max(steps) < 1e-7: break
    ctx.prec = old
    return x, fx

if __name__ == '__main__':
    import sys
    # c1, c2, C7, C8 and the hypothesis checks at two parameter sets, k = 1, H = H0 - 1
    for s, al, d, de in [(0.9, '0.104092682709', '0.335952535896', '0.309215174135'),
                         (0.9937, '0.0569286257107', '0.332786877065', '0.310329807807')]:
        P = Params(al, d, de, 1)
        print(s, 'c1', P.c1(arb(str(s))).str(12), 'c2', P.c2(arb(str(s))).str(8), 'C7', P.c7.str(8), 'C8', P.c8.str(6))
        print(P.check(s))
