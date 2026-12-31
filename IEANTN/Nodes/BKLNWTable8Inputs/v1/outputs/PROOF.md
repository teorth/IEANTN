# BKLNW Table 8: five numerical inputs to Büthe's Theorem 1

We prove [`BKLNWTable8Inputs.v1.theorem_1_output`](../Conclusions.lean):
the parameter hypotheses and numerical bound with `margin 0` for
`Buthe2016.v3.theorem_1`. The integral reductions, zero-sum estimate and Arb checker
are adapted from [Büthe 2016, Tables 1 and 2](https://github.com/teorth/IEANTN/pull/619)
(PR #619); the five inputs and their numerical certificates are new here.
We use two zero estimates specified in §2. No RH assumption is needed for this
numerical verification; applying the theorem to $\psi$ separately requires RH to $T$.

The exact inputs $(b,c,T,a,\delta)$ for [Tables.lean](../Tables.lean) are hardcoded
in `ROWS` in [check.py](check.py). The script checks the file hash before running:

| $b$ | $c$ | $T$ | $a$ | $\delta$ |
|---:|---:|---:|---:|---:|
| $19\log 10$ | 25 | 2900000000 | 0.11 | 1.93378e-8 |
| 45 | 28 | 6000000000 | 0.12 | 1.09073e-8 |
| 50 | 31 | 71000000000 | 0.116 | 1.11990e-9 |
| 100 | 33 | 3000000000000 | 0.06 | 2.45299e-12 |
| 200 | 33 | 3000000000000 | 0.03 | 1.92279e-12 |

Run from this directory:

```sh
uv run --offline --with python-flint==0.9.0 python check.py | diff -u check.out -
uv run --offline --with python-flint==0.9.0 python -B -c 'import check; check.main(512)' | diff -u check.out -
```

Here $b$ is the logarithm of the target threshold, not the threshold. The first
$b$ uses Arb's natural logarithm, not a rounded decimal. All decimals (including
scientific notation) denote exact rationals as in Lean and are enclosed directly
from strings by Arb. Computations use integers and 320-bit Arb ball arithmetic
(512 bits in the cross-check); inequalities must be certified by the balls,
not merely their centers. The checker does not rely on Python assertions.

For each $(b,c,T,a,\delta)$ set $a=\alpha$, $\delta=\delta_0$,
$\varepsilon=c/T$ and $x=x_0=\exp(b-a\varepsilon)$. We check
$c\ge3$, $T>H=20000>2\pi$, $0<a<1$, $\delta>0$, $0<\varepsilon<10^{-3}$ and
$x\ge100$. In particular $c/\varepsilon=T$ exactly. Only $B_0>1$ remains of
`theorem1Hypotheses`. All logarithms are natural.

The checker also verifies $c^2\varepsilon\le10^{-4}$ and $x_0\ge446$ explicitly.
In fact $10^4c^3\le 10^4\cdot33^3<2900000000\le T$, and $b>43$,
$a\varepsilon<10^{-3}$ imply $x_0>e^{42}>446$. Since $c\ge3$ also implies
$c\varepsilon\le1$ here, [Corollary B and (0.3)](../../../Buthe2016/v3/e2/PROOF.md)
cover the tail with the printed $E_2$, without the extra $\log(3c)$ in the
proposition used in the original proof.

## 1. The two kernel integrals

Here $\eta=$ `loganEta` at scale **one**, as in `loganMuPlus` and `loganNu` in $B_0$.
On $[-1,1]$ the defining `besselI0` series gives

$$
\eta(t)=\sum_{n\ge0} A_n(1-t^2)^n,\qquad
A_n=\frac{c}{2\sinh c}\frac{(c/2)^{2n}}{(n!)^2}.
$$

It is zero outside this interval; values at the endpoints do not affect integrals.
The series converges uniformly there by comparison with $\sum A_n$ (ratio tending to
zero), so the sum and the integrals are well defined. By evenness, for $0<s<1$,
`loganMu` at scale one is $\mu(s)=\int_s^1\eta(t)\,dt$. It vanishes for $s\ge1$
and is odd on the line, including its assigned value zero at the origin. It is continuous
at every $a$ in our rows, so the right limit used in `loganMuPlus` exists and equals
$\mu(a)$. Since $\int_{\mathbb R}\mu=0$, `loganNu` at $a$ is
$-\int_a^1\mu(s)\,ds<0$. Changing the order on $a\le s\le t\le1$ gives

$$
U=(\mu_c)_+(a)=\int_a^1\eta(t)\,dt,\qquad
V=|\nu_c(a)|=\int_a^1(t-a)\eta(t)\,dt.
$$

Both are positive. Expanding the polynomial inside each integral gives, with $w=1-a^2$,

$$
J_n=\int_a^1(1-t^2)^n\,dt
=\sum_{j=0}^n(-1)^j\binom nj\frac{1-a^{2j+1}}{2j+1},\qquad
U=\sum_{n\ge0}A_nJ_n,\qquad
V=\sum_{n\ge0}A_n\left(\frac{w^{n+1}}{2n+2}-aJ_n\right).
$$

Indeed $\int_a^1 t(1-t^2)^n\,dt=w^{n+1}/(2n+2)$. The factors multiplying $A_n$ in
both sums are integrals of functions in $[0,1]$ over an interval of length at most one.

## 2. The zero sum, including both cutoffs

Let $Z=\sum_{0<\gamma\le T}\ell(\gamma)/\gamma$ be the sum in `theorem1E3`,
where $\rho=\beta+i\gamma$ ranges over nontrivial zeros with multiplicity. This agrees
with `zetaZeroesSum` on `Set.Ioo 0 1` in the real coordinate. The two inputs below use
`Set.univ` instead. All zeros with positive ordinate lie in the open strip: use Euler
product nonvanishing to the right of 1, the classical zero-free line $\Re s=1$ and
the functional equation (trivial zeros have ordinate zero). Thus the sets coincide.
The sums are finite: the nonzero entire function $(s-1)\zeta(s)$ has finitely many zeros
in the compact closed rectangle, each of finite positive order, the weight `zetaOrder`
at these zeros. No summability convention changes the sums.

For $0\le t\le T$, the hyperbolic sine series in `loganEll` reads

$$
\ell(t)=\sum_{n\ge0}D_n(1-(t/T)^2)^n,\qquad
D_n=\frac{c}{\sinh c}\frac{c^{2n}}{(2n+1)!}.
$$

This includes $t=T$: the constant term alone gives the prescribed removable value
$c/\sinh c$. The power series in $1-(t/T)^2$ has infinite radius of convergence.
Thus $\ell$ is smooth, positive and nonincreasing on this interval by termwise
comparison, with $\ell(0)=1$. Put $f(t)=\ell(t)/t$ for positive $t$; then
$f'\le0$ and $0<f(t)\le1/t$.

* [PlattZeroSum.v1.inv_ordinate_sum_le](../../../PlattZeroSum/v1/Conclusions.lean)
  gives $2\sum_{0<\gamma\le H}1/\gamma\le10.3194$. Hence these zeros contribute
  at most $10.3194/2$ to $Z$.
* [ZeroCount.v1.rvm_error_bound](../../../ZeroCount/v1/Conclusions.lean) gives, for
  every $t\ge1$, $|R(t)|\le Q(t)=\tfrac15\log t+2$, where
  $R=N-M$, $N(t)=\#\{0<\gamma\le t\}$ with multiplicity (`zetaNClosed`) and
  $M(t)=\tfrac{t}{2\pi}\log\tfrac{t}{2\pi}-\tfrac{t}{2\pi}+\tfrac78$.

The count is right-continuous, so the remaining part is $\int_{(H,T]} f\,dN$.
Subtract the density integral

$$
S=\int_H^T f(t) M'(t)\,dt
=\frac1{2\pi}\int_H^T \ell(t)\log(t/(2\pi))\,\frac{dt}{t}.
$$

Since $R$ has bounded variation here, integration by parts gives

$$
\begin{aligned}
\left|\int_{(H,T]} f\,dR\right|
&=\left|f(T)R(T)-f(H)R(H)-\int_H^T R(t)f'(t)\,dt\right|\\
&\le Q(T)\left(f(T)+f(H)+\int_H^T(-f'(t))\,dt\right)\\
&=2Q(T)f(H)\le 2Q(T)/H.
\end{aligned}
$$

Here $Q$ is increasing; no monotonicity of $R$ is required. The subtraction at $H$
excludes any jump there, already counted in the low sum; a jump at $T$ is included in
full. In particular

$$
Z\le 10.3194/2 + S + 2Q(T)/H.
$$

## 3. Evaluating the density and bounding all three tails

Set $g=\log(T/(2\pi))$, $l=\log(H/(2\pi))$ and $z=H/T$. Let
$P_j=\int_H^T(t/T)^{2j}\log(t/(2\pi))\,dt/t$. Integrating directly gives

$$
P_0=(g^2-l^2)/2,\qquad
P_j=\frac{g-1/(2j)-z^{2j}(l-1/(2j))}{2j}\quad(j\ge1),
$$

using the primitive $(t/T)^{2j}(\log(t/(2\pi))-1/(2j))/(2j)$ for $j>0$.
Termwise integration of the uniformly convergent kernel series yields

$$
S=\frac{1}{2\pi}\sum_{n\ge0} D_n I_n,\qquad
I_n=\sum_{j=0}^n(-1)^j\binom nj P_j.
$$

Indeed $I_n$ replaces $(t/T)^{2j}$ in the integral for $P_j$ by
$(1-(t/T)^2)^n$, so $0\le I_n\le P_0$ since $H>2\pi$.

Use $K=105$ terms ($0\le n<K$) for each sum. For $n\ge K$,

$$
\frac{D_{n+1}}{D_n}=\frac{c^2}{(2n+2)(2n+3)}
\le\frac{A_{n+1}}{A_n}=\frac{c^2}{4(n+1)^2}\le r=\frac{c^2}{4(K+1)^2}<1.
$$

Writing subscript $K$ on an integral for its partial sum, the integral bounds of
sections 1 and 3 and the geometric series therefore give

$$
0\le W-W_K\le \frac{A_K}{1-r}\quad(W=U,V),\qquad
0\le S-S_K\le \frac{D_K P_0}{2\pi(1-r)}.
$$

`integrals` checks
$0<r<1$ and both tail bounds positive and below $10^{-40}$ in every row. It expands
both $U_K,V_K$ balls symmetrically by an upper bound on the first tail, and uses
$S_K$ plus the second tail bound as an upper estimate for $S$. All cancellation in the
finite binomial sums is handled inside the balls.

## 4. Row checks

With these enclosures the checker tests $U,V>0$ and
$B_0=\varepsilon e^{-\varepsilon}xV/(2U)>1$ before taking its logarithm. It evaluates

$$
\begin{aligned}
E_1&=e^{2\varepsilon}(\varepsilon+\log x)
\left(\frac{2\varepsilon V}{\log B_0}+\frac{2.01\varepsilon}{\sqrt x}
 +\frac{\log\log(2x^2)}{2x}\right)+(e^{a\varepsilon}-1),\\
E_2&=\frac{0.16(1+1/x)}{\sinh c}e^{0.71\sqrt{c\varepsilon}}\log T.
\end{aligned}
$$

The first log factor uses $\log(e^\varepsilon x)=\varepsilon+\log x$. We use both sides
of the enclosures for $U,V$ throughout, not a monotonicity assumption on $V/\log B_0$.
For $Y=10.3194/2+S_K+D_KP_0/(2\pi(1-r))+2Q(T)/H$ we have $Z\le Y$ and hence
$E_3\le2Y/\sqrt x+2/x$. The final check is

$$
F:=e^{a\varepsilon}(E_1+E_2+2Y/\sqrt x+2/x)<\delta.
$$

This suffices because `margin 0` is $1.001^0=1$. In [check.out](check.out) the last
two columns are integers $m,p$ for which the checker also tests $1000Y<m$ and
$10^6F<(10^6-p)\delta$. Thus $m$ bounds $1000Z$ from above and $p$ bounds the relative
slack in parts per million from below. The smallest printed lower bound is 200 ppm,
at $b=45$. For $b=100$ the checker separately certifies the stronger inequality
$F<2.011\cdot10^{-12}$, without changing the input $\delta$.
