# Büthe 2016, Theorem 1: the printed E2 holds without the log(3c)

Source: arXiv:1410.7015v4, `zsum.tex` (Prop. 3, Lemma 2) and `chebb.tex` (Theorem 1 and its proof).
Script: `tail_bound.py` (Arb ball arithmetic, python-flint 0.9.0). Output: `tail_bound.out`.

## 0. What the proof of Theorem 1 needs

Write $\rho=\beta+i\gamma$ for the nontrivial zeros, with multiplicity, $T=c/\varepsilon$,
$y_\rho=\beta-\tfrac12\in(-\tfrac12,\tfrac12)$, and
$\ell=\ell_{c,\varepsilon}$, $\ell(\xi)=\frac{c}{\sinh c}\,S(\varepsilon^2\xi^2-c^2)$ with the entire function
$S(z)=\sum_{k\ge0}(-z)^k/(2k+1)!=\sin\sqrt z/\sqrt z$. Note $\rho/i-1/(2i)=\gamma-iy_\rho$.

The proof of Theorem 1 writes
$|\psi_{c,\varepsilon}(x)-x|\le\sum_{|\gamma|\le T}|a(\rho)x^\rho/\rho|+2+\mathcal E_2x$ and takes the last term from
Prop. 3 (e:rem1). The explicit formula has $x^\rho-1$, not $x^\rho$. The $-1$ parts with $|\gamma|\le T$ fit in the
constant 2: $|C_1|=1.8610$, $\sum_{0<\gamma\le T}a(\rho)/|\rho|^2\le\sum_{\gamma>0}\gamma^{-2}<0.0232$ (RH to $T$ pairs
$\rho,\bar\rho$ into $a/|\rho|^2$, and $0<a\le1$ there), $8\varepsilon|\log\varepsilon|\le0.056$ (this needs $\varepsilon\le10^{-3}$,
a hypothesis of Theorem 1) and $\tfrac12|\log(1-x^{-2})|\le10^{-4}$ ($x\ge100$). Total $<1.95$. The $-1$ parts with
$|\gamma|>T$ are not put in the 2, since they are only small for large $c$ ($2S\le5\cdot10^{-6}$ at $c=14$, below
$2\cdot10^{-10}$ at $c\ge25$). They go into $\mathcal E_2$ with the rest of the tail. So the quantity the proof needs is,
for $x\ge x_0$,

$$\textstyle\sum_{|\gamma|>T}\bigl|a_{c,\varepsilon}(\rho)\,(x^\rho-1)/\rho\bigr|\;\le\;\mathcal E_2\,x .\tag{0.1}$$

Prop. 3 proves (0.1) with an extra factor $\log(3c)$, from Lemma 2. The lemma below removes it.

**Reduction to a one-sided sum.** $|a(\rho)|\le|\ell(\gamma-iy_\rho)|$ because $\lambda_{c,\varepsilon}\ge1$
(Büthe's convexity argument), and $|\rho|\ge|\gamma|$. $\ell$ is even with real Taylor coefficients, so
$|\ell(-\gamma-iy)|=|\ell(\gamma-iy)|=|\ell(\gamma+iy)|$. The zeros, with multiplicity, are invariant under
$\rho\mapsto\bar\rho$ and $\rho\mapsto1-\bar\rho$ (reflection and the functional equation of $\xi$); the second
keeps $\gamma$ and sends $y\mapsto-y$. With $|x^\rho-1|\le x^\beta+1$, pairing, and $x^\beta+x^{1-\beta}\le x+1$ for
$\beta\in[0,1]$, $x\ge1$:

$$\textstyle\sum_{|\gamma|>T}|a(\rho)(x^\rho-1)/\rho|\le 2\sum_{\gamma>T}\phi(\rho)\Bigl(\frac{x^\beta+x^{1-\beta}}2+1\Bigr)\le (x+3)\,S,\qquad
S:=\sum_{\gamma>T}\phi(\rho),\ \ \phi(\rho)=\frac{|\ell(\gamma-iy_\rho)|}{\gamma}.\tag{0.2}$$

Write $\mathcal E_2=(1+1/x_0)\,G/\sinh c$ with $G=0.16\,e^{0.71\sqrt{c\varepsilon}}\log(c/\varepsilon)$. If $\sinh(c)\,S\le rG$ with $r<1$,
then (0.1) holds for all $x\ge x_0$ as soon as

$$r\le\frac{x_0+1}{x_0+3},\quad\text{that is}\quad x_0\ge\frac{3r-1}{1-r}:\tag{0.3}$$

$x(1+1/x_0)-r(x+3)$ increases in $x$ because $1+1/x_0>r$, and at $x=x_0$ it is $x_0(1-r)+1-3r\ge0$.
So the target is $\sinh(c)\,S\le rG$, which is Lemma 2 with $0.32$ split over the two half-planes, without
$\log(3c)$, and with a little room ($r<1$) for the $-1$ parts.

## 1. Statement

Let $Q(t)=\tfrac15\log t+2$, $\varepsilon=c/T$, $C_h=\cosh\sqrt{2c\varepsilon}$, $m_1=\sqrt2c\varepsilon+\varepsilon^2/4$, and

$$
\begin{aligned}
B(c,T)={}&\frac{\log(T/2\pi)+\frac\pi2\log2}{2\pi}
+\varepsilon\Bigl[Q(T)\bigl(\tfrac{13}6+2\operatorname{asinh}c\bigr)+\tfrac1{10}\bigl(7+2\log2+\tfrac1{12c^2}\bigr)\Bigr]\\
&+\frac{c\,C_h m_1}{6}\Bigl[\frac{(\sqrt2-1)\log(\sqrt2T/2\pi)}{2\pi}+\frac{2Q(\sqrt2T)}{T}\Bigr]
+4C_h\varepsilon\Bigl[\frac{\sqrt2Q(\sqrt2T)}{T}+\frac{\log(T/2\pi)}8+\frac{\log2}4+\frac{\pi}{20\sqrt2\,T}\Bigr].
\end{aligned}
$$

**Lemma A.** Let $c\ge1$, $T>2\pi$, $c\varepsilon\le1$. Then $S$ converges and $\sinh(c)\,S\le B(c,T)$.
No RH is assumed above or below $T$.

**Corollary B.** If moreover $T\ge10^4c^3$ (that is $c^2\varepsilon\le10^{-4}$), then
$$\sinh(c)\,S\le\Bigl(\tfrac1{2\pi}+1.31\cdot10^{-4}\Bigr)\log T-0.1183\;<\;0.16\log T\le0.16\,e^{0.71\sqrt{c\varepsilon}}\log(c/\varepsilon).$$
The ratio $r$ to $G$ is at most $r_B-0.739/\log T$ with $r_B=(\frac1{2\pi}+1.31\cdot10^{-4})/0.16<0.995538$. Since
$447/449>0.995545$, (0.3) holds when $x_0\ge446$, and then (0.1) holds with the printed $\mathcal E_2$ for every
$x\ge x_0$. For $100\le x_0<446$ the general range needs the ratio at the point itself, as in Corollary C.

**Corollary C** (Arb, `tail_bound.out`). $B(c,T)<0.16e^{0.71\sqrt{c\varepsilon}}\log T$ at every $(c,T)$ of
Tables 1 and 2 (worst ratio $0.968582$, Table 2, $T=2.445\cdot10^{12}$; Table 1 worst $0.963748$), and at all
105 parameter points where the proof of Theorem 2 applies Theorem 1 (`ppnt.tex` l.136; worst $0.959436$ at
$n=175$; the smallest, $n=72$, $c=14$, $T=16206$, has $c^2\varepsilon=0.17$ and ratio $0.8827$). Every ratio is at most
$0.968582<62/64$, so (0.3) holds with $x_0\ge61$, which Theorem 1's hypothesis $x_0\ge100$ covers. So (0.1) holds
with the printed $\mathcal E_2$ at all these points.

## 2. Inputs

1. **Zero count.** $N(t)=\#\{\rho:0<\gamma\le t\}$, $M(t)=\frac t{2\pi}\log\frac t{2\pi}-\frac t{2\pi}+\frac78$,
   $|N(t)-M(t)|\le Q(t)$ for $t\ge1$. This is `ZeroCount.v1.rvm_error_bound` (Rosser via Chirre-Helfgott).
   Hasanalizade-Shen-Wong or Rosser's own `Rosser1941.v1.theorem_19` would do as well; the counting error
   is $10^{-9}$ to $10^{-6}$ of a slack of $0.12$.
2. $0<\beta<1$, the symmetries in section 0, and $\lambda_{c,\varepsilon}\ge1$ (only for (0.2), not for Lemma A).
3. Elementary integrals: $\int_0^\infty\frac{\log(1+v^2)}{1+v^2}dv=\pi\log2$; $\int_0^\infty\frac{\cos av}{1+v^2}dv=\frac\pi2e^{-a}$.

## 3. Zeros on the line: $S_{\rm on}=\sum_{\gamma>T}f(\gamma)$, $f(t)=|\ell(t)|/t$

Substitute $t=T\sqrt{1+v^2}$, $v\ge0$. Then $\varepsilon^2t^2-c^2=c^2v^2$, so
$f=\frac{\varepsilon}{\sinh c}\,g(v)$, $g(v)=\frac{|\operatorname{sinc}(cv)|}{\sqrt{1+v^2}}$, and $f\,dt=\frac{|\sin cv|}{\sinh c\,(1+v^2)}dv$.
$f$ is absolutely continuous and $f(t)=O(t^{-2})$.

**Stieltjes.** With $E=N-M$, for $X>T$,
$\sum_{T<\gamma\le X}f(\gamma)=\int_T^Xf\,dM+f(X)E(X)-f(T)E(T)-\int_T^XE\,f'\,dt$. Letting $X\to\infty$:

$$S_{\rm on}\le\int_T^\infty fM'\,dt+f(T)Q(T)+\int_T^\infty Q|f'|\,dt.\tag{3.1}$$

**Main term.** $M'(t)=\frac1{2\pi}\log\frac t{2\pi}$ and $\log\frac t{2\pi}=\log\frac T{2\pi}+\frac12\log(1+v^2)$, so
$$\int_T^\infty fM'=\frac1{2\pi\sinh c}\Bigl[I(c)\log\tfrac T{2\pi}+\tfrac12\!\int_0^\infty\!\tfrac{|\sin cv|\log(1+v^2)}{1+v^2}dv\Bigr]
\le\frac{\log(T/2\pi)+\frac\pi2\log2}{2\pi\sinh c},\tag{3.2}$$
where $I(c)=\int_0^\infty\frac{|\sin cv|}{1+v^2}dv=1-2\sum_{k\ge1}\frac{e^{-2kc}}{4k^2-1}<1$. This comes from the Fourier
series $|\sin u|=\frac2\pi-\frac4\pi\sum_{k\ge1}\frac{\cos2ku}{4k^2-1}$, uniformly convergent, integrated termwise against
$1/(1+v^2)$ with $\int_0^\infty\frac{\cos av}{1+v^2}dv=\frac\pi2e^{-a}$. In the second integral $|\sin|\le1$ and the full
$\int_0^\infty\frac{\log(1+v^2)}{1+v^2}dv=\pi\log2$.

**Counting error.** $f(T)=\varepsilon/\sinh c$. In $v$, $Q(T\sqrt{1+v^2})=Q(T)+\frac1{10}\log(1+v^2)$ and
$\int_T^\infty Q|f'|dt=\frac\varepsilon{\sinh c}\int_0^\infty Q(T\sqrt{1+v^2})|g'(v)|dv$, with
$|g'|\le\frac{c|\operatorname{sinc}'(cv)|}{\sqrt{1+v^2}}+\frac{|\operatorname{sinc}(cv)|\,v}{(1+v^2)^{3/2}}$ a.e. So

$$f(T)Q(T)+\int_T^\infty Q|f'|\le\frac\varepsilon{\sinh c}\Bigl[Q(T)(1+A+B)+\tfrac1{10}(A'+B')\Bigr],\tag{3.3}$$

using $|\operatorname{sinc}'(u)|\le\min(u/3,\,2/u)$ (from $\operatorname{sinc}'(u)=-\int_0^1s\sin(su)ds$ and
$|\operatorname{sinc}'|\le1/u+1/u^2$) and $|\operatorname{sinc}|\le1$:

$$A=\int_0^\infty\frac{|\operatorname{sinc}'(u)|}{\sqrt{1+u^2/c^2}}du\le\frac16+2\!\int_{1/c}^\infty\!\frac{dw}{w\sqrt{1+w^2}}=\frac16+2\operatorname{asinh}c,\qquad
B\le\int_0^\infty\frac{v\,dv}{(1+v^2)^{3/2}}=1,\tag{3.4}$$
$$A'\le\int_0^{1/c}\!\frac{c^2v^3}3+\int_{1/c}^1\!2v+\int_1^\infty\!\frac{2\log(2v^2)}{v^2}\le\frac1{12c^2}+1+2\log2+4,\qquad
B'\le\int_0^\infty\frac{v\log(1+v^2)}{(1+v^2)^{3/2}}dv=2.\tag{3.5}$$

($A'$ and $B'$ carry the extra $\log(1+v^2)$; on $[0,1]$ it is $\le v^2$, on $[1,\infty)$ it is $\le\log 2v^2$. The middle
integral is $1-1/c^2\le1$.)

## 4. Zeros off the line: $S_{\rm off}=\sum_{\gamma>T}\Delta(\gamma)/\gamma$

$|\ell(\gamma-iy)|\le|\ell(\gamma)|+\Delta(\gamma)$ with $\Delta(t)=\sup_{|y|\le1/2}|\ell(t-iy)-\ell(t)|$, so $S\le S_{\rm on}+S_{\rm off}$.

**Perturbation.** $\varepsilon^2(t-iy)^2-c^2=z_0+\delta$ with $z_0=c^2v^2$,
$\delta=-\varepsilon^2y^2-2i\varepsilon^2ty$, $|\delta|\le m(v):=c\varepsilon\sqrt{1+v^2}+\varepsilon^2/4$.
From $S(w)=\int_0^1\cos(s\sqrt w)ds$: $S'(w)=-\frac12\int_0^1s^2\operatorname{sinc}(s\sqrt w)ds$ and, for $w\ne0$,
$S'(w)=\frac{\cos\sqrt w-S(w)}{2w}$. With $|\cos\omega|,|\operatorname{sinc}\omega|\le\cosh\operatorname{Im}\omega$:

$$|S'(w)|\le\cosh(\operatorname{Im}\sqrt w)\,\min\bigl(\tfrac16,\ \tfrac1{|w|}\bigr).\tag{4.1}$$

On the segment $[z_0,z_0+\delta]$: $\operatorname{Re}w\ge c^2v^2-\varepsilon^2/4$, $|\operatorname{Im}w|\le c\varepsilon\sqrt{1+v^2}$. If $v\le1/c$,
$|\operatorname{Im}\sqrt w|^2=\frac{|w|-\operatorname{Re}w}2\le\frac{\sqrt2c\varepsilon+\varepsilon^2/2}2\le2c\varepsilon$. If $v\ge1/c$, then
$\operatorname{Re}w\ge c^2v^2/2$ and $|\operatorname{Im}\sqrt w|\le\frac{|\operatorname{Im}w|}{2\sqrt{\operatorname{Re}w}}\le\frac{\varepsilon\sqrt{1+c^2}}{\sqrt2}\le\sqrt2c\varepsilon\le\sqrt{2c\varepsilon}$
(using $c\ge1$, $c\varepsilon\le1$). Hence $\cosh\operatorname{Im}\sqrt w\le C_h$ throughout, and

$$\Delta\le\frac{c\,C_h}{\sinh c}\cdot\frac{m_1}6\ \ (0<v\le1),\qquad
\Delta\le\frac{c\,C_h}{\sinh c}\cdot2c\varepsilon v\cdot\frac2{c^2v^2}=\frac{4C_h\varepsilon}{v\sinh c}\ \ (v\ge1),\tag{4.2}$$

using $m(v)\le m(1)=m_1$ on $[0,1]$, and on $[1,\infty)$ $m(v)\le2c\varepsilon v$, $|w|\ge c^2v^2/2$.

**Summing.** For $T<\gamma\le\sqrt2T$: $\sum1/\gamma\le(N(\sqrt2T)-N(T))/T\le\frac{(\sqrt2-1)\log(\sqrt2T/2\pi)}{2\pi}+\frac{2Q(\sqrt2T)}T$
(mean value theorem, $M'$ increasing). For $\gamma>a=\sqrt2T$ use $h(t)=1/(t\,v(t))$, decreasing: by Stieltjes and
$M-Q\le N\le M+Q$,
$$\textstyle\sum_{\gamma>a}h(\gamma)\le2Q(a)h(a)+\int_a^\infty h\,(M'+Q')\,dt,\tag{4.3}$$
and $dt/(t\,v)=dv/(1+v^2)$ turns the integral into
$\int_1^\infty\frac{1}{1+v^2}\bigl[\frac{\log(T/2\pi)}{2\pi}+\frac{\log(1+v^2)}{4\pi}+\frac{1}{5\sqrt2T}\bigr]dv\le\frac{\log(T/2\pi)}8+\frac{\log2}4+\frac{\pi}{20\sqrt2T}$,
bounding $\int_1^\infty\frac{\log(1+v^2)}{1+v^2}dv$ by the full $\int_0^\infty=\pi\log2$ and using $t\ge\sqrt2T$ in $Q'(t)=\frac1{5t}$.
These give the last two lines of $B(c,T)$, and Lemma A follows from (3.1) to (4.3).

## 5. Proof of Corollary B

$c^2\varepsilon\le10^{-4}$ gives $\varepsilon\le10^{-4}$, $c\varepsilon\le10^{-4}$, $T\ge10^4$, $C_h\le1.0002$, and
$\varepsilon\operatorname{asinh}c\le10^{-4}\operatorname{asinh}(c)/c^2\le10^{-4}\operatorname{asinh}1$. Term by term:
counting error $\le3.93\cdot10^{-4}Q(T)+8.5\cdot10^{-5}$; first off-line term $\le2.36\cdot10^{-5}(0.066\log T+8\cdot10^{-4})$;
second $\le4.001\cdot10^{-4}\cdot0.125\log T$. So $B-\text{main}\le1.31\cdot10^{-4}\log T+9\cdot10^{-4}$, while
$0.16\log T-\text{main}=(0.16-\frac1{2\pi})\log T+\frac{\log2\pi-\frac\pi2\log2}{2\pi}\ge8.45\cdot10^{-4}\log T+0.1192$.
Then $r\le r_B-0.1183/(0.16\log T)$, and (0.3) at $x_0=446$ is $r_B<447/449$.

## 6. Rigor of each step

- (0.2), (0.3): pairing, $\lambda\ge1$ and the constant 2 are analytic. The symmetry of the zeros with multiplicity is classical.
- (3.1), (4.3): Stieltjes against $N$, analytic. The $N(t)$ bound is the only imported input.
- (3.2): analytic, closed forms ($I(c)<1$ from the Fourier series of $|\sin|$; the second integral $\le\pi\log2$).
- (3.3) to (3.5), (4.1), (4.2): analytic, elementary inequalities.
- Corollary B: analytic (section 5). `tail_bound.py` also checks six corners in Arb.
- Corollary C: Arb balls at 256 bits on a finite closed form. No quadrature, no truncation, no zeros.
- Not part of the proof, and not in this directory: a float cross-check with Odlyzko's zeros to 74920 (actual tail
  plus a density estimate past 74920) sits 5% to 17% under the on-line bound at six small $(c,T)$.

## 7. Limits

- The general range is $c\ge1$, $c^2\varepsilon\le10^{-4}$, $x_0\ge446$, plus any point where $B\le rG$ with (0.3). The printed Theorem 1
  allows $c\ge3$, $\varepsilon<10^{-3}$; there the off-line bound (4.2) is too crude once $c^2\varepsilon\gtrsim1$
  (first failure on a grid: $c\approx53$, $\varepsilon=10^{-3}$). So Theorem 1 as a universal statement is not
  repaired here, only on that range.
- This closes the $\mathcal E_2$ step. $\mathcal E_1$ (Props. 1-2), the explicit formula and the tables' $\mathcal E_3$
  values (sums over zeros up to $T$) were not re-audited.

## 8. IEANTN and Lean

- Lemma A needs no RH node; its one input is `ZeroCount.v1.rvm_error_bound` (or `Rosser1941.v1.theorem_19`).
- A node conclusion in the one-sided form avoids the pairing (0.2), which needs `zetaOrder` symmetric under
  $\rho\mapsto1-\bar\rho$: for $1\le c$, $10^4c^3\le T$, summability and
  $\sum_{\gamma>T}\|\ell_{c,c/T}(\gamma-i(\beta-\frac12))\|/\gamma\le0.16\,e^{0.71\sqrt{c^2/T}}\log T/\sinh c$,
  with a node-local complex kernel (the existing `Buthe2016.v3.loganEll` is real-only).
- `Solutions/CH2.v1/Section7Zeros.lean` already has the Stieltjes step for decreasing weights against
  `ZeroCount.v1` (`lehman_antitone`), which is (4.3). (3.1) needs a signed version with a $\int Q|f'|$ term.
