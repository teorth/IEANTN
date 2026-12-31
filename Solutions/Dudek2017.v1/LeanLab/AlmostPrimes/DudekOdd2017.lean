module

public import LeanLab.AlmostPrimes.U1504DudekAll

/-!
# Dudek 2017 Theorem 1, the odd case beside `dudek_even_fast`, run 20261205T1625Z-lean, I-5067

AI wrote the Lean code. KNOWN mathematics, Dudek 2017 Theorem 1, arXiv 1410.7459. Binary
Goldbach is open.

The paper's own argument for odd `n`: for `n ≥ 10^10` an analytic count with the Ramaré and Rumely
1996 bounds for primes in progressions, for odd `3 ≤ n < 10^10` a direct computation. A short
argument through `n - 2` alone cannot work: `11 - 2 = 9` is not square-free, and for odd `n` and an
odd prime `p` the number `n - p` is even, so it is square-free only when it is `2 mod 4`, which
needs primes in a class `mod 4`, a Dirichlet type input. The even case gives nothing here.

The lab's version, U-1504, needs only a lower bound in the classes `mod 12` from `10^9`, and the
finite part to `10^9` is the PROVED split chain `U1497DudekAll.sqf_upTo_1e9_split`.

* `dudek_odd_from_ap12From`: every odd `N > X` for any `X ≥ 10^9`, from the class bound from `X`
  only. PROVED, a restatement of `U1504DudekOdd12.dudek_odd_from_1e9_ap12` with the cited
  bound used only at `x = N`.
* `ap12From_1e9_of_leaves`: the class bound from `10^9`, from bounds on two ranges. PROVED.
* `dudek_odd_of_ap12`: the odd case, CONDITIONAL ON `AP12Lower 0.21` only. PROVED.
* `dudek_odd_of_sqf_1e10`: the paper's own split, CONDITIONAL ON the finite check `SqfUpTo (10^10)`
  and the class bound from `10^10` only. PROVED.

The lab file also held two open leaves for the class bound and two theorems that rest on them;
they are not used by this entry, which proves the class bound in `TwistedCheb12`, and were removed
from this copy.
-/

@[expose] public section

open Finset Real

namespace LeanLab.AlmostPrimes.DudekOdd2017

open LeanLab.AlmostPrimes.U1437DudekFast LeanLab.AlmostPrimes.U1504DudekOdd12
open LeanLab.AlmostPrimes.U1445DudekOdd LeanLab.Verifications.U1437Fast

/-- The class bound at modulus `12` for every integer `x ≥ X`: more than `c x / log x` primes
`p ≤ x` in each class `a mod 12` prime to `12`. At `X = 10^9` this is `AP12Lower c`.
It is meant for `X ≥ 2`. For `X ≤ 1` it is false for every `c`: at `x = 1` and `a = 1` there are
no primes up to `1`, so the count on the right is `0`, and `Real.log 1 = 0`, so the left side
`c · 1 / 0` is `0` in Lean, giving `0 < 0`. The proved bound uses `X = 10^9`. -/
def AP12LowerFrom (c : ℝ) (X : ℕ) : Prop :=
  ∀ a x : ℕ, Nat.Coprime a 12 → X ≤ x →
    c * (x : ℝ) / Real.log x < ((primesAP x 12 a).card : ℝ)

theorem ap12LowerFrom_1e9_iff (c : ℝ) : AP12LowerFrom c (10 ^ 9) ↔ AP12Lower c := Iff.rfl

theorem ap12LowerFrom_mono {c : ℝ} {X Y : ℕ} (h : AP12LowerFrom c X) (hXY : X ≤ Y) :
    AP12LowerFrom c Y :=
  fun a x ha hx => h a x ha (le_trans hXY hx)

/-- **Odd `N > X`, `X ≥ 10^9`, from the class bound from `X` only.** PROVED. The proof of
`U1504DudekOdd12.dudek_odd_from_1e9_ap12`, which uses the cited bound only at `x = N`. -/
theorem dudek_odd_from_ap12From {X : ℕ} (hX : 10 ^ 9 ≤ X) (hA : AP12LowerFrom 0.21 X)
    (N : ℕ) (hO : Odd N) (hN : X < N) :
    ∃ p, p.Prime ∧ p < N ∧ Squarefree (N - p) := by
  by_contra hno
  have hN9 : 10 ^ 9 ≤ N := le_trans hX hN.le
  have hNR : (10 ^ 9 : ℝ) ≤ N := by exact_mod_cast hN9
  have hNpos : (0 : ℝ) < N := by linarith
  set L := Real.log N with hLdef
  have hL : 20.7 ≤ L := log_ge_207 hNR
  have hLpos : 0 < L := by linarith
  obtain ⟨a, ha12, ha⟩ := exists_class12 hO
  have hlow := hA a N ha12 hN.le
  rw [← hLdef] at hlow
  have hcount := card_le_of_no_rep_12 (80 * ⌈L⌉₊) ha hno
  have hbad := bad_sum_ge19 N hNR
  rw [← hLdef] at hbad
  have hsm := small12_le N a hNR
  rw [← hLdef] at hsm
  have hX0 : 0 < (N : ℝ) / L := div_pos hNpos hLpos
  have r1 : 0.11 * (N : ℝ) / L = 0.11 * ((N : ℝ) / L) := by ring
  have r2 : 0.0977 * (N : ℝ) / L = 0.0977 * ((N : ℝ) / L) := by ring
  have r3 : 0.21 * (N : ℝ) / L = 0.21 * ((N : ℝ) / L) := by ring
  rw [r1] at hbad
  rw [r2] at hsm
  rw [r3] at hlow
  linarith

/-- `BMORCor16` gives the class bound from `10^9`. PROVED. -/
theorem ap12From_1e9_of_bmor (hB : BMORCor16) : AP12LowerFrom 0.21 (10 ^ 9) :=
  ap12Lower_of_bmor hB

/-- The class bound from `10^9`, from bounds on the two ranges. PROVED given them. -/
theorem ap12From_1e9_of_leaves (hhi : AP12LowerFrom 0.21 (10 ^ 10))
    (hmid : ∀ a x : ℕ, Nat.Coprime a 12 → 10 ^ 9 ≤ x → x < 10 ^ 10 →
      0.21 * (x : ℝ) / Real.log x < ((primesAP x 12 a).card : ℝ)) :
    AP12LowerFrom 0.21 (10 ^ 9) := by
  intro a x ha hx
  by_cases h : x < 10 ^ 10
  · exact hmid a x ha hx h
  · exact hhi a x ha (by omega)

/-- **The odd case, CONDITIONAL ON `AP12Lower 0.21` only.** PROVED. Same conclusion as
`U1437DudekAll.dudek_even_fast`. -/
theorem dudek_odd_of_ap12 (hA : AP12Lower 0.21) (N : ℕ) (_hO : Odd N) (h3 : 3 ≤ N) :
    ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ Squarefree m ∧ N = p + m :=
  LeanLab.AlmostPrimes.U1504DudekAll.dudek_all_ap12_pm hA N h3

/-- **The paper's own split, CONDITIONAL ON `SqfUpTo (10^10)` and the class bound from `10^10`.**
PROVED. With a kernel chain to `10^10` no class bound below `10^10` is needed. -/
theorem dudek_odd_of_sqf_1e10 (hS : SqfUpTo (10 ^ 10)) (hA : AP12LowerFrom 0.21 (10 ^ 10))
    (N : ℕ) (hO : Odd N) (h3 : 3 ≤ N) :
    ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ Squarefree m ∧ N = p + m := by
  rw [← dudekAt_iff]
  by_cases hN : N ≤ 10 ^ 10
  · exact hS N h3 hN
  · exact dudek_odd_from_ap12From (by norm_num) hA N hO (by omega)

end LeanLab.AlmostPrimes.DudekOdd2017
