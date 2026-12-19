/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import LogBounds
import LogIntegral
import Stieltjes

/-!
# Small range `[2, 3000]` and certified `C_3000` for `ButheNumericsRiemannPi.v1`

Verifies `|li(x) - π*(x)| < √x / log x` for every real `x ∈ [2, 3000]` via:
1. Structurally recursive prime-power detector `primePowInfo n` (zero `WellFounded.fix`);
2. 32 quarter-steps on `[2, 10)` using `li_two_bounds`, midpoint/trapezoid quadrature, and
   exact monotonicity of `√x / log x` around `e² ∈ (7.25, 7.5)`;
3. 2,990 integer steps on `[10, 3000)` accumulating certified `log`, `li`, `π*`, and `ψ` bounds,
   using 2-step Newton `sqLo` checked by `sqLo * sqLo ≤ target` (zero `Nat.sqrt`);
4. Extraction of `0 ≤ C_3000 ≤ 0.48` at `a = 3000` to hand off to `LargeRange`.

Zero `native_decide`: every numerical check uses pure kernel reduction (`decide +kernel`).
-/

open Real MeasureTheory Set Finset
open scoped ArithmeticFunction.vonMangoldt

namespace ButheNumericsRiemannPi.v1.Dev

/-- `lcm(1, 2, ..., 11) = 27720`, common denominator for all prime-power weights `1/k` below `2¹² = 4096`. -/
def LCM11 : ℕ := 27720

theorem LCM11_pos : (0 : ℝ) < (LCM11 : ℝ) := by norm_num [LCM11]

/-- Structurally recursive smallest odd factor finder (zero `WellFounded.fix`). -/
def minFacLoop (n d : ℕ) : ℕ → ℕ
  | 0 => n
  | fuel + 1 =>
    if n < d * d then n
    else if n % d == 0 then d
    else minFacLoop n (d + 2) fuel

/-- Structurally recursive smallest prime factor for `2 ≤ n ≤ 3000` (`67² = 4489 > 3000`). -/
def smallMinFac (n : ℕ) : ℕ :=
  if n % 2 == 0 then 2 else minFacLoop n 3 32

theorem minFacLoop_spec : ∀ fuel n d : ℕ,
    3 ≤ n → n % 2 = 1 → 3 ≤ d → d % 2 = 1 →
    n < (d + 2 * fuel) * (d + 2 * fuel) →
    (∀ k, 2 ≤ k → k < d → ¬ k ∣ n) →
    let p := minFacLoop n d fuel
    p.Prime ∧ p ∣ n := by
  intro fuel
  induction fuel with
  | zero =>
    intro n d hn hodd hd3 _ hlt hprev
    simp only [minFacLoop, Nat.mul_zero, Nat.add_zero] at hlt ⊢
    refine ⟨?_, dvd_rfl⟩
    by_contra hnp
    have hmf_p := Nat.minFac_prime (by omega : n ≠ 1)
    have hmf_ge2 : 2 ≤ n.minFac := hmf_p.two_le
    have hmf_sq : n.minFac * n.minFac ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hmf_lt : n.minFac < d := by
      by_contra hge
      have hdm : d ≤ n.minFac := by omega
      have : d * d ≤ n.minFac * n.minFac := Nat.mul_le_mul hdm hdm
      omega
    exact hprev n.minFac hmf_ge2 hmf_lt (Nat.minFac_dvd n)
  | succ fuel ih =>
    intro n d hn hodd hd3 hdodd hlt hprev
    unfold minFacLoop
    by_cases hsq : n < d * d
    · simp only [hsq, ↓reduceIte]
      refine ⟨?_, dvd_rfl⟩
      by_contra hnp
      have hmf_p := Nat.minFac_prime (by omega : n ≠ 1)
      have hmf_ge2 : 2 ≤ n.minFac := hmf_p.two_le
      have hmf_sq : n.minFac * n.minFac ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
      have hmf_lt : n.minFac < d := by
        by_contra hge
        have hdm : d ≤ n.minFac := by omega
        have : d * d ≤ n.minFac * n.minFac := Nat.mul_le_mul hdm hdm
        omega
      exact hprev n.minFac hmf_ge2 hmf_lt (Nat.minFac_dvd n)
    · simp only [hsq, ↓reduceIte]
      by_cases hdiv : n % d = 0
      · have hbe : (n % d == 0) = true := beq_iff_eq.mpr hdiv
        simp only [hbe, ↓reduceIte]
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hdiv
        refine ⟨?_, hdvd⟩
        by_contra hnp
        have hmf_p := Nat.minFac_prime (by omega : d ≠ 1)
        have hmf_ge2 : 2 ≤ d.minFac := hmf_p.two_le
        have hmf_lt : d.minFac < d := by
          have hsq' : d.minFac * d.minFac ≤ d := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
          nlinarith
        exact hprev d.minFac hmf_ge2 hmf_lt (dvd_trans (Nat.minFac_dvd d) hdvd)
      · have hbe : (n % d == 0) = false := beq_false_of_ne hdiv
        simp only [hbe, Bool.false_eq_true, ↓reduceIte]
        have hnd : ¬ d ∣ n := fun h ↦ hdiv (Nat.mod_eq_zero_of_dvd h)
        have hnd1 : ¬ (d + 1) ∣ n := fun h ↦ by
          have h2 : 2 ∣ d + 1 := by omega
          have := dvd_trans h2 h
          omega
        refine ih n (d + 2) hn hodd (by omega) (by omega)
          (by rw [show d + 2 + 2 * fuel = d + 2 * (fuel + 1) by omega]; exact hlt) ?_
        intro k hk2 hkd2
        by_cases hkd : k < d
        · exact hprev k hk2 hkd
        · have : k = d ∨ k = d + 1 := by omega
          rcases this with rfl | rfl
          · exact hnd
          · exact hnd1

theorem smallMinFac_spec {n : ℕ} (hn2 : 2 ≤ n) (hn3000 : n ≤ 3000) :
    (smallMinFac n).Prime ∧ smallMinFac n ∣ n := by
  unfold smallMinFac
  by_cases hev : n % 2 = 0
  · have hbe : (n % 2 == 0) = true := beq_iff_eq.mpr hev
    simp only [hbe, ↓reduceIte]
    exact ⟨Nat.prime_two, Nat.dvd_of_mod_eq_zero hev⟩
  · have hbe : (n % 2 == 0) = false := beq_false_of_ne hev
    simp only [hbe, Bool.false_eq_true, ↓reduceIte]
    have hodd : n % 2 = 1 := by omega
    refine minFacLoop_spec 32 n 3 (by omega) hodd le_rfl rfl (by omega) ?_
    intro k hk2 hk3
    have : k = 2 := by omega
    subst this
    omega

/-- Repeatedly divide `p` out of `n`, returning `(exponent, cofactor)`. -/
def divOutAux (p n k : ℕ) : ℕ → ℕ × ℕ
  | 0 => (k, n)
  | fuel + 1 =>
    if n % p == 0 then divOutAux p (n / p) (k + 1) fuel else (k, n)

theorem divOutAux_spec : ∀ fuel p n k : ℕ, 2 ≤ p → 0 < n → n < 2 ^ fuel →
    let res := divOutAux p n k fuel
    k ≤ res.1 ∧ p ^ (res.1 - k) * res.2 = n ∧ 0 < res.2 ∧ ¬ (p ∣ res.2) := by
  intro fuel
  induction fuel with
  | zero =>
    intro p n k _ hn hlt
    simp at hlt; omega
  | succ fuel' ih =>
    intro p n k hp hn hlt
    simp only [divOutAux]
    by_cases hmod : n % p = 0
    · have hbe : (n % p == 0) = true := beq_iff_eq.mpr hmod
      simp only [hbe, ↓reduceIte]
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hnp_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hdvd) (by omega)
      have hnp_lt : n / p < 2 ^ fuel' := by
        have h1 : 2 * (n / p) ≤ p * (n / p) := Nat.mul_le_mul_right _ hp
        have h2 : p * (n / p) = n := Nat.mul_div_cancel' hdvd
        rw [pow_succ'] at hlt
        omega
      have hrec := ih p (n / p) (k + 1) hp hnp_pos hnp_lt
      rcases hrec with ⟨hk_le, hmul, hpos, hndvd⟩
      refine ⟨by omega, ?_, hpos, hndvd⟩
      have hexp : (divOutAux p (n / p) (k + 1) fuel').1 - k =
          ((divOutAux p (n / p) (k + 1) fuel').1 - (k + 1)) + 1 := by omega
      rw [hexp, pow_succ', mul_assoc, hmul, Nat.mul_div_cancel' hdvd]
    · have hbe : (n % p == 0) = false := beq_false_of_ne hmod
      simp only [hbe, Bool.false_eq_true, ↓reduceIte]
      have hndvd : ¬ p ∣ n := fun h ↦ hmod (Nat.mod_eq_zero_of_dvd h)
      exact ⟨le_rfl, by simp, hn, hndvd⟩

/-- Returns `(p, k)` if `n = p^k` is a prime power (`n ≤ 3000`), and `(0, 0)` otherwise. -/
def primePowInfo (n : ℕ) : ℕ × ℕ :=
  if n < 2 then (0, 0)
  else
    let p := smallMinFac n
    let res := divOutAux p n 0 16
    if res.2 == 1 then (p, res.1) else (0, 0)

theorem primePowInfo_spec {n : ℕ} (hn : n ≤ 3000) :
    let info := primePowInfo n
    (info.2 = 0 ∧ Λ n = 0 ∧ ppWeight n = 0) ∨
    (info.1.Prime ∧ 1 ≤ info.2 ∧ info.2 ≤ 11 ∧ info.2 ∣ LCM11 ∧ info.1 ^ info.2 = n ∧
      Λ n = log (info.1 : ℝ) ∧ ppWeight n = ((LCM11 / info.2 : ℕ) : ℝ) / LCM11) := by
  by_cases hlt2 : n < 2
  · simp only [primePowInfo, hlt2, ↓reduceIte]
    left
    have h01 : n = 0 ∨ n = 1 := by omega
    rcases h01 with rfl | rfl
    · exact ⟨trivial, by simp, ppWeight_zero⟩
    · exact ⟨trivial, by simp, ppWeight_one⟩
  · have hn2 : 2 ≤ n := by omega
    have hlt16 : n < 2 ^ 16 := by omega
    set p := smallMinFac n
    obtain ⟨hp, hpdvd⟩ := smallMinFac_spec hn2 hn
    have hspec := divOutAux_spec 16 p n 0 hp.two_le (by omega) hlt16
    rcases hspec with ⟨_, hmul, hrest_pos, hndvd⟩
    simp only [Nat.sub_zero] at hmul
    by_cases hrest1 : (divOutAux p n 0 16).2 = 1
    · have hbe : ((divOutAux p n 0 16).2 == 1) = true := beq_iff_eq.mpr hrest1
      simp only [primePowInfo, hlt2, ↓reduceIte, p, hbe]
      right
      rw [hrest1, mul_one] at hmul
      set k := (divOutAux p n 0 16).1
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have : k = 0 := by omega
        rw [this, pow_zero] at hmul
        omega
      have hk11 : k ≤ 11 := by
        have h2k : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        have : 2 ^ k ≤ 3000 := h2k.trans (hmul ▸ hn)
        by_contra hgt
        have h12 : 2 ^ 12 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at h12
        omega
      have hkdvd : k ∣ LCM11 := by
        interval_cases k <;> norm_num [LCM11]
      have hlam : Λ n = log (p : ℝ) := by
        rw [← hmul, ArithmeticFunction.vonMangoldt_apply_pow (by omega : k ≠ 0),
          ArithmeticFunction.vonMangoldt_apply_prime hp]
      have hpp : ppWeight n = ((LCM11 / k : ℕ) : ℝ) / LCM11 := by
        rw [← hmul, ppWeight_pow_prime hp hk1]
        have hmulL : (LCM11 / k) * k = LCM11 := Nat.div_mul_cancel hkdvd
        have hmulL' : ((LCM11 / k : ℕ) : ℝ) * (k : ℝ) = (LCM11 : ℝ) := by exact_mod_cast hmulL
        have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
        field_simp [hk0, LCM11_pos.ne']
        linarith
      exact ⟨hp, hk1, hk11, hkdvd, hmul, hlam, hpp⟩
    · have hbe : ((divOutAux p n 0 16).2 == 1) = false := beq_false_of_ne hrest1
      simp only [primePowInfo, hlt2, ↓reduceIte, p, hbe, Bool.false_eq_true]
      left
      have hnotpp : ¬ IsPrimePow n := by
        rintro ⟨q, m, hq, hm, hqm⟩
        have hq' : q.Prime := hq.nat_prime
        have hrest_ge2 : 2 ≤ (divOutAux p n 0 16).2 := by omega
        set r := (divOutAux p n 0 16).2.minFac
        have hr : r.Prime := Nat.minFac_prime (by omega)
        have hrdvd : r ∣ (divOutAux p n 0 16).2 := Nat.minFac_dvd _
        have hr_ne_p : r ≠ p := fun h ↦ hndvd (h ▸ hrdvd)
        have hpdvd_qm : p ∣ q ^ m := hqm ▸ hpdvd
        have hrdvd_n : r ∣ n := hmul ▸ dvd_mul_of_dvd_right hrdvd _
        have hrdvd_qm : r ∣ q ^ m := hqm ▸ hrdvd_n
        have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq').mp (hp.dvd_of_dvd_pow hpdvd_qm)
        have hrq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq').mp (hr.dvd_of_dvd_pow hrdvd_qm)
        exact hr_ne_p (hrq.trans hpq.symm)
      exact ⟨trivial, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnotpp,
        ppWeight_eq_zero_of_not_isPrimePow hnotpp⟩

/-! ### Monotonicity of `√x / log x` around `e²` and square-root helper -/

theorem sqrt_div_log_hasDerivAt {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun t : ℝ ↦ √t / log t) ((log x - 2) / (2 * √x * log x ^ 2)) x := by
  have hx0 : 0 < x := by linarith
  have hlog : 0 < log x := log_pos hx
  have hsq : 0 < √x := Real.sqrt_pos.mpr hx0
  have hd1 : HasDerivAt Real.sqrt (1 / (2 * √x)) x := Real.hasDerivAt_sqrt hx0.ne'
  have hd2 : HasDerivAt log (1 / x) x := by simpa using Real.hasDerivAt_log hx0.ne'
  refine (hd1.div hd2 hlog.ne').congr_deriv ?_
  have hsq2 : √x * √x = x := Real.mul_self_sqrt hx0.le
  field_simp [hx0.ne', hlog.ne', hsq.ne']
  nlinarith [hsq2]

theorem sqrt_div_log_antitone :
    AntitoneOn (fun t : ℝ ↦ √t / log t) (Ioc (1 : ℝ) (exp 2)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioc 1 (exp 2))
  · exact fun x hx ↦ (sqrt_div_log_hasDerivAt hx.1).continuousAt.continuousWithinAt
  · exact fun x hx ↦ (sqrt_div_log_hasDerivAt (interior_subset hx).1).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' := interior_subset hx
    rw [(sqrt_div_log_hasDerivAt hx'.1).deriv]
    have hx0 : 0 < x := by linarith [hx'.1]
    have hlog_le : log x ≤ 2 := by
      have := log_le_log hx0 hx'.2
      rwa [Real.log_exp] at this
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

theorem sqrt_div_log_monotone :
    MonotoneOn (fun t : ℝ ↦ √t / log t) (Ici (exp 2)) := by
  have he2 : (1 : ℝ) < exp 2 := by
    have := Real.exp_one_gt_d9
    have h2 : exp 2 = exp 1 * exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  apply monotoneOn_of_deriv_nonneg (convex_Ici (exp 2))
  · exact fun x hx ↦ (sqrt_div_log_hasDerivAt (lt_of_lt_of_le he2 hx)).continuousAt.continuousWithinAt
  · exact fun x hx ↦ (sqrt_div_log_hasDerivAt (lt_of_lt_of_le he2 (interior_subset hx))).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : exp 2 ≤ x := interior_subset hx
    rw [(sqrt_div_log_hasDerivAt (lt_of_lt_of_le he2 hx')).deriv]
    have hlog_ge : 2 ≤ log x := by
      have := log_le_log (Real.exp_pos 2) hx'
      rwa [Real.log_exp] at this
    exact div_nonneg (by linarith) (by positivity)

theorem exp_two_bounds : (7.25 : ℝ) < exp 2 ∧ exp 2 < 7.5 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have heq : exp 2 = exp 1 * exp 1 := by rw [← Real.exp_add]; norm_num
  constructor <;> nlinarith

theorem sqrt_div_log_min_all {x : ℝ} (hx : 1 < x) :
    (1359140914 : ℝ) / SCALE ≤ √x / log x := by
  have he2_sqrt : √(exp 2) = exp 1 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos 2).le (Real.exp_pos 1).le, ← Real.exp_add]
    norm_num
  have he2_val : √(exp 2) / log (exp 2) = exp 1 / 2 := by
    rw [he2_sqrt, Real.log_exp]
  have hge : exp 1 / 2 ≤ √x / log x := by
    rw [← he2_val]
    rcases le_or_gt x (exp 2) with h | h
    · exact sqrt_div_log_antitone ⟨hx, h⟩ ⟨by linarith [exp_two_bounds.1], le_rfl⟩ h
    · exact sqrt_div_log_monotone (mem_Ici.mpr le_rfl) (mem_Ici.mpr h.le) h.le
  have h1 := Real.exp_one_gt_d9
  norm_num [SCALE] at h1 ⊢
  linarith

theorem sq_scaled_le_sqrt {s n : ℕ} (h : s * s ≤ n * 1000000) :
    (s : ℝ) / 1000 ≤ √(n : ℝ) := by
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000)]
  have hsq' : (s : ℝ) * (s : ℝ) ≤ (n : ℝ) * 1000000 := by exact_mod_cast h
  have h1 : (s : ℝ) ^ 2 ≤ (√(n : ℝ) * 1000) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; nlinarith
  nlinarith [Real.sqrt_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) s]

theorem sq_quarter_le_sqrt {s j : ℕ} (h : s * s ≤ j * 250000) :
    (s : ℝ) / 1000 ≤ √((j : ℝ) / 4) := by
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000)]
  have hsq' : (s : ℝ) * (s : ℝ) ≤ (j : ℝ) * 250000 := by exact_mod_cast h
  have h1 : (s : ℝ) ^ 2 ≤ (√((j : ℝ) / 4) * 1000) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
  nlinarith [Real.sqrt_nonneg ((j : ℝ) / 4), Nat.cast_nonneg (α := ℝ) s]

/-- Strict call-by-value `ℕ` evaluation barrier for kernel `rfl` reduction. -/
def forceNat {α : Type _} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

@[simp]
theorem forceNat_eq {α : Type _} (n : ℕ) (f : ℕ → α) : forceNat n f = f n := by
  cases n <;> rfl

/-- Two-step Newton integer square-root update (zero `WellFounded.fix`, strict CBV). -/
def nextSq (target cur : ℕ) : ℕ :=
  forceNat ((cur + target / cur) / 2) fun s1 ↦
  forceNat ((s1 + target / s1) / 2) fun s2 ↦
  if s2 * s2 ≤ target then s2 else s2 - 1

/-! ### Part 1: Quarter-step verification on `[2, 10)` (`j = 8..39`) -/

/-- Exact `LCM11`-scaled value of `π*(n)` for `n ≤ 3000`. -/
def pistarScaled (n : ℕ) : ℕ :=
  (Finset.Ioc 0 n).sum fun m ↦
    let info := primePowInfo m
    if info.2 = 0 then 0 else LCM11 / info.2

theorem pistarScaled_spec {n : ℕ} (hn : n ≤ 3000) :
    IEANTN.riemannPrimeCounting (n : ℝ) = (pistarScaled n : ℝ) / LCM11 := by
  rw [riemannPrimeCounting_eq_sum_ppWeight (Nat.cast_nonneg n), Nat.floor_natCast]
  simp only [pistarScaled, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ 3000 := (Finset.mem_Ioc.mp hm).2.trans hn
  rcases primePowInfo_spec hm_le with ⟨hk0, _, hpp0⟩ | ⟨_, hk1, _, _, _, _, hpp⟩
  · simp [hk0, hpp0]
  · have hk_ne : (primePowInfo m).2 ≠ 0 := by omega
    simp [hk_ne, hpp]

theorem pistarScaled_succ (n : ℕ) :
    pistarScaled (n + 1) =
      pistarScaled n +
        (let info := primePowInfo (n + 1); if info.2 = 0 then 0 else LCM11 / info.2) := by
  simp only [pistarScaled]
  have hIoc : Finset.Ioc 0 (n + 1) = insert (n + 1) (Finset.Ioc 0 n) := by
    ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [hIoc, Finset.sum_insert (by simp), add_comm]

theorem riemannPrimeCounting_eq_of_floor {x : ℝ} {n : ℕ} (h1 : (n : ℝ) ≤ x) (h2 : x < (n + 1 : ℕ)) :
    IEANTN.riemannPrimeCounting x = IEANTN.riemannPrimeCounting (n : ℝ) := by
  have hx0 : 0 ≤ x := (Nat.cast_nonneg n).trans h1
  rw [riemannPrimeCounting_eq_sum_ppWeight hx0,
      riemannPrimeCounting_eq_sum_ppWeight (Nat.cast_nonneg n),
      Nat.floor_natCast, Nat.floor_eq_iff hx0 |>.mpr ⟨h1, by push_cast at h2; linarith⟩]

/-- State for quarter-step verification on `[2, 10)`. -/
structure QState where
  qLo : ℕ
  qHi : ℕ
  sqLo : ℕ
  pistarL : ℕ
  ok : Bool
deriving DecidableEq

def forceQState {α : Type _} (st : QState) (f : QState → α) : α :=
  match st with
  | ⟨a, b, c, d, e⟩ =>
    forceNat a fun a' ↦ forceNat b fun b' ↦ forceNat c fun c' ↦ forceNat d fun d' ↦
    match e with
    | false => f ⟨a', b', c', d', false⟩
    | true => f ⟨a', b', c', d', true⟩

@[simp]
theorem forceQState_eq {α : Type _} (st : QState) (f : QState → α) : forceQState st f = f st := by
  rcases st with ⟨a, b, c, d, e⟩
  cases e <;> simp [forceQState]

def qStep (j : ℕ) (st : QState) : QState :=
  forceNat (logRat (2 * j + 1) 8).2 fun mhi ↦
  forceNat (logRat j 4).1 fun alo ↦
  forceNat (logRat (j + 1) 4).1 fun blo ↦
  forceNat (st.qLo + (SCALE * SCALE) / (4 * mhi)) fun qLo' ↦
  forceNat (st.qHi + ceilDiv (SCALE * SCALE) (8 * alo) + ceilDiv (SCALE * SCALE) (8 * blo)) fun qHi' ↦
  forceNat (nextSq ((j + 1) * 250000) st.sqLo) fun sqNext ↦
  forceNat (
    if j + 1 ≤ 29 then
      let lhi := (logRat (j + 1) 4).2
      (sqNext * (SCALE / 1000) * SCALE) / lhi
    else if j = 29 then
      1359140914
    else
      let lhi := (logRat j 4).2
      (st.sqLo * (SCALE / 1000) * SCALE) / lhi) fun bndLo ↦
  let stepOk :=
    0 < mhi && 0 < alo && 0 < blo &&
    (st.sqLo * st.sqLo ≤ j * 250000) &&
    (sqNext * sqNext ≤ (j + 1) * 250000) &&
    (if j + 1 ≤ 29 then 0 < (logRat (j + 1) 4).2 else if j = 29 then true else 0 < (logRat j 4).2) &&
    (st.pistarL * SCALE < (st.qLo + bndLo) * LCM11) &&
    (qHi' * LCM11 < st.pistarL * SCALE + bndLo * LCM11)
  forceNat (
    if (j + 1) % 4 = 0 then
      let info := primePowInfo ((j + 1) / 4)
      st.pistarL + (if info.2 = 0 then 0 else LCM11 / info.2)
    else st.pistarL) fun pistarL' ↦
  ⟨qLo', qHi', sqNext, pistarL', if st.ok then stepOk else false⟩

def runQuarter : ℕ → QState
  | 0 => ⟨1042000000, 1051000000, 1414, LCM11, true⟩
  | m + 1 => forceQState (runQuarter m) fun st ↦ qStep (8 + m) st

theorem runQuarter_ok : (runQuarter 32).ok = true := by decide +kernel

theorem runQuarter_spec : ∀ m : ℕ, m ≤ 32 →
    (runQuarter m).ok = true →
    ((runQuarter m).qLo : ℝ) / SCALE ≤ IEANTN.li (((8 + m : ℕ) : ℝ) / 4) ∧
    IEANTN.li (((8 + m : ℕ) : ℝ) / 4) ≤ ((runQuarter m).qHi : ℝ) / SCALE ∧
    (runQuarter m).pistarL = pistarScaled ((8 + m) / 4) ∧
    ∀ x : ℝ, 2 ≤ x → x < ((8 + m : ℕ) : ℝ) / 4 →
      |IEANTN.li x - IEANTN.riemannPrimeCounting x| < √x / log x := by
  intro m
  induction m with
  | zero =>
    intro _ _
    simp only [runQuarter, Nat.add_zero]
    have h84 : ((8 : ℕ) : ℝ) / 4 = 2 := by norm_num
    rw [h84]
    refine ⟨li_two_bounds.1, li_two_bounds.2, by rfl, fun x h1 h2 ↦ by linarith⟩
  | succ m ih =>
    intro hm hok
    set j := 8 + m
    set st := runQuarter m
    set sqNext := nextSq ((j + 1) * 250000) st.sqLo
    set bndLo :=
      if j + 1 ≤ 29 then (sqNext * (SCALE / 1000) * SCALE) / (logRat (j + 1) 4).2
      else if j = 29 then 1359140914
      else (st.sqLo * (SCALE / 1000) * SCALE) / (logRat j 4).2
    have hok_split : st.ok = true ∧
        0 < (logRat (2 * j + 1) 8).2 ∧ 0 < (logRat j 4).1 ∧ 0 < (logRat (j + 1) 4).1 ∧
        st.sqLo * st.sqLo ≤ j * 250000 ∧
        sqNext * sqNext ≤ (j + 1) * 250000 ∧
        (if j + 1 ≤ 29 then 0 < (logRat (j + 1) 4).2 else if j = 29 then True else 0 < (logRat j 4).2) ∧
        st.pistarL * SCALE < (st.qLo + bndLo) * LCM11 ∧
        (st.qHi + ceilDiv (SCALE * SCALE) (8 * (logRat j 4).1) +
            ceilDiv (SCALE * SCALE) (8 * (logRat (j + 1) 4).1)) * LCM11 <
          st.pistarL * SCALE + bndLo * LCM11 := by
      simp only [runQuarter, forceQState_eq, qStep, forceNat_eq] at hok
      have hst_ok : (runQuarter m).ok = true := by
        cases h : (runQuarter m).ok
        · rw [h] at hok; simp at hok
        · rfl
      simp only [hst_ok, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
      refine ⟨hst_ok, hok.1.1.1.1.1.1.1, hok.1.1.1.1.1.1.2, hok.1.1.1.1.1.2,
        hok.1.1.1.1.2, hok.1.1.1.2, ?_, hok.1.2, hok.2⟩
      have htmp := hok.1.1.2
      split_ifs at htmp ⊢ <;> exact of_decide_eq_true htmp
    obtain ⟨hst_ok, hmhi_pos, halo_pos, hblo_pos, hsq_cur, hsq_next, hlhi_pos, hlt_lo, hlt_hi⟩ := hok_split
    obtain ⟨hqLo, hqHi, hpistar, hprev⟩ := ih (by omega) hst_ok
    change (st.qLo : ℝ) / SCALE ≤ IEANTN.li ((j : ℝ) / 4) at hqLo
    change IEANTN.li ((j : ℝ) / 4) ≤ (st.qHi : ℝ) / SCALE at hqHi
    have hS := SCALE_pos
    have hL := LCM11_pos
    have hj_ge2 : (2 : ℝ) ≤ (j : ℝ) / 4 := by
      have : (8 : ℝ) ≤ j := by exact_mod_cast (show 8 ≤ j by omega)
      linarith
    have hj_le : (j : ℝ) / 4 ≤ ((j + 1 : ℕ) : ℝ) / 4 := by
      gcongr; exact_mod_cast Nat.le_succ j
    have hmid_eq : ((j : ℝ) / 4 + ((j + 1 : ℕ) : ℝ) / 4) / 2 = ((2 * j + 1 : ℕ) : ℝ) / 8 := by
      push_cast; ring
    have hlen : ((j + 1 : ℕ) : ℝ) / 4 - (j : ℝ) / 4 = 1 / 4 := by push_cast; ring
    have hli_diff := li_sub_li hj_ge2 hj_le
    have hrm := logRat_spec (a := 2 * j + 1) (b := 8) (by norm_num) (by omega) (by omega)
    have hra := logRat_spec (a := j) (b := 4) (by norm_num) (by omega) (by omega)
    have hrb := logRat_spec (a := j + 1) (b := 4) (by norm_num) (by omega) (by omega)
    have hli_lo_step : (((SCALE * SCALE) / (4 * (logRat (2 * j + 1) 8).2) : ℕ) : ℝ) / SCALE ≤
        IEANTN.li (((j + 1 : ℕ) : ℝ) / 4) - IEANTN.li ((j : ℝ) / 4) := by
      rw [hli_diff]
      have hmid := midpoint_le_integral (a := (j : ℝ) / 4) (b := ((j + 1 : ℕ) : ℝ) / 4)
        (c := ((logRat (2 * j + 1) 8).2 : ℝ) / SCALE) (by linarith) hj_le (hmid_eq ▸ hrm.2)
      rw [hlen] at hmid
      have hd := floorDiv_le_real (SCALE * SCALE) (4 * (logRat (2 * j + 1) 8).2) (by omega)
      push_cast at hd
      have hmhi_r : (0 : ℝ) < (logRat (2 * j + 1) 8).2 := by exact_mod_cast hmhi_pos
      calc (((SCALE * SCALE) / (4 * (logRat (2 * j + 1) 8).2) : ℕ) : ℝ) / SCALE
          ≤ ((SCALE : ℝ) * SCALE / (4 * ((logRat (2 * j + 1) 8).2 : ℝ))) / SCALE := by gcongr
        _ = (1 / 4 : ℝ) / (((logRat (2 * j + 1) 8).2 : ℝ) / SCALE) := by
            field_simp [hS.ne', hmhi_r.ne']
        _ ≤ ∫ t in (j : ℝ) / 4..((j + 1 : ℕ) : ℝ) / 4, 1 / log t := hmid
    have hli_hi_step : IEANTN.li (((j + 1 : ℕ) : ℝ) / 4) - IEANTN.li ((j : ℝ) / 4) ≤
        ((ceilDiv (SCALE * SCALE) (8 * (logRat j 4).1) : ℕ) : ℝ) / SCALE +
        ((ceilDiv (SCALE * SCALE) (8 * (logRat (j + 1) 4).1) : ℕ) : ℝ) / SCALE := by
      rw [hli_diff]
      have halo_r : (0 : ℝ) < (logRat j 4).1 := by exact_mod_cast halo_pos
      have hblo_r : (0 : ℝ) < (logRat (j + 1) 4).1 := by exact_mod_cast hblo_pos
      have htrap := integral_le_trapezoid (a := (j : ℝ) / 4) (b := ((j + 1 : ℕ) : ℝ) / 4)
        (ca := ((logRat j 4).1 : ℝ) / SCALE) (cb := ((logRat (j + 1) 4).1 : ℝ) / SCALE)
        (by linarith) hj_le (by positivity) hra.1 (by positivity) hrb.1
      rw [hlen] at htrap
      have hca := real_le_ceilDiv (SCALE * SCALE) (8 * (logRat j 4).1) (by omega)
      have hcb := real_le_ceilDiv (SCALE * SCALE) (8 * (logRat (j + 1) 4).1) (by omega)
      push_cast at hca hcb
      calc ∫ t in (j : ℝ) / 4..((j + 1 : ℕ) : ℝ) / 4, 1 / log t
          ≤ (1 / 4 : ℝ) / 2 * (1 / (((logRat j 4).1 : ℝ) / SCALE) +
              1 / (((logRat (j + 1) 4).1 : ℝ) / SCALE)) := htrap
        _ = ((SCALE : ℝ) * SCALE / (8 * ((logRat j 4).1 : ℝ))) / SCALE +
            ((SCALE : ℝ) * SCALE / (8 * ((logRat (j + 1) 4).1 : ℝ))) / SCALE := by
            field_simp [hS.ne', halo_r.ne', hblo_r.ne']; ring
        _ ≤ ((ceilDiv (SCALE * SCALE) (8 * (logRat j 4).1) : ℕ) : ℝ) / SCALE +
            ((ceilDiv (SCALE * SCALE) (8 * (logRat (j + 1) 4).1) : ℕ) : ℝ) / SCALE := by
            gcongr
    have h8m1 : (8 + (m + 1) : ℕ) = j + 1 := by omega
    rw [h8m1]
    have hqLo' : ((qStep j st).qLo : ℝ) / SCALE ≤ IEANTN.li (((j + 1 : ℕ) : ℝ) / 4) := by
      simp only [qStep, forceNat_eq]
      conv_lhs => rw [Nat.cast_add, add_div]
      linarith
    have hqHi' : IEANTN.li (((j + 1 : ℕ) : ℝ) / 4) ≤ ((qStep j st).qHi : ℝ) / SCALE := by
      simp only [qStep, forceNat_eq]
      conv_rhs => rw [Nat.cast_add, Nat.cast_add, add_div, add_div]
      linarith
    have hpistar' : (qStep j st).pistarL = pistarScaled ((j + 1) / 4) := by
      by_cases hmod : (j + 1) % 4 = 0
      · simp only [qStep, forceNat_eq, hmod, ↓reduceIte]
        have hdiv : (j + 1) / 4 = j / 4 + 1 := by omega
        rw [hdiv, pistarScaled_succ, hpistar]
      · simp only [qStep, forceNat_eq, hmod, ↓reduceIte]
        have hdiv : (j + 1) / 4 = j / 4 := by omega
        rw [hdiv, hpistar]
    have hrun_eq : runQuarter (m + 1) = qStep j st := by
      simp only [runQuarter, forceQState_eq, j, st]
    rw [hrun_eq]
    refine ⟨hqLo', hqHi', hpistar', ?_⟩
    intro x hx2 hxlt
    rcases lt_or_ge x ((j : ℝ) / 4) with hlt_j | hge_j
    · exact hprev x hx2 hlt_j
    · have hfloor_lo : ((j / 4 : ℕ) : ℝ) ≤ x := by
        have h1 : (j / 4 : ℕ) * 4 ≤ j := Nat.div_mul_le_self j 4
        have h2 : ((j / 4 : ℕ) : ℝ) * 4 ≤ j := by exact_mod_cast h1
        linarith
      have hfloor_hi : x < ((j / 4 + 1 : ℕ) : ℝ) := by
        have h1 : j + 1 ≤ (j / 4 + 1) * 4 := by omega
        have h2 : ((j + 1 : ℕ) : ℝ) ≤ ((j / 4 + 1 : ℕ) : ℝ) * 4 := by exact_mod_cast h1
        linarith
      have hpi_x : IEANTN.riemannPrimeCounting x = (st.pistarL : ℝ) / LCM11 := by
        rw [riemannPrimeCounting_eq_of_floor hfloor_lo hfloor_hi,
            pistarScaled_spec (by omega : j / 4 ≤ 3000), hpistar]
      have hli_lo_x : (st.qLo : ℝ) / SCALE ≤ IEANTN.li x := hqLo.trans (li_mono hj_ge2 hge_j)
      have hli_hi_x : IEANTN.li x ≤ ((qStep j st).qHi : ℝ) / SCALE :=
        (li_mono (by linarith) hxlt.le).trans hqHi'
      have hbnd_le : (bndLo : ℝ) / SCALE ≤ √x / log x := by
        dsimp [bndLo]
        split_ifs with h29 h29eq
        · have hx_le_e2 : x ≤ exp 2 := by
            have h1 : ((j + 1 : ℕ) : ℝ) / 4 ≤ 7.25 := by
              have : ((j + 1 : ℕ) : ℝ) ≤ 29 := by exact_mod_cast h29
              linarith
            linarith [exp_two_bounds.1]
          have hanti := sqrt_div_log_antitone ⟨by linarith, hx_le_e2⟩
            ⟨by linarith [hj_ge2, hj_le], by
              have : ((j + 1 : ℕ) : ℝ) ≤ 29 := by exact_mod_cast h29
              linarith [exp_two_bounds.1]⟩ hxlt.le
          have hlhi_p : 0 < (logRat (j + 1) 4).2 := by simp [h29] at hlhi_pos; exact hlhi_pos
          have hd := floorDiv_le_real (sqNext * (SCALE / 1000) * SCALE) (logRat (j + 1) 4).2 hlhi_p
          push_cast at hd
          have hsq := sq_quarter_le_sqrt hsq_next
          have hlog_pos : 0 < log (((j + 1 : ℕ) : ℝ) / 4) := log_pos (by linarith)
          have hlhi_r : (0 : ℝ) < (logRat (j + 1) 4).2 := by exact_mod_cast hlhi_p
          have hS1000 : ((SCALE / 1000 : ℕ) : ℝ) = (SCALE : ℝ) / 1000 := by norm_num [SCALE]
          calc (((sqNext * (SCALE / 1000) * SCALE) / (logRat (j + 1) 4).2 : ℕ) : ℝ) / SCALE
              ≤ ((sqNext : ℝ) * ((SCALE / 1000 : ℕ) : ℝ) * SCALE /
                  ((logRat (j + 1) 4).2 : ℝ)) / SCALE := by gcongr
            _ = ((sqNext : ℝ) / 1000) / (((logRat (j + 1) 4).2 : ℝ) / SCALE) := by
                rw [hS1000]; field_simp [hS.ne', hlhi_r.ne']
            _ ≤ √(((j + 1 : ℕ) : ℝ) / 4) / log (((j + 1 : ℕ) : ℝ) / 4) :=
                div_le_div₀ (Real.sqrt_nonneg _) hsq hlog_pos hrb.2
            _ ≤ √x / log x := hanti
        · exact sqrt_div_log_min_all (by linarith)
        · have hj30 : 30 ≤ j := by omega
          have he2_le : exp 2 ≤ (j : ℝ) / 4 := by
            have : (30 : ℝ) ≤ j := by exact_mod_cast hj30
            linarith [exp_two_bounds.2]
          have hmono := sqrt_div_log_monotone he2_le (he2_le.trans hge_j) hge_j
          have hlhi_p : 0 < (logRat j 4).2 := by simp [h29, h29eq] at hlhi_pos; exact hlhi_pos
          have hd := floorDiv_le_real (st.sqLo * (SCALE / 1000) * SCALE) (logRat j 4).2 hlhi_p
          push_cast at hd
          have hsq := sq_quarter_le_sqrt hsq_cur
          have hlog_pos : 0 < log ((j : ℝ) / 4) := log_pos (by linarith)
          have hlhi_r : (0 : ℝ) < (logRat j 4).2 := by exact_mod_cast hlhi_p
          have hS1000 : ((SCALE / 1000 : ℕ) : ℝ) = (SCALE : ℝ) / 1000 := by norm_num [SCALE]
          calc (((st.sqLo * (SCALE / 1000) * SCALE) / (logRat j 4).2 : ℕ) : ℝ) / SCALE
              ≤ ((st.sqLo : ℝ) * ((SCALE / 1000 : ℕ) : ℝ) * SCALE /
                  ((logRat j 4).2 : ℝ)) / SCALE := by gcongr
            _ = ((st.sqLo : ℝ) / 1000) / (((logRat j 4).2 : ℝ) / SCALE) := by
                rw [hS1000]; field_simp [hS.ne', hlhi_r.ne']
            _ ≤ √((j : ℝ) / 4) / log ((j : ℝ) / 4) :=
                div_le_div₀ (Real.sqrt_nonneg _) hsq hlog_pos hra.2
            _ ≤ √x / log x := hmono
      have hlt_lo_r : (st.pistarL : ℝ) / LCM11 - (st.qLo : ℝ) / SCALE < (bndLo : ℝ) / SCALE := by
        have h1 : (st.pistarL : ℝ) * SCALE < ((st.qLo : ℝ) + bndLo) * LCM11 := by exact_mod_cast hlt_lo
        rw [sub_lt_iff_lt_add, ← add_div, div_lt_div_iff₀ hL hS]
        linarith
      have hlt_hi_r : ((qStep j st).qHi : ℝ) / SCALE - (st.pistarL : ℝ) / LCM11 < (bndLo : ℝ) / SCALE := by
        have h1 : ((qStep j st).qHi : ℝ) * LCM11 < (st.pistarL : ℝ) * SCALE + (bndLo : ℝ) * LCM11 := by
          simp only [qStep, forceNat_eq]; exact_mod_cast hlt_hi
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hS]
        have h2 : ((bndLo : ℝ) / SCALE + (st.pistarL : ℝ) / LCM11) * SCALE =
            ((st.pistarL : ℝ) * SCALE + (bndLo : ℝ) * LCM11) / LCM11 := by
          field_simp [hL.ne', hS.ne']; ring
        rw [h2, lt_div_iff₀ hL]
        linarith
      rw [hpi_x, abs_lt]
      exact ⟨by linarith, by linarith⟩

/-! ### Part 2: Integer-step verification on `[10, 3000]` and certified `C_3000` -/

structure IState where
  logLo : ℕ
  logHi : ℕ
  liLo : ℕ
  liHi : ℕ
  psiLo : ℕ
  psiHi : ℕ
  sqLo : ℕ
  pistarL : ℕ
  ok : Bool
deriving DecidableEq

/-- Single integer step `[n, n+1)` with zero `Nat.sqrt`, zero `Nat.minFac`, zero `logRat`,
and strict CBV evaluation via `forceNat`. -/
def iStep (n : ℕ) (st : IState) : IState :=
  forceNat (st.logLo + logStepLo n) fun logLo' ↦
  forceNat (st.logHi + logStepHi n) fun logHi' ↦
  forceNat (st.logHi + logHalfStepHi n) fun lmidHi ↦
  forceNat (st.liLo + (SCALE * SCALE) / lmidHi) fun liLo' ↦
  forceNat (st.liHi + ceilDiv (SCALE * SCALE) (2 * st.logLo) +
    ceilDiv (SCALE * SCALE) (2 * logLo')) fun liHi' ↦
  forceNat ((st.sqLo * (SCALE / 1000) * SCALE) / st.logHi) fun bndLo ↦
  let stepOk :=
    0 < st.logLo && 0 < logLo' && 0 < st.logHi && 0 < lmidHi &&
    (st.sqLo * st.sqLo ≤ n * 1000000) &&
    (st.pistarL * SCALE < (st.liLo + bndLo) * LCM11) &&
    (liHi' * LCM11 < st.pistarL * SCALE + bndLo * LCM11)
  let info := primePowInfo (n + 1)
  forceNat (st.pistarL + (if info.2 = 0 then 0 else LCM11 / info.2)) fun pistarL' ↦
  forceNat (st.psiLo + (if info.2 = 0 then 0 else logLo' / info.2)) fun psiLo' ↦
  forceNat (st.psiHi + (if info.2 = 0 then 0 else ceilDiv logHi' info.2)) fun psiHi' ↦
  forceNat (nextSq ((n + 1) * 1000000) st.sqLo) fun sqNext ↦
  ⟨logLo', logHi', liLo', liHi', psiLo', psiHi', sqNext, pistarL',
    if st.ok then stepOk else false⟩

/-- Initial certified `psi(10)` bounds (`psi(10) = log 2 + log 3 + log 2 + log 5 + log 7 + log 2 + log 3`). -/
def initPsi10Lo : ℕ :=
  (Finset.Ioc 0 10).sum fun m ↦
    let info := primePowInfo m
    if info.2 = 0 then 0 else (logRat info.1 1).1

def initPsi10Hi : ℕ :=
  (Finset.Ioc 0 10).sum fun m ↦
    let info := primePowInfo m
    if info.2 = 0 then 0 else (logRat info.1 1).2

def initIState10 : IState :=
  let q32 := runQuarter 32
  let l10 := logRat 10 1
  ⟨l10.1, l10.2, q32.qLo, q32.qHi, initPsi10Lo, initPsi10Hi, 3162, q32.pistarL, q32.ok⟩

def forceIState {α : Type _} (st : IState) (f : IState → α) : α :=
  match st with
  | ⟨a, b, c, d, e, g, h, i, ok⟩ =>
    forceNat a fun a' ↦ forceNat b fun b' ↦ forceNat c fun c' ↦ forceNat d fun d' ↦
    forceNat e fun e' ↦ forceNat g fun g' ↦ forceNat h fun h' ↦ forceNat i fun i' ↦
    match ok with
    | false => f ⟨a', b', c', d', e', g', h', i', false⟩
    | true => f ⟨a', b', c', d', e', g', h', i', true⟩

@[simp]
theorem forceIState_eq {α : Type _} (st : IState) (f : IState → α) : forceIState st f = f st := by
  rcases st with ⟨a, b, c, d, e, g, h, i, ok⟩
  cases ok <;> simp [forceIState]

/-- Strict CBV tail-recursive integer-step runner (`runIntLoop start steps st`). -/
def runIntLoop (start : ℕ) : ℕ → IState → IState
  | 0, st => st
  | k + 1, st =>
    forceIState (iStep start st) fun st' ↦
    if st'.ok then
      forceNat (start + 1) fun start' ↦ runIntLoop start' k st'
    else st'

/-- Two-level chunked runner (`50` steps per chunk) to keep kernel reduction stack shallow. -/
def runIntChunks (start : ℕ) : ℕ → IState → IState
  | 0, st => st
  | c + 1, st =>
    forceIState (runIntLoop start 50 st) fun st' ↦
    if st'.ok then
      forceNat (start + 50) fun start' ↦ runIntChunks start' c st'
    else st'

/-- Concrete 250-step `IState` checkpoints from `n = 10` to `n = 3000`. -/
def st10 : IState := ⟨2302585030, 2302585097, 6159801306, 6176829340, 7831543324, 7832026589, 3162, 147840, true⟩
def st260 : IState := ⟨5560681022, 5560682133, 61226819803, 61246199401, 257041649489, 257042170720, 16124, 1672473, true⟩
def st510 : IState := ⟨6234409861, 6234411721, 103393825311, 103413224988, 514104626520, 514105212010, 22583, 2873673, true⟩
def st760 : IState := ⟨6633317362, 6633319972, 142183311290, 142202727309, 759449372963, 759450043732, 27568, 3927803, true⟩
def st1010 : IState := ⟨6917704392, 6917707752, 179049651480, 179069085232, 1003597020460, 1003597798648, 31780, 4925723, true⟩
def st1260 : IState := ⟨7138865642, 7138869752, 214602512520, 214621966160, 1257268639275, 1257269551653, 35496, 5926415, true⟩
def st1510 : IState := ⟨7319863444, 7319868304, 249172432372, 249191908195, 1509278556462, 1509279625465, 38858, 6891995, true⟩
def st1760 : IState := ⟨7473067478, 7473073087, 282964610402, 282984110775, 1771940186219, 1771941441123, 41952, 7876055, true⟩
def st2010 : IState := ⟨7605888261, 7605894620, 316117772881, 316137300129, 2002053172291, 2002054610349, 44833, 8721515, true⟩
def st2260 : IState := ⟨7723118230, 7723125339, 348731407348, 348750963761, 2247789059018, 2247790712514, 47539, 9610415, true⟩
def st2510 : IState := ⟨7828036049, 7828043908, 380880025965, 380899613779, 2506192214045, 2506194115191, 50099, 10532105, true⟩
def st2760 : IState := ⟨7922983845, 7922992454, 412621325676, 412640947141, 2774145743683, 2774147926051, 52535, 11474585, true⟩
def st3000 : IState := ⟨8006365332, 8006374661, 442752432977, 442772088804, 3001093587796, 3001096025242, 54772, 12264605, true⟩

/-- Pure check on a final `IState` at `n = 3000`. -/
def checkFinal3000 (st : IState) : Bool :=
  let bnd3000 := (st.sqLo * (SCALE / 1000) * SCALE) / st.logHi
  let at3000Ok :=
    0 < st.logLo && 0 < st.logHi &&
    (st.sqLo * st.sqLo ≤ 3000 * 1000000) &&
    (st.pistarL * SCALE < (st.liLo + bnd3000) * LCM11) &&
    (st.liHi * LCM11 < st.pistarL * SCALE + bnd3000 * LCM11)
  let psiGe := 3000 * SCALE ≤ st.psiLo
  let dPsiLo := st.psiLo - 3000 * SCALE
  let dPsiHi := st.psiHi - 3000 * SCALE
  let cLoOk := st.pistarL * SCALE ≤ (st.liLo + (dPsiLo * SCALE) / st.logHi) * LCM11
  let cHiOk := (st.liHi + ceilDiv (dPsiHi * SCALE) st.logLo) * LCM11 ≤
    st.pistarL * SCALE + 480000000 * LCM11
  st.ok && at3000Ok && psiGe && cLoOk && cHiOk

theorem chk_st10 : initIState10 = st10 := by decide +kernel
theorem chk_st260 : runIntChunks 10 5 st10 = st260 := by decide +kernel
theorem chk_st510 : runIntChunks 260 5 st260 = st510 := by decide +kernel
theorem chk_st760 : runIntChunks 510 5 st510 = st760 := by decide +kernel
theorem chk_st1010 : runIntChunks 760 5 st760 = st1010 := by decide +kernel
theorem chk_st1260 : runIntChunks 1010 5 st1010 = st1260 := by decide +kernel
theorem chk_st1510 : runIntChunks 1260 5 st1260 = st1510 := by decide +kernel
theorem chk_st1760 : runIntChunks 1510 5 st1510 = st1760 := by decide +kernel
theorem chk_st2010 : runIntChunks 1760 5 st1760 = st2010 := by decide +kernel
theorem chk_st2260 : runIntChunks 2010 5 st2010 = st2260 := by decide +kernel
theorem chk_st2510 : runIntChunks 2260 5 st2260 = st2510 := by decide +kernel
theorem chk_st2760 : runIntChunks 2510 5 st2510 = st2760 := by decide +kernel
theorem chk_st3000 : runIntLoop 2760 240 st2760 = st3000 := by decide +kernel
theorem checkInt3000_eq_true : checkFinal3000 st3000 = true := by decide +kernel

theorem initPsi10_spec :
    (initPsi10Lo : ℝ) / SCALE ≤ Chebyshev.psi 10 ∧
    Chebyshev.psi 10 ≤ (initPsi10Hi : ℝ) / SCALE := by
  have h10 : Chebyshev.psi (10 : ℝ) = ∑ m ∈ Finset.Ioc 0 10, Λ m := by
    unfold Chebyshev.psi; rw [show ⌊(10 : ℝ)⌋₊ = 10 by norm_num]
  rw [h10]
  simp only [initPsi10Lo, initPsi10Hi, Nat.cast_sum, Finset.sum_div]
  constructor
  · refine Finset.sum_le_sum fun m hm ↦ ?_
    have hm10 : m ≤ 10 := (Finset.mem_Ioc.mp hm).2
    rcases primePowInfo_spec (hm10.trans (by norm_num)) with ⟨hk0, hlam0, _⟩ | ⟨hp, hk1, _, _, hpow, hlam, _⟩
    · simp [hk0, hlam0]
    · have hne : (primePowInfo m).2 ≠ 0 := by omega
      have hple : (primePowInfo m).1 ≤ m := by
        have h1 : (primePowInfo m).1 ^ 1 ≤ (primePowInfo m).1 ^ (primePowInfo m).2 :=
          Nat.pow_le_pow_right hp.pos hk1
        simpa [hpow] using h1
      simp only [hne, ↓reduceIte, hlam]
      have hlr := (logRat_spec (a := (primePowInfo m).1) (b := 1) (by norm_num) hp.one_le (by omega)).1
      simpa using hlr
  · refine Finset.sum_le_sum fun m hm ↦ ?_
    have hm10 : m ≤ 10 := (Finset.mem_Ioc.mp hm).2
    rcases primePowInfo_spec (hm10.trans (by norm_num)) with ⟨hk0, hlam0, _⟩ | ⟨hp, hk1, _, _, hpow, hlam, _⟩
    · simp [hk0, hlam0]
    · have hne : (primePowInfo m).2 ≠ 0 := by omega
      have hple : (primePowInfo m).1 ≤ m := by
        have h1 : (primePowInfo m).1 ^ 1 ≤ (primePowInfo m).1 ^ (primePowInfo m).2 :=
          Nat.pow_le_pow_right hp.pos hk1
        simpa [hpow] using h1
      simp only [hne, ↓reduceIte, hlam]
      have hlr := (logRat_spec (a := (primePowInfo m).1) (b := 1) (by norm_num) hp.one_le (by omega)).2
      simpa using hlr

theorem psi_nat_succ (n : ℕ) :
    Chebyshev.psi ((n + 1 : ℕ) : ℝ) = Chebyshev.psi (n : ℝ) + Λ (n + 1) := by
  unfold Chebyshev.psi
  rw [Nat.floor_natCast, Nat.floor_natCast]
  have hIoc : Finset.Ioc 0 (n + 1) = insert (n + 1) (Finset.Ioc 0 n) := by
    ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [hIoc, Finset.sum_insert (by simp), add_comm]

/-- Soundness invariant for an `IState` at integer `n`. -/
def IStateValid (n : ℕ) (st : IState) : Prop :=
  st.ok = true →
  (st.logLo : ℝ) / SCALE ≤ log (n : ℝ) ∧
  log (n : ℝ) ≤ (st.logHi : ℝ) / SCALE ∧
  (st.liLo : ℝ) / SCALE ≤ IEANTN.li (n : ℝ) ∧
  IEANTN.li (n : ℝ) ≤ (st.liHi : ℝ) / SCALE ∧
  (st.psiLo : ℝ) / SCALE ≤ Chebyshev.psi (n : ℝ) ∧
  Chebyshev.psi (n : ℝ) ≤ (st.psiHi : ℝ) / SCALE ∧
  st.pistarL = pistarScaled n ∧
  ∀ x : ℝ, 2 ≤ x → x < (n : ℝ) →
    |IEANTN.li x - IEANTN.riemannPrimeCounting x| < √x / log x

theorem iStep_preserves {n : ℕ} (hn10 : 10 ≤ n) (hn3000 : n < 3000) {st : IState}
    (hvalid : IStateValid n st) : IStateValid (n + 1) (iStep n st) := by
  intro hok
  set bndLo := (st.sqLo * (SCALE / 1000) * SCALE) / st.logHi
  have hok_split : st.ok = true ∧
      0 < st.logLo ∧ 0 < st.logLo + logStepLo n ∧ 0 < st.logHi ∧ 0 < st.logHi + logHalfStepHi n ∧
      st.sqLo * st.sqLo ≤ n * 1000000 ∧
      st.pistarL * SCALE < (st.liLo + bndLo) * LCM11 ∧
      (st.liHi + ceilDiv (SCALE * SCALE) (2 * st.logLo) +
          ceilDiv (SCALE * SCALE) (2 * (st.logLo + logStepLo n))) * LCM11 <
        st.pistarL * SCALE + bndLo * LCM11 := by
    simp only [iStep, forceNat_eq] at hok
    have hst_ok : st.ok = true := by
      cases h : st.ok
      · rw [h] at hok; simp at hok
      · rfl
    simp only [hst_ok, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact ⟨hst_ok, hok.1.1.1.1.1.1, hok.1.1.1.1.1.2, hok.1.1.1.1.2, hok.1.1.1.2,
      hok.1.1.2, hok.1.2, hok.2⟩
  obtain ⟨hst_ok, hlogLo_p, hlogLo'_p, hlogHi_p, hlmid_p, hsq_ok, hlt_lo, hlt_hi⟩ := hok_split
  obtain ⟨hlogLo, hlogHi, hliLo, hliHi, hpsiLo, hpsiHi, hpistar, hprev⟩ := hvalid hst_ok
  have hS := SCALE_pos
  have hL := LCM11_pos
  have hn1 : 1 ≤ n := by omega
  have hstep := logStep_spec hn1
  have hhalf := logHalfStepHi_spec hn1
  have hlogLo' : ((iStep n st).logLo : ℝ) / SCALE ≤ log ((n + 1 : ℕ) : ℝ) := by
    simp only [iStep, forceNat_eq]
    conv_lhs => rw [Nat.cast_add, add_div]
    linarith
  have hlogHi' : log ((n + 1 : ℕ) : ℝ) ≤ ((iStep n st).logHi : ℝ) / SCALE := by
    simp only [iStep, forceNat_eq]
    conv_rhs => rw [Nat.cast_add, add_div]
    linarith
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hli_diff := li_sub_li hn_ge2 hn_le
  have hmid_eq : ((n : ℝ) + ((n + 1 : ℕ) : ℝ)) / 2 = (n : ℝ) + 1 / 2 := by push_cast; ring
  have hlen : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
  have hliLo' : ((iStep n st).liLo : ℝ) / SCALE ≤ IEANTN.li ((n + 1 : ℕ) : ℝ) := by
    have hmid_le : log (((n : ℝ) + ((n + 1 : ℕ) : ℝ)) / 2) ≤
        ((st.logHi + logHalfStepHi n : ℕ) : ℝ) / SCALE := by
      rw [hmid_eq, Nat.cast_add, add_div]
      linarith
    have hmid := midpoint_le_integral (a := (n : ℝ)) (b := ((n + 1 : ℕ) : ℝ))
      (c := ((st.logHi + logHalfStepHi n : ℕ) : ℝ) / SCALE) (by linarith) hn_le hmid_le
    rw [hlen] at hmid
    have hd := floorDiv_le_real (SCALE * SCALE) (st.logHi + logHalfStepHi n) hlmid_p
    push_cast at hd
    have hlmid_r : (0 : ℝ) < (st.logHi : ℝ) + (logHalfStepHi n : ℝ) := by exact_mod_cast hlmid_p
    have hinc : (((SCALE * SCALE) / (st.logHi + logHalfStepHi n) : ℕ) : ℝ) / SCALE ≤
        IEANTN.li ((n + 1 : ℕ) : ℝ) - IEANTN.li (n : ℝ) := by
      rw [hli_diff]
      calc (((SCALE * SCALE) / (st.logHi + logHalfStepHi n) : ℕ) : ℝ) / SCALE
          ≤ ((SCALE : ℝ) * SCALE / ((st.logHi : ℝ) + (logHalfStepHi n : ℝ))) / SCALE := by gcongr
        _ = 1 / (((st.logHi + logHalfStepHi n : ℕ) : ℝ) / SCALE) := by
            push_cast; field_simp [hS.ne', hlmid_r.ne']
        _ ≤ ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), 1 / log t := hmid
    simp only [iStep, forceNat_eq]
    conv_lhs => rw [Nat.cast_add, add_div]
    linarith
  have hliHi' : IEANTN.li ((n + 1 : ℕ) : ℝ) ≤ ((iStep n st).liHi : ℝ) / SCALE := by
    have hlogLo_r : (0 : ℝ) < st.logLo := by exact_mod_cast hlogLo_p
    have hlogLo'_r : (0 : ℝ) < (st.logLo + logStepLo n : ℕ) := by exact_mod_cast hlogLo'_p
    have htrap := integral_le_trapezoid (a := (n : ℝ)) (b := ((n + 1 : ℕ) : ℝ))
      (ca := (st.logLo : ℝ) / SCALE) (cb := ((st.logLo + logStepLo n : ℕ) : ℝ) / SCALE)
      (by linarith) hn_le (by positivity) hlogLo (by positivity) (by simpa [iStep, forceNat_eq] using hlogLo')
    rw [hlen] at htrap
    have hca := real_le_ceilDiv (SCALE * SCALE) (2 * st.logLo) (by omega)
    have hcb := real_le_ceilDiv (SCALE * SCALE) (2 * (st.logLo + logStepLo n)) (by omega)
    push_cast at hca hcb
    have hinc : IEANTN.li ((n + 1 : ℕ) : ℝ) - IEANTN.li (n : ℝ) ≤
        ((ceilDiv (SCALE * SCALE) (2 * st.logLo) : ℕ) : ℝ) / SCALE +
        ((ceilDiv (SCALE * SCALE) (2 * (st.logLo + logStepLo n)) : ℕ) : ℝ) / SCALE := by
      rw [hli_diff]
      calc ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), 1 / log t
          ≤ (1 : ℝ) / 2 * (1 / ((st.logLo : ℝ) / SCALE) +
              1 / (((st.logLo + logStepLo n : ℕ) : ℝ) / SCALE)) := htrap
        _ = ((SCALE : ℝ) * SCALE / (2 * (st.logLo : ℝ))) / SCALE +
            ((SCALE : ℝ) * SCALE / (2 * ((st.logLo : ℝ) + (logStepLo n : ℝ)))) / SCALE := by
            push_cast at hlogLo'_r ⊢; field_simp [hS.ne', hlogLo_r.ne', hlogLo'_r.ne']
        _ ≤ ((ceilDiv (SCALE * SCALE) (2 * st.logLo) : ℕ) : ℝ) / SCALE +
            ((ceilDiv (SCALE * SCALE) (2 * (st.logLo + logStepLo n)) : ℕ) : ℝ) / SCALE := by
            gcongr
    simp only [iStep, forceNat_eq]
    conv_rhs => rw [Nat.cast_add, Nat.cast_add, add_div, add_div]
    linarith
  have hpsi_step : ((iStep n st).psiLo : ℝ) / SCALE ≤ Chebyshev.psi ((n + 1 : ℕ) : ℝ) ∧
      Chebyshev.psi ((n + 1 : ℕ) : ℝ) ≤ ((iStep n st).psiHi : ℝ) / SCALE := by
    rw [psi_nat_succ]
    simp only [iStep, forceNat_eq]
    rcases primePowInfo_spec (by omega : n + 1 ≤ 3000) with ⟨hk0, hlam0, _⟩ | ⟨hp, hk1, _, _, hpow, hlam, _⟩
    · simp [hk0, hlam0, hpsiLo, hpsiHi]
    · set p := (primePowInfo (n + 1)).1
      set k := (primePowInfo (n + 1)).2
      have hne : k ≠ 0 := by omega
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hlog_eq : log (p : ℝ) = log ((n + 1 : ℕ) : ℝ) / (k : ℝ) := by
        have hcast : ((n + 1 : ℕ) : ℝ) = (p : ℝ) ^ k := by exact_mod_cast hpow.symm
        rw [hcast, Real.log_pow]
        field_simp [hk_pos.ne']
      simp only [hne, ↓reduceIte, hlam, hlog_eq]
      have hlo_p : (((st.logLo + logStepLo n) / k : ℕ) : ℝ) / SCALE ≤
          log ((n + 1 : ℕ) : ℝ) / (k : ℝ) := by
        have hd := floorDiv_le_real (st.logLo + logStepLo n) k (by omega)
        calc (((st.logLo + logStepLo n) / k : ℕ) : ℝ) / SCALE
            ≤ (((st.logLo + logStepLo n : ℕ) : ℝ) / (k : ℝ)) / SCALE := by gcongr
          _ = (((st.logLo + logStepLo n : ℕ) : ℝ) / SCALE) / (k : ℝ) := by ring
          _ ≤ log ((n + 1 : ℕ) : ℝ) / (k : ℝ) := by
              gcongr; simpa [iStep, forceNat_eq] using hlogLo'
      have hhi_p : log ((n + 1 : ℕ) : ℝ) / (k : ℝ) ≤
          ((ceilDiv (st.logHi + logStepHi n) k : ℕ) : ℝ) / SCALE := by
        have hc := real_le_ceilDiv (st.logHi + logStepHi n) k (by omega)
        calc log ((n + 1 : ℕ) : ℝ) / (k : ℝ)
            ≤ (((st.logHi + logStepHi n : ℕ) : ℝ) / SCALE) / (k : ℝ) := by
              gcongr; simpa [iStep, forceNat_eq] using hlogHi'
          _ = (((st.logHi + logStepHi n : ℕ) : ℝ) / (k : ℝ)) / SCALE := by ring
          _ ≤ ((ceilDiv (st.logHi + logStepHi n) k : ℕ) : ℝ) / SCALE := by gcongr
      constructor
      · conv_lhs => rw [Nat.cast_add, add_div]
        linarith
      · conv_rhs => rw [Nat.cast_add, add_div]
        linarith
  have hpistar' : (iStep n st).pistarL = pistarScaled (n + 1) := by
    simp only [iStep, forceNat_eq, pistarScaled_succ, hpistar]
  refine ⟨hlogLo', hlogHi', hliLo', hliHi', hpsi_step.1, hpsi_step.2, hpistar', ?_⟩
  intro x hx2 hxlt
  rcases lt_or_ge x (n : ℝ) with hlt_n | hge_n
  · exact hprev x hx2 hlt_n
  · have hpi_x : IEANTN.riemannPrimeCounting x = (st.pistarL : ℝ) / LCM11 := by
      rw [riemannPrimeCounting_eq_of_floor hge_n hxlt,
          pistarScaled_spec (by omega : n ≤ 3000), hpistar]
    have hli_lo_x : (st.liLo : ℝ) / SCALE ≤ IEANTN.li x := hliLo.trans (li_mono hn_ge2 hge_n)
    have hli_hi_x : IEANTN.li x ≤ ((iStep n st).liHi : ℝ) / SCALE :=
      (li_mono (by linarith) hxlt.le).trans hliHi'
    have hbnd_le : (bndLo : ℝ) / SCALE ≤ √x / log x := by
      have he2_le : exp 2 ≤ (n : ℝ) := by
        have : (10 : ℝ) ≤ n := by exact_mod_cast hn10
        linarith [exp_two_bounds.2]
      have hmono := sqrt_div_log_monotone he2_le (he2_le.trans hge_n) hge_n
      have hd := floorDiv_le_real (st.sqLo * (SCALE / 1000) * SCALE) st.logHi hlogHi_p
      push_cast at hd
      have hsq := sq_scaled_le_sqrt hsq_ok
      have hlog_pos : 0 < log (n : ℝ) := log_pos (by linarith)
      have hlogHi_r : (0 : ℝ) < st.logHi := by exact_mod_cast hlogHi_p
      have hS1000 : ((SCALE / 1000 : ℕ) : ℝ) = (SCALE : ℝ) / 1000 := by norm_num [SCALE]
      calc (bndLo : ℝ) / SCALE
          ≤ ((st.sqLo : ℝ) * ((SCALE / 1000 : ℕ) : ℝ) * SCALE /
              (st.logHi : ℝ)) / SCALE := by gcongr
        _ = ((st.sqLo : ℝ) / 1000) / ((st.logHi : ℝ) / SCALE) := by
            rw [hS1000]; field_simp [hS.ne', hlogHi_r.ne']
        _ ≤ √(n : ℝ) / log (n : ℝ) := div_le_div₀ (Real.sqrt_nonneg _) hsq hlog_pos hlogHi
        _ ≤ √x / log x := hmono
    have hlt_lo_r : (st.pistarL : ℝ) / LCM11 - (st.liLo : ℝ) / SCALE < (bndLo : ℝ) / SCALE := by
      have h1 : (st.pistarL : ℝ) * SCALE < ((st.liLo : ℝ) + bndLo) * LCM11 := by exact_mod_cast hlt_lo
      rw [sub_lt_iff_lt_add, ← add_div, div_lt_div_iff₀ hL hS]
      linarith
    have hlt_hi_r : ((iStep n st).liHi : ℝ) / SCALE - (st.pistarL : ℝ) / LCM11 < (bndLo : ℝ) / SCALE := by
      have h1 : ((iStep n st).liHi : ℝ) * LCM11 < (st.pistarL : ℝ) * SCALE + (bndLo : ℝ) * LCM11 := by
        simp only [iStep, forceNat_eq]; exact_mod_cast hlt_hi
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hS]
      have h2 : ((bndLo : ℝ) / SCALE + (st.pistarL : ℝ) / LCM11) * SCALE =
          ((st.pistarL : ℝ) * SCALE + (bndLo : ℝ) * LCM11) / LCM11 := by
        field_simp [hL.ne', hS.ne']; ring
      rw [h2, lt_div_iff₀ hL]
      linarith
    rw [hpi_x, abs_lt]
    exact ⟨by linarith, by linarith⟩

theorem runIntLoop_preserves : ∀ k start : ℕ, ∀ st : IState,
    10 ≤ start → start + k ≤ 3000 →
    IStateValid start st →
    IStateValid (start + k) (runIntLoop start k st) := by
  intro k
  induction k with
  | zero =>
    intro start st _ _ h; simpa [runIntLoop] using h
  | succ k ih =>
    intro start st h10 hle h
    simp only [runIntLoop, forceIState_eq, forceNat_eq]
    by_cases hstep_ok : (iStep start st).ok = true
    · simp only [hstep_ok, ↓reduceIte]
      have hnext := ih (start + 1) (iStep start st) (by omega) (by omega)
        (iStep_preserves h10 (by omega) h)
      have heq : start + 1 + k = start + (k + 1) := by omega
      rwa [heq] at hnext
    · have hf : (iStep start st).ok = false := Bool.eq_false_iff.mpr hstep_ok
      simp only [hf]
      intro hbad
      exact absurd hbad hstep_ok

theorem runIntChunks_preserves : ∀ c start : ℕ, ∀ st : IState,
    10 ≤ start → start + 50 * c ≤ 3000 →
    IStateValid start st →
    IStateValid (start + 50 * c) (runIntChunks start c st) := by
  intro c
  induction c with
  | zero =>
    intro start st _ _ h; simpa [runIntChunks] using h
  | succ c ih =>
    intro start st h10 hle h
    simp only [runIntChunks, forceIState_eq, forceNat_eq]
    by_cases hok : (runIntLoop start 50 st).ok = true
    · simp only [hok, ↓reduceIte]
      have h1 := runIntLoop_preserves 50 start st h10 (by omega) h
      have h2 := ih (start + 50) (runIntLoop start 50 st) (by omega) (by omega) h1
      have heq : start + 50 + 50 * c = start + 50 * (c + 1) := by omega
      rwa [heq] at h2
    · have hf : (runIntLoop start 50 st).ok = false := Bool.eq_false_iff.mpr hok
      simp only [hf]
      intro hbad
      exact absurd hbad hok

theorem initIState10_valid : IStateValid 10 initIState10 := by
  intro _
  simp only [initIState10]
  have hq := runQuarter_spec 32 le_rfl runQuarter_ok
  have h40 : ((8 + 32 : ℕ) : ℝ) / 4 = (10 : ℝ) := by norm_num
  rw [h40] at hq
  have hl10 := logRat_spec (a := 10) (b := 1) (by norm_num) (by norm_num) (by norm_num)
  simp only [Nat.cast_one, div_one] at hl10
  have hpsi := initPsi10_spec
  exact ⟨hl10.1, hl10.2, hq.1, hq.2.1, by simpa using hpsi.1, by simpa using hpsi.2,
    by simpa using hq.2.2.1, hq.2.2.2⟩

theorem st3000_valid : IStateValid 3000 st3000 := by
  have h10 : IStateValid 10 st10 := chk_st10 ▸ initIState10_valid
  have h260 : IStateValid 260 st260 := chk_st260 ▸ runIntChunks_preserves 5 10 st10 le_rfl (by norm_num) h10
  have h510 : IStateValid 510 st510 := chk_st510 ▸ runIntChunks_preserves 5 260 st260 (by norm_num) (by norm_num) h260
  have h760 : IStateValid 760 st760 := chk_st760 ▸ runIntChunks_preserves 5 510 st510 (by norm_num) (by norm_num) h510
  have h1010 : IStateValid 1010 st1010 := chk_st1010 ▸ runIntChunks_preserves 5 760 st760 (by norm_num) (by norm_num) h760
  have h1260 : IStateValid 1260 st1260 := chk_st1260 ▸ runIntChunks_preserves 5 1010 st1010 (by norm_num) (by norm_num) h1010
  have h1510 : IStateValid 1510 st1510 := chk_st1510 ▸ runIntChunks_preserves 5 1260 st1260 (by norm_num) (by norm_num) h1260
  have h1760 : IStateValid 1760 st1760 := chk_st1760 ▸ runIntChunks_preserves 5 1510 st1510 (by norm_num) (by norm_num) h1510
  have h2010 : IStateValid 2010 st2010 := chk_st2010 ▸ runIntChunks_preserves 5 1760 st1760 (by norm_num) (by norm_num) h1760
  have h2260 : IStateValid 2260 st2260 := chk_st2260 ▸ runIntChunks_preserves 5 2010 st2010 (by norm_num) (by norm_num) h2010
  have h2510 : IStateValid 2510 st2510 := chk_st2510 ▸ runIntChunks_preserves 5 2260 st2260 (by norm_num) (by norm_num) h2260
  have h2760 : IStateValid 2760 st2760 := chk_st2760 ▸ runIntChunks_preserves 5 2510 st2510 (by norm_num) (by norm_num) h2510
  exact chk_st3000 ▸ runIntLoop_preserves 240 2760 st2760 (by norm_num) (by norm_num) h2760

/-- Helper extracting the `[2, 3000]` bound and `C_3000 ∈ [0, 0.48]` from any abstract final state
(no `runInt 2990` or `pistarScaled 3000` in the context). -/
theorem small_range_and_C3000_of_state (st : IState)
    (hchk : checkFinal3000 st = true)
    (hlogLo : (st.logLo : ℝ) / SCALE ≤ log (3000 : ℝ))
    (hlogHi : log (3000 : ℝ) ≤ (st.logHi : ℝ) / SCALE)
    (hliLo : (st.liLo : ℝ) / SCALE ≤ IEANTN.li (3000 : ℝ))
    (hliHi : IEANTN.li (3000 : ℝ) ≤ (st.liHi : ℝ) / SCALE)
    (hpsiLo : (st.psiLo : ℝ) / SCALE ≤ Chebyshev.psi (3000 : ℝ))
    (hpsiHi : Chebyshev.psi (3000 : ℝ) ≤ (st.psiHi : ℝ) / SCALE)
    (hpi3000 : IEANTN.riemannPrimeCounting 3000 = (st.pistarL : ℝ) / LCM11)
    (hlt3000 : ∀ x : ℝ, 2 ≤ x → x < (3000 : ℝ) →
      |IEANTN.li x - IEANTN.riemannPrimeCounting x| < √x / log x) :
    (∀ x : ℝ, 2 ≤ x → x ≤ 3000 →
      |IEANTN.li x - IEANTN.riemannPrimeCounting x| < √x / log x) ∧
    (0 ≤ IEANTN.li 3000 - IEANTN.riemannPrimeCounting 3000 -
        (3000 - Chebyshev.psi 3000) / log 3000 ∧
      IEANTN.li 3000 - IEANTN.riemannPrimeCounting 3000 -
        (3000 - Chebyshev.psi 3000) / log 3000 ≤ 0.48) := by
  simp only [checkFinal3000, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨_, ⟨⟨⟨⟨hlogLo_p, hlogHi_p⟩, hsq3000⟩, h3000_lo⟩, h3000_hi⟩⟩, hpsiGe⟩, hcLoOk⟩, hcHiOk⟩
  have hS := SCALE_pos
  have hL := LCM11_pos
  have hlogLo_r : (0 : ℝ) < st.logLo := by exact_mod_cast hlogLo_p
  have hlogHi_r : (0 : ℝ) < st.logHi := by exact_mod_cast hlogHi_p
  have hlog3000_pos : 0 < log 3000 := log_pos (by norm_num)
  constructor
  · intro x hx2 hx3000
    rcases lt_or_eq_of_le hx3000 with hlt | rfl
    · exact hlt3000 x hx2 hlt
    · set bnd3000 := (st.sqLo * (SCALE / 1000) * SCALE) / st.logHi
      have hbnd_le : (bnd3000 : ℝ) / SCALE ≤ √3000 / log 3000 := by
        have hd := floorDiv_le_real (st.sqLo * (SCALE / 1000) * SCALE) st.logHi hlogHi_p
        push_cast at hd
        have hsq := sq_scaled_le_sqrt hsq3000
        have hS1000 : ((SCALE / 1000 : ℕ) : ℝ) = (SCALE : ℝ) / 1000 := by norm_num [SCALE]
        calc (bnd3000 : ℝ) / SCALE
            ≤ ((st.sqLo : ℝ) * ((SCALE / 1000 : ℕ) : ℝ) * SCALE /
                (st.logHi : ℝ)) / SCALE := by gcongr
          _ = ((st.sqLo : ℝ) / 1000) / ((st.logHi : ℝ) / SCALE) := by
              rw [hS1000]; field_simp [hS.ne', hlogHi_r.ne']
          _ ≤ √(3000 : ℝ) / log (3000 : ℝ) := by
              simpa using div_le_div₀ (Real.sqrt_nonneg _) hsq hlog3000_pos hlogHi
      have hlt_lo_r : (st.pistarL : ℝ) / LCM11 - (st.liLo : ℝ) / SCALE < (bnd3000 : ℝ) / SCALE := by
        have h1 : (st.pistarL : ℝ) * SCALE < ((st.liLo : ℝ) + bnd3000) * LCM11 := by exact_mod_cast h3000_lo
        rw [sub_lt_iff_lt_add, ← add_div, div_lt_div_iff₀ hL hS]; linarith
      have hlt_hi_r : (st.liHi : ℝ) / SCALE - (st.pistarL : ℝ) / LCM11 < (bnd3000 : ℝ) / SCALE := by
        have h1 : (st.liHi : ℝ) * LCM11 < (st.pistarL : ℝ) * SCALE + (bnd3000 : ℝ) * LCM11 := by
          exact_mod_cast h3000_hi
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hS]
        have h2 : ((bnd3000 : ℝ) / SCALE + (st.pistarL : ℝ) / LCM11) * SCALE =
            ((st.pistarL : ℝ) * SCALE + (bnd3000 : ℝ) * LCM11) / LCM11 := by
          field_simp [hL.ne', hS.ne']; ring
        rw [h2, lt_div_iff₀ hL]; linarith
      rw [hpi3000, abs_lt]
      exact ⟨by linarith, by linarith⟩
  · have hpsi_ge3000 : (3000 : ℝ) ≤ Chebyshev.psi 3000 := by
      have h1 : (3000 : ℝ) * SCALE ≤ st.psiLo := by exact_mod_cast hpsiGe
      have h2 : (3000 : ℝ) ≤ (st.psiLo : ℝ) / SCALE := by rw [le_div_iff₀ hS]; linarith
      linarith
    have hpsiHi_ge : 3000 * SCALE ≤ st.psiHi := by
      have h1 : (st.psiLo : ℝ) ≤ st.psiHi := by
        have := hpsiLo.trans hpsiHi
        exact (div_le_div_iff_of_pos_right hS).mp this
      have h2 : (3000 * SCALE : ℝ) ≤ st.psiHi := by
        have : (3000 * SCALE : ℝ) ≤ st.psiLo := by exact_mod_cast hpsiGe
        linarith
      exact_mod_cast h2
    have hsub_eq : IEANTN.li 3000 - IEANTN.riemannPrimeCounting 3000 -
        (3000 - Chebyshev.psi 3000) / log 3000 =
        IEANTN.li 3000 - (st.pistarL : ℝ) / LCM11 +
        (Chebyshev.psi 3000 - 3000) / log 3000 := by
      rw [hpi3000]; ring
    rw [hsub_eq]
    constructor
    · set dPsiLo := st.psiLo - 3000 * SCALE
      have hdPsiLo : (dPsiLo : ℝ) / SCALE ≤ Chebyshev.psi 3000 - 3000 := by
        have hcast : (dPsiLo : ℝ) = (st.psiLo : ℝ) - 3000 * SCALE := by
          dsimp [dPsiLo]; rw [Nat.cast_sub hpsiGe]; push_cast; ring
        rw [hcast, sub_div, mul_div_cancel_right₀ _ hS.ne']; linarith
      have hd_term : (((dPsiLo * SCALE) / st.logHi : ℕ) : ℝ) / SCALE ≤
          (Chebyshev.psi 3000 - 3000) / log 3000 := by
        have hd := floorDiv_le_real (dPsiLo * SCALE) st.logHi hlogHi_p
        push_cast at hd
        calc (((dPsiLo * SCALE) / st.logHi : ℕ) : ℝ) / SCALE
            ≤ ((dPsiLo : ℝ) * SCALE / (st.logHi : ℝ)) / SCALE := by gcongr
          _ = ((dPsiLo : ℝ) / SCALE) / ((st.logHi : ℝ) / SCALE) := by
              field_simp [hS.ne', hlogHi_r.ne']
          _ ≤ (Chebyshev.psi 3000 - 3000) / log 3000 :=
              div_le_div₀ (by linarith) hdPsiLo hlog3000_pos hlogHi
      have hcLo_r : (st.pistarL : ℝ) / LCM11 ≤
          (st.liLo : ℝ) / SCALE + (((dPsiLo * SCALE) / st.logHi : ℕ) : ℝ) / SCALE := by
        have h1 : (st.pistarL : ℝ) * SCALE ≤
            ((st.liLo : ℝ) + (((dPsiLo * SCALE) / st.logHi : ℕ) : ℝ)) * LCM11 := by
          exact_mod_cast hcLoOk
        rw [← add_div, div_le_div_iff₀ hL hS]; linarith
      linarith
    · set dPsiHi := st.psiHi - 3000 * SCALE
      have hdPsiHi : Chebyshev.psi 3000 - 3000 ≤ (dPsiHi : ℝ) / SCALE := by
        have hcast : (dPsiHi : ℝ) = (st.psiHi : ℝ) - 3000 * SCALE := by
          dsimp [dPsiHi]; rw [Nat.cast_sub hpsiHi_ge]; push_cast; ring
        rw [hcast, sub_div, mul_div_cancel_right₀ _ hS.ne']; linarith
      have hd_term : (Chebyshev.psi 3000 - 3000) / log 3000 ≤
          ((ceilDiv (dPsiHi * SCALE) st.logLo : ℕ) : ℝ) / SCALE := by
        have hc := real_le_ceilDiv (dPsiHi * SCALE) st.logLo hlogLo_p
        push_cast at hc
        calc (Chebyshev.psi 3000 - 3000) / log 3000
            ≤ ((dPsiHi : ℝ) / SCALE) / ((st.logLo : ℝ) / SCALE) :=
              div_le_div₀ (div_nonneg (Nat.cast_nonneg _) hS.le) hdPsiHi (div_pos hlogLo_r hS) hlogLo
          _ = ((dPsiHi : ℝ) * SCALE / (st.logLo : ℝ)) / SCALE := by
              field_simp [hS.ne', hlogLo_r.ne']
          _ ≤ ((ceilDiv (dPsiHi * SCALE) st.logLo : ℕ) : ℝ) / SCALE := by gcongr
      have hcHi_r : (st.liHi : ℝ) / SCALE + ((ceilDiv (dPsiHi * SCALE) st.logLo : ℕ) : ℝ) / SCALE -
          (st.pistarL : ℝ) / LCM11 ≤ 0.48 := by
        have h1 : ((st.liHi : ℝ) + ((ceilDiv (dPsiHi * SCALE) st.logLo : ℕ) : ℝ)) * LCM11 ≤
            (st.pistarL : ℝ) * SCALE + 480000000 * LCM11 := by exact_mod_cast hcHiOk
        have h048 : (0.48 : ℝ) = 480000000 / SCALE := by norm_num [SCALE]
        rw [h048, sub_le_iff_le_add, ← add_div, div_le_iff₀ hS]
        have h2 : ((480000000 : ℝ) / SCALE + (st.pistarL : ℝ) / LCM11) * SCALE =
            ((st.pistarL : ℝ) * SCALE + 480000000 * LCM11) / LCM11 := by
          field_simp [hS.ne', hL.ne']; ring
        rw [h2, le_div_iff₀ hL]
        linarith
      linarith

/-- Main small-range theorem on `[2, 3000]` together with certified `0 ≤ C_3000 ≤ 0.48`. -/
theorem small_range_and_C3000 :
    (∀ x : ℝ, 2 ≤ x → x ≤ 3000 →
      |IEANTN.li x - IEANTN.riemannPrimeCounting x| < √x / log x) ∧
    (0 ≤ IEANTN.li 3000 - IEANTN.riemannPrimeCounting 3000 -
        (3000 - Chebyshev.psi 3000) / log 3000 ∧
      IEANTN.li 3000 - IEANTN.riemannPrimeCounting 3000 -
        (3000 - Chebyshev.psi 3000) / log 3000 ≤ 0.48) := by
  have hok : st3000.ok = true := rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, hpistar, h8⟩ := st3000_valid hok
  have h3000r : ((3000 : ℕ) : ℝ) = 3000 := by norm_num
  rw [h3000r] at h1 h2 h3 h4 h5 h6 h8
  have hpi : IEANTN.riemannPrimeCounting 3000 = (st3000.pistarL : ℝ) / LCM11 := by
    have hsp := pistarScaled_spec (n := 3000) le_rfl
    rw [h3000r, ← hpistar] at hsp
    exact hsp
  exact small_range_and_C3000_of_state st3000 checkInt3000_eq_true
    h1 h2 h3 h4 h5 h6 hpi h8

end ButheNumericsRiemannPi.v1.Dev
