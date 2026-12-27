/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Shultsev
-/
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import WheelSmallY
import WeightedLargeSieve
import CertTable

/-!
# Large-Range Brun–Titchmarsh Inequality (`y > 1500`) via Individual Farey Spacings

We combine the Montgomery–Vaughan weighted large sieve inequality (`c = 12 / 5`) at individual
Farey spacings `δ_{a / q} = 1 / (q Q)` with:
1. Exact evaluation of the primitive Ramanujan sum `∑_{(a, q) = 1} e(n a / q) = μ(q)` (`|μ(q)| = 1`
   for squarefree `q` and `(n, q) = 1`), yielding the sifted prime bound
   `π(x + y) - π(x) ≤ π(Q) + (∑_{q ≤ Q, Squarefree q} (φ(q) (N + (12 / 5) q Q))⁻¹)⁻¹`.
2. Certified finite windows covering `1500 < y ≤ 250000` (`CertTable.sieve_window_1500_to_250000`).
3. A universal lower bound `log(q + 1) + 1151 / 1000 ≤ ∑_{j ≤ q, Squarefree j} 1 / φ(j)` for all
   `q ≥ 10`, proved for `10 ≤ q ≤ 5400` in `CertTable.s_totient_ge_on_10_5400` and for `q ≥ 5400`
   by unique-factorization radical fiberwise summation modulo `30` (`2 · 3 · 5 = 30`) combined with
   `O(1 / n³)` midpoint harmonic telescoping.
4. Discrete Abel summation by parts and log-concavity telescoping of `(log(q + 1) - log q) / (N + c Q q)`,
   establishing `π(x + y) - π(x) < 2 y / log y` for all `y > 250000` and hence all `y > 1500`.
-/

namespace MontgomeryVaughan1973.v1.LargeSieveBrunTitchmarsh

open Real Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable section

/-! ### 1. Farey Fractions, Spacing `1 / (q Q)`, and Ramanujan Sum `= μ(q)` -/

lemma eChar_int (k : ℤ) : WeightedLargeSieve.eChar (k : ℝ) = 1 := by
  unfold WeightedLargeSieve.eChar
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma eChar_add_int (x : ℝ) (k : ℤ) :
    WeightedLargeSieve.eChar (x + (k : ℝ)) = WeightedLargeSieve.eChar x := by
  rw [WeightedLargeSieve.eChar_add, eChar_int, mul_one]

def fareyFinset (Q : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 Q).filter Squarefree).biUnion fun q =>
    ((Finset.range q).filter (Nat.Coprime · q)).image fun a => (q, a)

lemma mem_fareyFinset {Q : ℕ} {x : ℕ × ℕ} :
    x ∈ fareyFinset Q ↔
      1 ≤ x.1 ∧ x.1 ≤ Q ∧ Squarefree x.1 ∧ x.2 < x.1 ∧ Nat.Coprime x.2 x.1 := by
  rcases x with ⟨q, a⟩
  simp only [fareyFinset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc,
    Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨q', ⟨⟨hq1, hqQ⟩, hsq⟩, a', ⟨ha', hcop⟩, hq_eq, ha_eq⟩
    subst hq_eq; subst ha_eq
    exact ⟨hq1, hqQ, hsq, ha', hcop⟩
  · rintro ⟨hq1, hqQ, hsq, ha, hcop⟩
    exact ⟨q, ⟨⟨hq1, hqQ⟩, hsq⟩, a, ⟨ha, hcop⟩, rfl, rfl⟩

lemma farey_sep {Q : ℕ} {r s : ℕ × ℕ}
    (hr : r ∈ fareyFinset Q) (hs : s ∈ fareyFinset Q) (hrs : r ≠ s) (k : ℤ) :
    1 / ((r.1 : ℝ) * (Q : ℝ)) ≤
      |(r.2 : ℝ) / (r.1 : ℝ) - (s.2 : ℝ) / (s.1 : ℝ) - (k : ℝ)| := by
  rcases r with ⟨q, a⟩
  rcases s with ⟨q', a'⟩
  rw [mem_fareyFinset] at hr hs
  obtain ⟨hq1, hqQ, _, ha_lt, hcop⟩ := hr
  obtain ⟨hq'1, hq'Q, _, ha'_lt, hcop'⟩ := hs
  let z : ℤ := (a : ℤ) * (q' : ℤ) - (a' : ℤ) * (q : ℤ) - k * (q : ℤ) * (q' : ℤ)
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hdvd1_z : (q : ℤ) ∣ (a : ℤ) * (q' : ℤ) := by
      refine ⟨a' + k * q', ?_⟩
      dsimp only [z] at hz0; linarith
    have hdvd1 : q ∣ a * q' := by exact_mod_cast hdvd1_z
    have hqq' : q ∣ q' := hcop.symm.dvd_of_dvd_mul_left hdvd1
    have hdvd2_z : (q' : ℤ) ∣ (a' : ℤ) * (q : ℤ) := by
      refine ⟨a - k * q, ?_⟩
      dsimp only [z] at hz0; linarith
    have hdvd2 : q' ∣ a' * q := by exact_mod_cast hdvd2_z
    have hq'q : q' ∣ q := hcop'.symm.dvd_of_dvd_mul_left hdvd2
    have hq_eq : q = q' := Nat.dvd_antisymm hqq' hq'q
    subst hq_eq
    have hq_pos_z : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq1
    have ha_diff : ((a : ℤ) - (a' : ℤ)) * (q : ℤ) = (k * (q : ℤ)) * (q : ℤ) := by
      dsimp only [z] at hz0; linarith
    have ha_k : (a : ℤ) - (a' : ℤ) = k * (q : ℤ) :=
      mul_right_cancel₀ (ne_of_gt hq_pos_z) ha_diff
    have hk0 : k = 0 := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hkneg | hkpos
      · have : k * (q : ℤ) ≤ -1 * (q : ℤ) :=
          mul_le_mul_of_nonneg_right (by omega : k ≤ -1) (le_of_lt hq_pos_z)
        omega
      · have : 1 * (q : ℤ) ≤ k * (q : ℤ) :=
          mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ k) (le_of_lt hq_pos_z)
        omega
    rw [hk0, zero_mul] at ha_k
    exact hrs (Prod.ext rfl (by omega))
  have hz_ge1 : (1 : ℝ) ≤ |(z : ℝ)| := by
    have : (1 : ℤ) ≤ |z| := Int.one_le_abs hz_ne
    exact_mod_cast this
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hq'_pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'1
  have hq'_le_Q : (q' : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hq'Q
  have hfrac : (a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ) - (k : ℝ) =
      (z : ℝ) / ((q : ℝ) * (q' : ℝ)) := by
    dsimp only [z]; push_cast
    field_simp [ne_of_gt hq_pos, ne_of_gt hq'_pos]
  rw [hfrac, abs_div, abs_of_pos (mul_pos hq_pos hq'_pos)]
  calc 1 / ((q : ℝ) * (Q : ℝ))
      ≤ 1 / ((q : ℝ) * (q' : ℝ)) :=
        one_div_le_one_div_of_le (mul_pos hq_pos hq'_pos)
          (mul_le_mul_of_nonneg_left hq'_le_Q (le_of_lt hq_pos))
    _ ≤ |(z : ℝ)| / ((q : ℝ) * (q' : ℝ)) :=
        div_le_div_of_nonneg_right hz_ge1 (le_of_lt (mul_pos hq_pos hq'_pos))

def ram1 (q : ℕ) : ℂ :=
  ∑ a ∈ (Finset.range q).filter (Nat.Coprime · q),
    WeightedLargeSieve.eChar ((a : ℝ) / (q : ℝ))

lemma ram_shift {q p : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime p q) :
    (∑ a ∈ (Finset.range q).filter (Nat.Coprime · q),
      WeightedLargeSieve.eChar ((p : ℝ) * (a : ℝ) / (q : ℝ))) = ram1 q := by
  set T := (Finset.range q).filter (Nat.Coprime · q)
  let f : ℕ → ℕ := fun a => (p * a) % q
  have hmaps : T.image f ⊆ T := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range] at ha ⊢
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    dsimp only [f]
    rw [Nat.Coprime, ← Nat.gcd_rec q (p * a), Nat.gcd_comm]
    exact hcop.mul_left ha.2
  have hinj : Set.InjOn f (T : Set ℕ) := by
    intro a₁ ha₁ a₂ ha₂ hfeq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
    dsimp only [f] at hfeq
    have hdiv1 := Nat.div_add_mod (p * a₁) q
    have hdiv2 := Nat.div_add_mod (p * a₂) q
    rcases le_total a₁ a₂ with hle | hle
    · have hdvd : q ∣ p * (a₂ - a₁) := by
        refine ⟨(p * a₂) / q - (p * a₁) / q, ?_⟩
        have hmul_le : p * a₁ ≤ p * a₂ := Nat.mul_le_mul_left p hle
        have hq_div_le : (p * a₁) / q ≤ (p * a₂) / q := Nat.div_le_div_right hmul_le
        zify [hle, hmul_le, hq_div_le] at hdiv1 hdiv2 hfeq ⊢
        linarith
      have hd2 : q ∣ (a₂ - a₁) := hcop.symm.dvd_of_dvd_mul_left hdvd
      have hzero : a₂ - a₁ = 0 := Nat.eq_zero_of_dvd_of_lt hd2 (by omega)
      omega
    · have hdvd : q ∣ p * (a₁ - a₂) := by
        refine ⟨(p * a₁) / q - (p * a₂) / q, ?_⟩
        have hmul_le : p * a₂ ≤ p * a₁ := Nat.mul_le_mul_left p hle
        have hq_div_le : (p * a₂) / q ≤ (p * a₁) / q := Nat.div_le_div_right hmul_le
        zify [hle, hmul_le, hq_div_le] at hdiv1 hdiv2 hfeq ⊢
        linarith
      have hd2 : q ∣ (a₁ - a₂) := hcop.symm.dvd_of_dvd_mul_left hdvd
      have hzero : a₁ - a₂ = 0 := Nat.eq_zero_of_dvd_of_lt hd2 (by omega)
      omega
  have himg_eq : T.image f = T :=
    Finset.eq_of_subset_of_card_le hmaps (by rw [Finset.card_image_of_injOn hinj])
  unfold ram1
  change (∑ a ∈ T, WeightedLargeSieve.eChar ((p : ℝ) * (a : ℝ) / (q : ℝ))) =
    ∑ b ∈ T, WeightedLargeSieve.eChar ((b : ℝ) / (q : ℝ))
  conv_rhs => rw [← himg_eq, Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro a _
  dsimp only [f]
  set qq : ℕ := (p * a) / q
  set rr : ℕ := (p * a) % q
  have hdm : q * qq + rr = p * a := Nat.div_add_mod (p * a) q
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hsplit : (p : ℝ) * (a : ℝ) / (q : ℝ) =
      (rr : ℝ) / (q : ℝ) + ((qq : ℤ) : ℝ) := by
    have hdm_r : (q : ℝ) * (qq : ℝ) + (rr : ℝ) = (p : ℝ) * (a : ℝ) := by exact_mod_cast hdm
    rw [Int.cast_natCast]
    field_simp [hq_ne]; linarith
  rw [hsplit, eChar_add_int]

lemma sum_range_eChar {m : ℕ} (hm : 1 ≤ m) :
    (∑ x ∈ Finset.range m, WeightedLargeSieve.eChar ((x : ℝ) / (m : ℝ))) =
      if m = 1 then 1 else 0 := by
  by_cases hm1 : m = 1
  · subst hm1; simp [WeightedLargeSieve.eChar_zero]
  · simp only [hm1, ↓reduceIte]
    have hm2 : 2 ≤ m := by omega
    let ω : ℂ := WeightedLargeSieve.eChar (1 / (m : ℝ))
    have hpow : ∀ x : ℕ, WeightedLargeSieve.eChar ((x : ℝ) / (m : ℝ)) = ω ^ x := by
      intro x
      dsimp only [ω, WeightedLargeSieve.eChar]
      rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [Finset.sum_congr rfl fun x _ => hpow x]
    have hmul := geom_sum_mul ω m
    have hωm : ω ^ m = 1 := by
      rw [← hpow m, div_self (by exact_mod_cast (by omega : m ≠ 0)),
        show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, eChar_int]
    rw [hωm, sub_self] at hmul
    have hω_ne1 : ω - 1 ≠ 0 := by
      intro h0
      have hω1 : ω = 1 := sub_eq_zero.mp h0
      have hre : ω.re = Real.cos (2 * Real.pi / (m : ℝ)) := by
        dsimp only [ω, WeightedLargeSieve.eChar]
        have : 2 * (Real.pi : ℂ) * Complex.I * ((1 / (m : ℝ) : ℝ) : ℂ) =
            (((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        rw [this, Complex.exp_ofReal_mul_I_re]
      have hcos1 : Real.cos (2 * Real.pi / (m : ℝ)) = 1 := by rw [← hre, hω1]; rfl
      have hhalf : Real.cos (2 * Real.pi / (m : ℝ)) =
          1 - 2 * Real.sin (Real.pi / (m : ℝ)) ^ 2 := by
        rw [show 2 * Real.pi / (m : ℝ) = 2 * (Real.pi / (m : ℝ)) by ring, Real.cos_two_mul]
        have hpy := Real.sin_sq_add_cos_sq (Real.pi / (m : ℝ))
        linarith
      have hsin_pos : 0 < Real.sin (Real.pi / (m : ℝ)) := by
        apply Real.sin_pos_of_pos_of_lt_pi
        · have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
          have := Real.pi_pos; positivity
        · have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm2
          exact div_lt_self Real.pi_pos hm_gt1
      have : 0 < Real.sin (Real.pi / (m : ℝ)) ^ 2 := sq_pos_of_pos hsin_pos
      linarith
    exact (mul_eq_zero.mp hmul).resolve_right hω_ne1

lemma sum_divisors_ram1 {m : ℕ} (hm : 1 ≤ m) :
    (∑ d ∈ m.divisors, ram1 d) = if m = 1 then 1 else 0 := by
  rw [← sum_range_eChar hm]
  let g : ℕ → ℕ := fun x => m / Nat.gcd x m
  have hmaps : Set.MapsTo g (Finset.range m : Set ℕ) (m.divisors : Set ℕ) := by
    intro x _
    rw [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right x m), by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro d hd
  have hd_mem := Nat.mem_divisors.mp hd
  have hd_dvd : d ∣ m := hd_mem.1
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  set k := m / d
  have hkd : k * d = m := Nat.div_mul_cancel hd_dvd
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_zero : k = 0 := Nat.eq_zero_of_not_pos hk0
    rw [hk_zero, zero_mul] at hkd; omega
  have hfib : (Finset.range m).filter (fun x => g x = d) =
      ((Finset.range d).filter (Nat.Coprime · d)).image (fun b => k * b) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, g]
    constructor
    · rintro ⟨hxm, hgd⟩
      set g₀ := Nat.gcd x m
      have hg₀_dvd_m : g₀ ∣ m := Nat.gcd_dvd_right x m
      have hg₀_dvd_x : g₀ ∣ x := Nat.gcd_dvd_left x m
      have hgd' : m / g₀ = d := hgd
      have hg₀_mul : g₀ * d = k * d := by
        calc g₀ * d = g₀ * (m / g₀) := by rw [hgd']
          _ = m := Nat.mul_div_cancel' hg₀_dvd_m
          _ = k * d := hkd.symm
      have hg₀_eq : g₀ = k := Nat.eq_of_mul_eq_mul_right hd_pos hg₀_mul
      refine ⟨x / k, ⟨?_, ?_⟩, ?_⟩
      · have hxb : k * (x / k) = x := by rw [← hg₀_eq]; exact Nat.mul_div_cancel' hg₀_dvd_x
        have : k * (x / k) < k * d := by rw [hxb, hkd]; exact hxm
        exact lt_of_mul_lt_mul_left' this
      · rw [Nat.Coprime]
        have hxb : k * (x / k) = x := by rw [← hg₀_eq]; exact Nat.mul_div_cancel' hg₀_dvd_x
        have hgcd_mul : k * Nat.gcd (x / k) d = k * 1 := by
          rw [← Nat.gcd_mul_left, hxb, hkd, mul_one]; exact hg₀_eq
        exact Nat.eq_of_mul_eq_mul_left hk_pos hgcd_mul
      · rw [← hg₀_eq]; exact Nat.mul_div_cancel' hg₀_dvd_x
    · rintro ⟨b, ⟨hbd, hcop⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← hkd]; exact Nat.mul_lt_mul_of_pos_left hbd hk_pos
      · have hgcd : Nat.gcd (k * b) m = k := by
          rw [← hkd, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
        rw [hgcd, ← hkd, Nat.mul_div_right d hk_pos]
  rw [hfib]
  have hinj : Set.InjOn (fun b => k * b)
      (((Finset.range d).filter (Nat.Coprime · d)) : Set ℕ) := by
    intro b₁ _ b₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left hk_pos heq
  rw [Finset.sum_image hinj]
  unfold ram1
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  rw [← hkd]; push_cast
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hk_pos)
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hd_pos)
  field_simp [hk_ne, hd_ne]

lemma ram1_eq_moebius {q : ℕ} (hq : 1 ≤ q) : ram1 q = (μ q : ℂ) := by
  let R_af : ArithmeticFunction ℂ := ⟨fun n => if n = 0 then 0 else ram1 n, by simp⟩
  have hRz : R_af * (ArithmeticFunction.zeta : ArithmeticFunction ℂ) = 1 := by
    ext m
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp
    · have hcongr : (∑ d ∈ m.divisors, R_af d) = ∑ d ∈ m.divisors, ram1 d := by
        apply Finset.sum_congr rfl
        intro d hd
        have hd_ne : d ≠ 0 := ne_of_gt (Nat.pos_of_mem_divisors hd)
        change (if d = 0 then 0 else ram1 d) = ram1 d
        simp [hd_ne]
      rw [hcongr, sum_divisors_ram1 hm_pos]
  have hRμ : R_af = (μ : ArithmeticFunction ℂ) := by
    calc R_af = R_af * 1 := (mul_one _).symm
      _ = R_af * ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * (μ : ArithmeticFunction ℂ)) := by
          rw [ArithmeticFunction.coe_zeta_mul_coe_moebius]
      _ = (R_af * (ArithmeticFunction.zeta : ArithmeticFunction ℂ)) * (μ : ArithmeticFunction ℂ) :=
          (mul_assoc _ _ _).symm
      _ = (μ : ArithmeticFunction ℂ) := by rw [hRz, one_mul]
  have hq_ne : q ≠ 0 := by omega
  have hval := congrArg (fun f : ArithmeticFunction ℂ => f q) hRμ
  simpa [R_af, hq_ne] using hval

lemma norm_ram1_of_squarefree {q : ℕ} (hq : 1 ≤ q) (hsq : Squarefree q) : ‖ram1 q‖ = 1 := by
  rw [ram1_eq_moebius hq, ArithmeticFunction.moebius_apply_of_squarefree hsq]
  push_cast
  rw [norm_pow, norm_neg, norm_one, one_pow]

/-! ### 2. Sifted Prime Bound via `WeightedLargeSieve` (`c = 12 / 5`) -/

theorem prime_Ioc_card_le_sieve (M N Q : ℕ) (hQ : 1 ≤ Q)
    (hW_pos : 0 < ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
      1 / ((Nat.totient q : ℝ) * ((N : ℝ) + (12 / 5 : ℝ) * (q : ℝ) * (Q : ℝ)))) :
    (((Finset.Ioc M (M + N)).filter Nat.Prime).card : ℝ) ≤
      (Nat.primeCounting Q : ℝ) +
        1 / (∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
          1 / ((Nat.totient q : ℝ) * ((N : ℝ) + (12 / 5 : ℝ) * (q : ℝ) * (Q : ℝ)))) := by
  set P_all := (Finset.Ioc M (M + N)).filter Nat.Prime
  set P_le := P_all.filter (· ≤ Q)
  set P_gt := P_all.filter (fun p => ¬(p ≤ Q))
  have hsplit_card : P_all.card = P_le.card + P_gt.card :=
    (Finset.card_filter_add_card_filter_not (s := P_all) (p := (· ≤ Q))).symm
  have hPle_le : P_le.card ≤ Nat.primeCounting Q := by
    have h0 := WheelSmallY.nat_primeCounting_add 0 Q
    simp only [Nat.zero_add, Nat.primeCounting_zero] at h0
    rw [h0]
    apply Finset.card_le_card
    intro p hp
    simp only [P_le, P_all, Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    exact ⟨⟨lt_of_le_of_lt (Nat.zero_le M) hp.1.1.1, hp.2⟩, hp.1.2⟩
  -- Bound P_gt.card using WeightedLargeSieve on fareyFinset Q
  set F := fareyFinset Q
  let α : { x // x ∈ F } → ℝ := fun r => (r.1.2 : ℝ) / (r.1.1 : ℝ)
  let δ : { x // x ∈ F } → ℝ := fun r => 1 / ((r.1.1 : ℝ) * (Q : ℝ))
  have hδ_pos : ∀ r : { x // x ∈ F }, 0 < δ r := by
    intro r
    have hm := (mem_fareyFinset.mp r.2)
    have hq_pos : (0 : ℝ) < (r.1.1 : ℝ) := by exact_mod_cast hm.1
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
    dsimp only [δ]; positivity
  have hsep : ∀ r s : { x // x ∈ F }, r ≠ s → ∀ k : ℤ, δ r ≤ |α r - α s - (k : ℝ)| := by
    intro r s hrs k
    exact farey_sep r.2 s.2 (fun heq => hrs (Subtype.ext heq)) k
  let a_seq : ℤ → ℂ := fun n => if n ∈ P_gt.image (fun p : ℕ => (p : ℤ)) then 1 else 0
  have hwls := WeightedLargeSieve.weighted_large_sieve α δ hδ_pos hsep (M : ℤ) N a_seq
  -- Simplify RHS of hwls to P_gt.card
  set Iz := Finset.Ioc (M : ℤ) ((M : ℤ) + (N : ℤ))
  have himg_sub : P_gt.image (fun p : ℕ => (p : ℤ)) ⊆ Iz := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
    simp only [P_gt, P_all, Finset.mem_filter, Finset.mem_Ioc] at hp
    rw [Finset.mem_Ioc]
    exact ⟨by exact_mod_cast hp.1.1.1, by exact_mod_cast hp.1.1.2⟩
  have hinj_z : Set.InjOn (fun p : ℕ => (p : ℤ)) (P_gt : Set ℕ) :=
    fun _ _ _ _ h => Nat.cast_injective h
  have hRHS : (∑ n ∈ Iz, ‖a_seq n‖ ^ 2) = (P_gt.card : ℝ) := by
    have h1 : (∑ n ∈ Iz, ‖a_seq n‖ ^ 2) =
        ∑ n ∈ Iz, if n ∈ P_gt.image (fun p : ℕ => (p : ℤ)) then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl; intro n _
      dsimp only [a_seq]
      split_ifs <;> simp
    rw [h1, Finset.sum_ite_mem, Finset.inter_eq_right.mpr himg_sub, Finset.sum_const,
      Finset.card_image_of_injOn hinj_z, nsmul_eq_mul, mul_one]
  -- Simplify each exponential sum over Iz
  have hexp_sum : ∀ x : ℕ × ℕ,
      (∑ n ∈ Iz, a_seq n * WeightedLargeSieve.eChar ((n : ℝ) * ((x.2 : ℝ) / (x.1 : ℝ)))) =
        ∑ p ∈ P_gt, WeightedLargeSieve.eChar ((p : ℝ) * (x.2 : ℝ) / (x.1 : ℝ)) := by
    intro x
    have h1 : (∑ n ∈ Iz, a_seq n * WeightedLargeSieve.eChar ((n : ℝ) * ((x.2 : ℝ) / (x.1 : ℝ)))) =
        ∑ n ∈ Iz, if n ∈ P_gt.image (fun p : ℕ => (p : ℤ)) then
          WeightedLargeSieve.eChar ((n : ℝ) * ((x.2 : ℝ) / (x.1 : ℝ))) else 0 := by
      apply Finset.sum_congr rfl; intro n _
      dsimp only [a_seq]
      split_ifs <;> simp
    rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr himg_sub,
      Finset.sum_image hinj_z]
    apply Finset.sum_congr rfl; intro p _
    congr 1; push_cast; ring
  -- Convert subtype sum on LHS to biUnion sum over (Icc 1 Q).filter Squarefree
  have hLHS_eq :
      (∑ r : { x // x ∈ F },
        ‖∑ n ∈ Iz, a_seq n * WeightedLargeSieve.eChar ((n : ℝ) * α r)‖ ^ 2 /
          ((N : ℝ) + (12 / 5 : ℝ) / δ r)) =
      ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
        (∑ a ∈ (Finset.range q).filter (Nat.Coprime · q),
          ‖∑ p ∈ P_gt, WeightedLargeSieve.eChar ((p : ℝ) * (a : ℝ) / (q : ℝ))‖ ^ 2) /
          ((N : ℝ) + (12 / 5 : ℝ) * (q : ℝ) * (Q : ℝ)) := by
    have hcoe := Finset.sum_coe_sort F (fun x =>
      ‖∑ n ∈ Iz, a_seq n * WeightedLargeSieve.eChar ((n : ℝ) * ((x.2 : ℝ) / (x.1 : ℝ)))‖ ^ 2 /
        ((N : ℝ) + (12 / 5 : ℝ) / (1 / ((x.1 : ℝ) * (Q : ℝ)))))
    rw [hcoe]
    dsimp only [F, fareyFinset]
    rw [Finset.sum_biUnion]
    · apply Finset.sum_congr rfl; intro q hq
      rw [Finset.sum_image (fun a₁ _ a₂ _ h => (Prod.mk.inj h).2)]
      rw [Finset.mem_filter, Finset.mem_Icc] at hq
      have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      have hQ_ne : (Q : ℝ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
      have hden : (N : ℝ) + (12 / 5 : ℝ) / (1 / ((q : ℝ) * (Q : ℝ))) =
          (N : ℝ) + (12 / 5 : ℝ) * (q : ℝ) * (Q : ℝ) := by field_simp [hq_ne, hQ_ne]
      dsimp only
      have hterm_congr : (∑ a ∈ (Finset.range q).filter (Nat.Coprime · q),
          ‖∑ n ∈ Iz, a_seq n * WeightedLargeSieve.eChar ((n : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ^ 2 /
            ((N : ℝ) + (12 / 5 : ℝ) / (1 / ((q : ℝ) * (Q : ℝ))))) =
          ∑ a ∈ (Finset.range q).filter (Nat.Coprime · q),
            ‖∑ p ∈ P_gt, WeightedLargeSieve.eChar ((p : ℝ) * (a : ℝ) / (q : ℝ))‖ ^ 2 /
              ((N : ℝ) + (12 / 5 : ℝ) * (q : ℝ) * (Q : ℝ)) := by
        apply Finset.sum_congr rfl; intro a _
        rw [hexp_sum (q, a), hden]
      rw [hterm_congr, ← Finset.sum_div]
    · intro q₁ _ q₂ _ hne s hs1 hs2 x hx
      have hx1 := hs1 hx; have hx2 := hs2 hx
      rcases Finset.mem_image.mp hx1 with ⟨a₁, _, heq1⟩
      rcases Finset.mem_image.mp hx2 with ⟨a₂, _, heq2⟩
      exact False.elim (hne (by rw [← heq1] at heq2; exact (Prod.mk.inj heq2).1.symm))
  -- Lower bound each q-summand via Cauchy–Schwarz and Ramanujan sum = μ(q)
  have hq_lb : ∀ q ∈ (Finset.Icc 1 Q).filter Squarefree,
      (P_gt.card : ℝ) ^ 2 /
          ((Nat.totient q : ℝ) * ((N : ℝ) + (12 / 5 : ℝ) * (q : ℝ) * (Q : ℝ))) ≤
        (∑ a ∈ (Finset.range q).filter (Nat.Coprime · q),
          ‖∑ p ∈ P_gt, WeightedLargeSieve.eChar ((p : ℝ) * (a : ℝ) / (q : ℝ))‖ ^ 2) /
          ((N : ℝ) + (12 / 5 : ℝ) * (q : ℝ) * (Q : ℝ)) := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    obtain ⟨⟨hq1, hqQ⟩, hsq⟩ := hq
    set T_q := (Finset.range q).filter (Nat.Coprime · q)
    have hcard_Tq : T_q.card = Nat.totient q := by
      dsimp only [T_q]
      rw [Nat.totient_eq_card_coprime]
      congr 1; ext a; simp [Nat.coprime_comm]
    have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) :=
      Nat.cast_pos.mpr (Nat.totient_pos.2 (by omega))
    have hD_pos : (0 : ℝ) < (N : ℝ) + (12 / 5 : ℝ) * (q : ℝ) * (Q : ℝ) := by
      have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      have : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
      positivity
    -- Evaluate double sum ∑_{a ∈ T_q} ∑_{p ∈ P_gt} e(p a / q) = P_gt.card * ram1 q
    have hdouble : (∑ a ∈ T_q, ∑ p ∈ P_gt,
        WeightedLargeSieve.eChar ((p : ℝ) * (a : ℝ) / (q : ℝ))) =
        (P_gt.card : ℂ) * ram1 q := by
      rw [Finset.sum_comm]
      have hp_eq : ∀ p ∈ P_gt,
          (∑ a ∈ T_q, WeightedLargeSieve.eChar ((p : ℝ) * (a : ℝ) / (q : ℝ))) = ram1 q := by
        intro p hp
        simp only [P_gt, P_all, Finset.mem_filter] at hp
        have hp_prime : Nat.Prime p := hp.1.2
        have hgt : Q < p := by omega
        have hcop : Nat.Coprime p q := by
          rw [hp_prime.coprime_iff_not_dvd]
          intro hdvd
          have : p ≤ q := Nat.le_of_dvd (by omega) hdvd
          omega
        exact ram_shift hq1 hcop
      rw [Finset.sum_congr rfl hp_eq, Finset.sum_const, nsmul_eq_mul]
    have hnorm_ge : (P_gt.card : ℝ) ≤
        ∑ a ∈ T_q, ‖∑ p ∈ P_gt, WeightedLargeSieve.eChar ((p : ℝ) * (a : ℝ) / (q : ℝ))‖ := by
      have hn1 : ‖(P_gt.card : ℂ) * ram1 q‖ = (P_gt.card : ℝ) := by
        rw [norm_mul, norm_ram1_of_squarefree hq1 hsq, mul_one, Complex.norm_natCast]
      rw [← hn1, ← hdouble]
      exact norm_sum_le T_q _
    have hCS : (P_gt.card : ℝ) ^ 2 ≤
        (Nat.totient q : ℝ) *
          ∑ a ∈ T_q, ‖∑ p ∈ P_gt, WeightedLargeSieve.eChar ((p : ℝ) * (a : ℝ) / (q : ℝ))‖ ^ 2 := by
      have hsq1 : (P_gt.card : ℝ) ^ 2 ≤
          (∑ a ∈ T_q, (1 : ℝ) *
            ‖∑ p ∈ P_gt, WeightedLargeSieve.eChar ((p : ℝ) * (a : ℝ) / (q : ℝ))‖) ^ 2 := by
        simp only [one_mul]
        exact pow_le_pow_left₀ (by positivity) hnorm_ge 2
      refine le_trans hsq1 ?_
      refine le_trans (Finset.sum_mul_sq_le_sq_mul_sq T_q (fun _ => (1 : ℝ)) _) ?_
      simp [hcard_Tq]
    rw [div_le_div_iff₀ (mul_pos hphi_pos hD_pos) hD_pos]
    nlinarith
  set W := ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
    1 / ((Nat.totient q : ℝ) * ((N : ℝ) + (12 / 5 : ℝ) * (q : ℝ) * (Q : ℝ)))
  have hsum_lb : (P_gt.card : ℝ) ^ 2 * W ≤ (P_gt.card : ℝ) := by
    have h1 : (P_gt.card : ℝ) ^ 2 * W =
        ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
          (P_gt.card : ℝ) ^ 2 /
            ((Nat.totient q : ℝ) * ((N : ℝ) + (12 / 5 : ℝ) * (q : ℝ) * (Q : ℝ))) := by
      dsimp only [W]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro q _; ring
    rw [h1]
    refine le_trans (Finset.sum_le_sum hq_lb) ?_
    rw [← hLHS_eq, ← hRHS]
    exact hwls
  have hPgt_le : (P_gt.card : ℝ) ≤ 1 / W := by
    by_cases hc0 : P_gt.card = 0
    · rw [hc0, Nat.cast_zero]; positivity
    · have hc_pos : (0 : ℝ) < (P_gt.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hc0
      rw [le_div_iff₀ hW_pos]
      nlinarith
  have hPle_r : (P_le.card : ℝ) ≤ (Nat.primeCounting Q : ℝ) := Nat.cast_le.mpr hPle_le
  have hall_r : (P_all.card : ℝ) = (P_le.card : ℝ) + (P_gt.card : ℝ) := by exact_mod_cast hsplit_card
  linarith

/-! ### 3. Mod-30 Radical Totient Bound and `O(1 / n³)` Harmonic Telescoping (`q ≥ 5400`) -/

/-- Exact prime-support fiber bound: numbers `1 ≤ n ≤ K` with `n.primeFactors = P` satisfy
`∑ n, 1 / n ≤ ∏_{p ∈ P} (1 / (p - 1))`. -/
lemma sum_inv_primeFactors_eq_le (K : ℕ) : ∀ (P : Finset ℕ),
    (∀ p ∈ P, Nat.Prime p) →
    (∑ n ∈ (Finset.Icc 1 K).filter (fun n => n.primeFactors = P), (1 / (n : ℝ))) ≤
      ∏ p ∈ P, (1 / ((p : ℝ) - 1)) := by
  intro P
  induction P using Finset.induction_on with
  | empty =>
      intro _
      rw [Finset.prod_empty]
      by_cases hK : 1 ≤ K
      · have hsub : (Finset.Icc 1 K).filter (fun n => n.primeFactors = ∅) ⊆ {1} := by
          intro n hn
          rw [Finset.mem_filter, Finset.mem_Icc] at hn
          rw [Finset.mem_singleton]
          by_contra hne1
          have hp : n.minFac ∈ n.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hne1, Nat.minFac_dvd n, by omega⟩
          rw [hn.2] at hp
          exact Finset.notMem_empty _ hp
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) ?_
        simp
      · have hempty : Finset.Icc 1 K = ∅ := Finset.Icc_eq_empty hK
        simp [hempty]
  | @insert p P' hp_notmem ih =>
      intro hall
      have hp_prime : Nat.Prime p := hall p (Finset.mem_insert_self p P')
      have hall' : ∀ q ∈ P', Nat.Prime q := fun q hq => hall q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hp_notmem]
      set S_P' := (Finset.Icc 1 K).filter (fun n => n.primeFactors = P')
      set S_ins := (Finset.Icc 1 K).filter (fun n => n.primeFactors = insert p P')
      -- Map (e, m) ↦ p ^ e * m from (Icc 1 K) ×ˢ S_P' covers S_ins
      have hsub : S_ins ⊆ ((Finset.Icc 1 K) ×ˢ S_P').image (fun em : ℕ × ℕ => p ^ em.1 * em.2) := by
        intro n hn
        simp only [S_ins, Finset.mem_filter, Finset.mem_Icc] at hn
        obtain ⟨⟨hn1, hnK⟩, hpf⟩ := hn
        have hn0 : n ≠ 0 := by omega
        have hp_in : p ∈ n.primeFactors := by rw [hpf]; exact Finset.mem_insert_self p P'
        have hp_dvd : p ∣ n := (Nat.mem_primeFactors.mp hp_in).2.1
        set e := n.factorization p
        set m := ordCompl[p] n
        have hpe_mul : p ^ e * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
        have he_pos : 1 ≤ e := hp_prime.factorization_pos_of_dvd hn0 hp_dvd
        have hm_ne0 : m ≠ 0 := by
          intro hm_zero
          rw [hm_zero, mul_zero] at hpe_mul
          exact hn0 hpe_mul.symm
        have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm_ne0
        have hpe_le_n : p ^ e ≤ n := by
          rw [← hpe_mul]; exact Nat.le_mul_of_pos_right _ hm_pos
        have he_le_K : e ≤ K :=
          le_trans (le_of_lt (Nat.lt_pow_self hp_prime.one_lt)) (le_trans hpe_le_n hnK)
        have hm_le_K : m ≤ K := by
          have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow e p hp_prime.pos
          have hm_le_mul : m ≤ p ^ e * m := Nat.le_mul_of_pos_left m hpe_pos
          rw [hpe_mul] at hm_le_mul
          exact le_trans hm_le_mul hnK
        have hp_ndvd_m : ¬(p ∣ m) := Nat.not_dvd_ordCompl hp_prime hn0
        have hmpf : m.primeFactors = P' := by
          ext q
          constructor
          · intro hqm
            obtain ⟨hq_pr, hq_dvd_m, _⟩ := Nat.mem_primeFactors.mp hqm
            have hq_dvd_n : q ∣ n := by rw [← hpe_mul]; exact dvd_mul_of_dvd_right hq_dvd_m _
            have hq_in : q ∈ insert p P' := by
              rw [← hpf]; exact Nat.mem_primeFactors.mpr ⟨hq_pr, hq_dvd_n, hn0⟩
            rcases Finset.mem_insert.mp hq_in with rfl | hqP'
            · exact absurd hq_dvd_m hp_ndvd_m
            · exact hqP'
          · intro hqP'
            have hq_pr : Nat.Prime q := hall' q hqP'
            have hq_ne_p : q ≠ p := fun heq => hp_notmem (heq ▸ hqP')
            have hq_in : q ∈ n.primeFactors := by
              rw [hpf]; exact Finset.mem_insert_of_mem hqP'
            have hq_dvd_n : q ∣ p ^ e * m := by
              rw [hpe_mul]; exact (Nat.mem_primeFactors.mp hq_in).2.1
            have hcop_qp : Nat.Coprime q (p ^ e) := by
              apply Nat.Coprime.pow_right
              rw [hq_pr.coprime_iff_not_dvd]
              intro hqp
              rcases (Nat.dvd_prime hp_prime).mp hqp with h1 | heq
              · exact hq_pr.ne_one h1
              · exact hq_ne_p heq
            exact Nat.mem_primeFactors.mpr ⟨hq_pr, hcop_qp.dvd_of_dvd_mul_left hq_dvd_n, hm_ne0⟩
        rw [Finset.mem_image]
        refine ⟨(e, m), ?_, hpe_mul⟩
        simp only [S_P', Finset.mem_product, Finset.mem_Icc, Finset.mem_filter]
        exact ⟨⟨he_pos, he_le_K⟩, ⟨hm_pos, hm_le_K⟩, hmpf⟩
      have hgeom : (∑ e ∈ Finset.Icc 1 K, (1 / (p : ℝ) ^ e)) ≤ 1 / ((p : ℝ) - 1) := by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
        have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        clear * - hp2 hp1_pos hp_pos
        induction K with
        | zero =>
            have hempty : Finset.Icc 1 0 = ∅ := by decide
            rw [hempty, Finset.sum_empty]; positivity
        | succ k ihk =>
            -- Telescoping identity: ∑_{e=1}^{k+1} 1/p^e = (1 - 1/p^(k+1)) / (p - 1) ≤ 1 / (p - 1)
            suffices htele : ∀ m : ℕ,
                (∑ e ∈ Finset.Icc 1 m, (1 / (p : ℝ) ^ e)) =
                  (1 - 1 / (p : ℝ) ^ m) / ((p : ℝ) - 1) by
              rw [htele (k + 1)]
              apply div_le_div_of_nonneg_right _ (le_of_lt hp1_pos)
              have : (0 : ℝ) ≤ 1 / (p : ℝ) ^ (k + 1) := by positivity
              linarith
            intro m
            induction m with
            | zero =>
                have hempty : Finset.Icc 1 0 = ∅ := by decide
                rw [hempty, Finset.sum_empty]; norm_num
            | succ j ihj =>
                have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
                  ext x; simp [Finset.mem_Icc, Finset.mem_insert]; omega
                have hnot : j + 1 ∉ Finset.Icc 1 j := by simp [Finset.mem_Icc]
                rw [hIcc, Finset.sum_insert hnot, ihj, pow_succ]
                field_simp [ne_of_gt hp1_pos, ne_of_gt hp_pos, ne_of_gt (pow_pos hp_pos j)]
                ring
      calc (∑ n ∈ S_ins, (1 / (n : ℝ)))
          ≤ ∑ n ∈ ((Finset.Icc 1 K) ×ˢ S_P').image (fun em : ℕ × ℕ => p ^ em.1 * em.2),
              (1 / (n : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ ∑ em ∈ (Finset.Icc 1 K) ×ˢ S_P', (1 / ((p ^ em.1 * em.2 : ℕ) : ℝ)) :=
            Finset.sum_image_le_of_nonneg fun _ _ => by positivity
        _ = (∑ e ∈ Finset.Icc 1 K, (1 / (p : ℝ) ^ e)) * (∑ m ∈ S_P', (1 / (m : ℝ))) := by
            rw [Finset.sum_product, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro e _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro m _
            push_cast; ring
        _ ≤ (1 / ((p : ℝ) - 1)) * (∏ q ∈ P', (1 / ((q : ℝ) - 1))) := by
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
            have hp_inv_nn : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) :=
              div_nonneg zero_le_one (by linarith)
            exact mul_le_mul hgeom (ih hall') (Finset.sum_nonneg fun _ _ => by positivity) hp_inv_nn

lemma totient_eq_prod_sub_one_of_squarefree : ∀ {m : ℕ},
    1 ≤ m → Squarefree m → (Nat.totient m : ℝ) = ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) := by
  intro m hm hsq
  have hprod : ∏ p ∈ m.primeFactors, p = m := Nat.prod_primeFactors_of_squarefree hsq
  have htot_gen : ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) →
      Nat.totient (∏ p ∈ P, p) = ∏ p ∈ P, (p - 1) := by
    intro P
    induction P using Finset.induction_on with
    | empty => intro _; simp
    | @insert p s hp_not ih =>
        intro hall
        have hp_pr : Nat.Prime p := hall p (Finset.mem_insert_self p s)
        have hall_s : ∀ q ∈ s, Nat.Prime q := fun q hq => hall q (Finset.mem_insert_of_mem hq)
        have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
          apply Nat.Coprime.prod_right
          intro q hq
          have hq_pr : Nat.Prime q := hall_s q hq
          rw [hp_pr.coprime_iff_not_dvd]
          intro hdvd
          rcases (Nat.dvd_prime hq_pr).mp hdvd with h1 | heq
          · exact hp_pr.ne_one h1
          · exact hp_not (heq ▸ hq)
        rw [Finset.prod_insert hp_not, Finset.prod_insert hp_not,
          Nat.totient_mul hcop, Nat.totient_prime hp_pr, ih hall_s]
  have htot := htot_gen m.primeFactors (fun p hp => (Nat.mem_primeFactors.mp hp).1)
  rw [hprod] at htot
  rw [htot, Nat.cast_prod]
  apply Finset.prod_congr rfl; intro p hp
  have hp1 : 1 ≤ p := (Nat.mem_primeFactors.mp hp).1.pos
  simp [Nat.cast_sub hp1]

/-- Radical fiberwise lower bound modulo `30`:
`∑_{1 ≤ n ≤ X, Coprime n 30} 1 / n ≤ ∑_{1 ≤ m ≤ X, Squarefree m ∧ Coprime m 30} 1 / φ(m)`. -/
lemma h_cop30_le_sqfree_totient (X : ℕ) :
    (∑ n ∈ (Finset.Icc 1 X).filter (Nat.Coprime · 30), (1 / (n : ℝ))) ≤
      ∑ m ∈ (Finset.Icc 1 X).filter (fun m => Squarefree m ∧ Nat.Coprime m 30),
        (1 / (Nat.totient m : ℝ)) := by
  set U := (Finset.Icc 1 X).filter (Nat.Coprime · 30)
  set V := (Finset.Icc 1 X).filter (fun m => Squarefree m ∧ Nat.Coprime m 30)
  let rad : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors, p
  have hrad_props : ∀ n ∈ U, rad n ∈ V ∧ (rad n).primeFactors = n.primeFactors := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnX⟩, hcop30⟩ := hn
    have hn0 : n ≠ 0 := by omega
    have hsq_rad : Squarefree (rad n) := by
      dsimp only [rad]
      suffices hgen : ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) → Squarefree (∏ p ∈ P, p) from
        hgen n.primeFactors (fun p hp => (Nat.mem_primeFactors.mp hp).1)
      intro P
      induction P using Finset.induction_on with
      | empty => intro _; simp [Squarefree]
      | @insert p s hp_not ih =>
          intro hall
          have hp_pr := hall p (Finset.mem_insert_self p s)
          have hall_s : ∀ q ∈ s, Nat.Prime q := fun q hq => hall q (Finset.mem_insert_of_mem hq)
          have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
            apply Nat.Coprime.prod_right; intro q hq
            have hq_pr := hall_s q hq
            rw [hp_pr.coprime_iff_not_dvd]; intro hd
            rcases (Nat.dvd_prime hq_pr).mp hd with h1 | heq
            · exact hp_pr.ne_one h1
            · exact hp_not (heq ▸ hq)
          rw [Finset.prod_insert hp_not, Nat.squarefree_mul hcop]
          exact ⟨hp_pr.squarefree, ih hall_s⟩
    have hdvd_rad : rad n ∣ n := Nat.prod_primeFactors_dvd n
    have hrad_pos : 1 ≤ rad n := Nat.pos_of_dvd_of_pos hdvd_rad (by omega)
    have hrad_le_X : rad n ≤ X := le_trans (Nat.le_of_dvd (by omega) hdvd_rad) hnX
    have hcop_rad : Nat.Coprime (rad n) 30 := hcop30.coprime_dvd_left hdvd_rad
    have hpf_eq : (rad n).primeFactors = n.primeFactors := by
      ext p
      constructor
      · intro hp
        obtain ⟨hp_pr, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
        exact Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_trans hp_dvd hdvd_rad, hn0⟩
      · intro hp
        have hp_pr := (Nat.mem_primeFactors.mp hp).1
        exact Nat.mem_primeFactors.mpr
          ⟨hp_pr, Finset.dvd_prod_of_mem _ hp, by omega⟩
    refine ⟨?_, hpf_eq⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hrad_pos, hrad_le_X⟩, hsq_rad, hcop_rad⟩
  have hmaps : Set.MapsTo rad (U : Set ℕ) (V : Set ℕ) :=
    fun n hn => (hrad_props n hn).1
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_le_sum
  intro m hm
  have hm_mem := hm
  rw [Finset.mem_filter, Finset.mem_Icc] at hm_mem
  obtain ⟨⟨hm1, _⟩, hsq_m, _⟩ := hm_mem
  have hsub_fib : U.filter (fun n => rad n = m) ⊆
      (Finset.Icc 1 X).filter (fun n => n.primeFactors = m.primeFactors) := by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    obtain ⟨hnU, hrad_eq⟩ := hn
    have hpf := (hrad_props n hnU).2
    rw [hrad_eq] at hpf
    exact ⟨(Finset.mem_filter.mp hnU).1, hpf.symm⟩
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_fib fun _ _ _ => by positivity) ?_
  refine le_trans (sum_inv_primeFactors_eq_le X m.primeFactors
    (fun p hp => (Nat.mem_primeFactors.mp hp).1)) ?_
  rw [totient_eq_prod_sub_one_of_squarefree hm1 hsq_m, Finset.prod_div_distrib, Finset.prod_const_one]

/-- Lifting across the `8` squarefree divisors `{1, 2, 3, 5, 6, 10, 15, 30}` of `30`. -/
lemma sqfree_of_list (L : List ℕ)
    (h1 : CertTable.isStrictlyInc L = true) (h2 : L.all CertTable.isPrime5400 = true) :
    Squarefree L.prod :=
  (CertTable.list_prod_props L h1 (fun p hp =>
    CertTable.isPrime5400_imp_prime ((List.all_eq_true.mp h2) p hp))).1

def divs30 : Finset ℕ := {1, 2, 3, 5, 6, 10, 15, 30}

lemma s_totient_ge_sum_divs30 (q : ℕ) :
    (∑ d ∈ divs30,
      (1 / (Nat.totient d : ℝ)) *
        ∑ n ∈ (Finset.Icc 1 (q / d)).filter (Nat.Coprime · 30), (1 / (n : ℝ))) ≤
      ∑ j ∈ (Finset.Icc 1 q).filter Squarefree, (1 / (Nat.totient j : ℝ)) := by
  set P_pairs := divs30.biUnion fun d =>
    ((Finset.Icc 1 (q / d)).filter (fun m => Squarefree m ∧ Nat.Coprime m 30)).image
      fun m => (d, m)
  have hd_props : ∀ d ∈ divs30, 1 ≤ d ∧ d ∣ 30 ∧ Squarefree d := by
    intro d hd
    simp only [divs30, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, sqfree_of_list [] rfl rfl⟩
    · exact ⟨by norm_num, by norm_num, sqfree_of_list [2] (by decide) (by decide)⟩
    · exact ⟨by norm_num, by norm_num, sqfree_of_list [3] (by decide) (by decide)⟩
    · exact ⟨by norm_num, by norm_num, sqfree_of_list [5] (by decide) (by decide)⟩
    · exact ⟨by norm_num, by norm_num, sqfree_of_list [2, 3] (by decide) (by decide)⟩
    · exact ⟨by norm_num, by norm_num, sqfree_of_list [2, 5] (by decide) (by decide)⟩
    · exact ⟨by norm_num, by norm_num, sqfree_of_list [3, 5] (by decide) (by decide)⟩
    · exact ⟨by norm_num, by norm_num, sqfree_of_list [2, 3, 5] (by decide) (by decide)⟩
  have hdisj : (divs30 : Set ℕ).PairwiseDisjoint fun d =>
      ((Finset.Icc 1 (q / d)).filter (fun m => Squarefree m ∧ Nat.Coprime m 30)).image
        fun m => (d, m) := by
    intro d₁ _ d₂ _ hne s hs1 hs2 x hx
    rcases Finset.mem_image.mp (hs1 hx) with ⟨m₁, _, h1⟩
    rcases Finset.mem_image.mp (hs2 hx) with ⟨m₂, _, h2⟩
    rw [← h1] at h2
    exact False.elim (hne (Prod.mk.inj h2).1.symm)
  have hinj_mul : Set.InjOn (fun dm : ℕ × ℕ => dm.1 * dm.2) (P_pairs : Set (ℕ × ℕ)) := by
    intro ⟨d₁, m₁⟩ h1 ⟨d₂, m₂⟩ h2 heq
    simp only [P_pairs, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_filter, Finset.mem_Icc, Prod.mk.injEq] at h1 h2
    obtain ⟨d₁', hd₁, m₁', ⟨⟨_, _⟩, _, hcop1⟩, hdeq1, hmeq1⟩ := h1
    obtain ⟨d₂', hd₂, m₂', ⟨⟨_, _⟩, _, hcop2⟩, hdeq2, hmeq2⟩ := h2
    subst hdeq1; subst hmeq1; subst hdeq2; subst hmeq2
    dsimp only at heq
    obtain ⟨hd₁_pos, hd₁_dvd, _⟩ := hd_props d₁' hd₁
    obtain ⟨_, hd₂_dvd, _⟩ := hd_props d₂' hd₂
    have hgcd1 : Nat.gcd (d₁' * m₁') 30 = d₁' := by
      rcases hd₁_dvd with ⟨k₁, hk₁⟩
      rw [hk₁, Nat.gcd_mul_left]
      have hcop_k : Nat.Coprime m₁' k₁ := hcop1.coprime_dvd_right ⟨d₁', by rw [hk₁, mul_comm]⟩
      rw [hcop_k.gcd_eq_one, mul_one]
    have hgcd2 : Nat.gcd (d₂' * m₂') 30 = d₂' := by
      rcases hd₂_dvd with ⟨k₂, hk₂⟩
      rw [hk₂, Nat.gcd_mul_left]
      have hcop_k : Nat.Coprime m₂' k₂ := hcop2.coprime_dvd_right ⟨d₂', by rw [hk₂, mul_comm]⟩
      rw [hcop_k.gcd_eq_one, mul_one]
    have hd_eq : d₁' = d₂' := by rw [← hgcd1, heq, hgcd2]
    subst hd_eq
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hd₁_pos heq)
  have himg_sub : P_pairs.image (fun dm : ℕ × ℕ => dm.1 * dm.2) ⊆
      (Finset.Icc 1 q).filter Squarefree := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨⟨d, m⟩, hdm, rfl⟩
    simp only [P_pairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_Icc, Prod.mk.injEq] at hdm
    obtain ⟨d', hd, m', ⟨⟨hm1, hmq⟩, hsq_m, hcop_m⟩, hdeq, hmeq⟩ := hdm
    subst hdeq; subst hmeq
    obtain ⟨hd1, hd_dvd, hsq_d⟩ := hd_props d' hd
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hcop_dm : Nat.Coprime d' m' := (hcop_m.coprime_dvd_right hd_dvd).symm
    refine ⟨⟨Nat.mul_pos hd1 hm1, ?_⟩, (Nat.squarefree_mul hcop_dm).mpr ⟨hsq_d, hsq_m⟩⟩
    exact le_trans (Nat.mul_le_mul_left d' hmq) (Nat.mul_div_le q d')
  calc (∑ d ∈ divs30,
          (1 / (Nat.totient d : ℝ)) *
            ∑ n ∈ (Finset.Icc 1 (q / d)).filter (Nat.Coprime · 30), (1 / (n : ℝ)))
      ≤ ∑ d ∈ divs30,
          (1 / (Nat.totient d : ℝ)) *
            ∑ m ∈ (Finset.Icc 1 (q / d)).filter (fun m => Squarefree m ∧ Nat.Coprime m 30),
              (1 / (Nat.totient m : ℝ)) := by
        apply Finset.sum_le_sum; intro d _
        exact mul_le_mul_of_nonneg_left (h_cop30_le_sqfree_totient (q / d)) (by positivity)
    _ = ∑ dm ∈ P_pairs, (1 / (Nat.totient (dm.1 * dm.2) : ℝ)) := by
        dsimp only [P_pairs]
        rw [Finset.sum_biUnion hdisj]
        apply Finset.sum_congr rfl; intro d hd
        rw [Finset.sum_image (fun m₁ _ m₂ _ h => (Prod.mk.inj h).2), Finset.mul_sum]
        apply Finset.sum_congr rfl; intro m hm
        rw [Finset.mem_filter] at hm
        obtain ⟨_, hd_dvd, _⟩ := hd_props d hd
        have hcop_dm : Nat.Coprime d m := (hm.2.2.coprime_dvd_right hd_dvd).symm
        rw [Nat.totient_mul hcop_dm, Nat.cast_mul]
        ring
    _ = ∑ j ∈ P_pairs.image (fun dm : ℕ × ℕ => dm.1 * dm.2), (1 / (Nat.totient j : ℝ)) :=
        (Finset.sum_image (f := fun j : ℕ => 1 / (Nat.totient j : ℝ)) hinj_mul).symm
    _ ≤ ∑ j ∈ (Finset.Icc 1 q).filter Squarefree, (1 / (Nat.totient j : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by positivity

/-- Harmonic sum `H Y = ∑_{n=1}^Y 1 / n`. -/
def harmSum (Y : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 Y, (1 / (n : ℝ))

lemma sum_inv_dvd_eq (X e : ℕ) (he : 1 ≤ e) :
    (∑ n ∈ (Finset.Icc 1 X).filter (fun n => e ∣ n), (1 / (n : ℝ))) =
      (1 / (e : ℝ)) * harmSum (X / e) := by
  have hfib : (Finset.Icc 1 X).filter (fun n => e ∣ n) =
      (Finset.Icc 1 (X / e)).image (fun k => e * k) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hn1, hnX⟩, ⟨k, rfl⟩⟩
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have : k = 0 := by omega
        rw [this, mul_zero] at hn1; omega
      exact ⟨k, ⟨hk1, Nat.le_div_iff_mul_le he |>.mpr (by rw [mul_comm]; exact hnX)⟩, rfl⟩
    · rintro ⟨k, ⟨hk1, hkX⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos he hk1, ?_⟩, dvd_mul_right e k⟩
      exact le_trans (Nat.mul_le_mul_left e hkX) (Nat.mul_div_le X e)
  rw [hfib, Finset.sum_image (fun k₁ _ k₂ _ h => Nat.eq_of_mul_eq_mul_left he h)]
  unfold harmSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  push_cast; ring

/-- Mod-30 inclusion-exclusion identity via `(1 - [2∣n]) (1 - [3∣n]) (1 - [5∣n])`. -/
lemma h_cop30_eq_ie (X : ℕ) :
    (∑ n ∈ (Finset.Icc 1 X).filter (Nat.Coprime · 30), (1 / (n : ℝ))) =
      harmSum X - (1 / 2 : ℝ) * harmSum (X / 2) - (1 / 3 : ℝ) * harmSum (X / 3) -
        (1 / 5 : ℝ) * harmSum (X / 5) + (1 / 6 : ℝ) * harmSum (X / 6) +
        (1 / 10 : ℝ) * harmSum (X / 10) + (1 / 15 : ℝ) * harmSum (X / 15) -
        (1 / 30 : ℝ) * harmSum (X / 30) := by
  have hpt : ∀ n : ℕ,
      (if Nat.Coprime n 30 then (1 / (n : ℝ)) else 0) =
        (1 / (n : ℝ)) -
        (if 2 ∣ n then (1 / (n : ℝ)) else 0) -
        (if 3 ∣ n then (1 / (n : ℝ)) else 0) -
        (if 5 ∣ n then (1 / (n : ℝ)) else 0) +
        (if 6 ∣ n then (1 / (n : ℝ)) else 0) +
        (if 10 ∣ n then (1 / (n : ℝ)) else 0) +
        (if 15 ∣ n then (1 / (n : ℝ)) else 0) -
        (if 30 ∣ n then (1 / (n : ℝ)) else 0) := by
    intro n
    have hcop_iff : Nat.Coprime n 30 ↔ ¬(2 ∣ n) ∧ ¬(3 ∣ n) ∧ ¬(5 ∣ n) := by
      constructor
      · intro hc
        refine ⟨fun h2 => ?_, fun h3 => ?_, fun h5 => ?_⟩
        · have : 2 ∣ Nat.gcd n 30 := Nat.dvd_gcd h2 (by norm_num)
          rw [hc.gcd_eq_one] at this; omega
        · have : 3 ∣ Nat.gcd n 30 := Nat.dvd_gcd h3 (by norm_num)
          rw [hc.gcd_eq_one] at this; omega
        · have : 5 ∣ Nat.gcd n 30 := Nat.dvd_gcd h5 (by norm_num)
          rw [hc.gcd_eq_one] at this; omega
      · rintro ⟨h2, h3, h5⟩
        rw [Nat.Coprime]
        by_contra hne1
        have hg_dvd30 : Nat.gcd n 30 ∣ 30 := Nat.gcd_dvd_right n 30
        have hg_dvdn : Nat.gcd n 30 ∣ n := Nat.gcd_dvd_left n 30
        have hg_pos : 0 < Nat.gcd n 30 := Nat.gcd_pos_of_pos_right n (by norm_num)
        have hp_pr := Nat.minFac_prime hne1
        have hp_dvdg := Nat.minFac_dvd (Nat.gcd n 30)
        have hp_dvd30 : (Nat.gcd n 30).minFac ∣ 30 := dvd_trans hp_dvdg hg_dvd30
        have hp_dvdn : (Nat.gcd n 30).minFac ∣ n := dvd_trans hp_dvdg hg_dvdn
        have hp_le30 : (Nat.gcd n 30).minFac ≤ 30 := Nat.le_of_dvd (by norm_num) hp_dvd30
        set p := (Nat.gcd n 30).minFac
        have hp2 : 2 ≤ p := hp_pr.two_le
        -- Any prime p ≤ 30 dividing 30 is 2, 3, or 5
        have hp235 : p = 2 ∨ p = 3 ∨ p = 5 := by
          have h30_fac : 30 = 2 * (3 * 5) := by norm_num
          rw [h30_fac] at hp_dvd30
          rcases hp_pr.dvd_mul.mp hp_dvd30 with h_2 | h_15
          · left; rcases (Nat.dvd_prime Nat.prime_two).mp h_2 with h1 | h2e
            · exact absurd h1 hp_pr.ne_one
            · exact h2e
          · rcases hp_pr.dvd_mul.mp h_15 with h_3 | h_5
            · right; left; rcases (Nat.dvd_prime Nat.prime_three).mp h_3 with h1 | h3e
              · exact absurd h1 hp_pr.ne_one
              · exact h3e
            · right; right; rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp h_5 with h1 | h5e
              · exact absurd h1 hp_pr.ne_one
              · exact h5e
        rcases hp235 with hp_eq | hp_eq | hp_eq
        · rw [hp_eq] at hp_dvdn; exact h2 hp_dvdn
        · rw [hp_eq] at hp_dvdn; exact h3 hp_dvdn
        · rw [hp_eq] at hp_dvdn; exact h5 hp_dvdn
    have hd6 : (6 ∣ n) ↔ (2 ∣ n ∧ 3 ∣ n) := by omega
    have hd10 : (10 ∣ n) ↔ (2 ∣ n ∧ 5 ∣ n) := by omega
    have hd15 : (15 ∣ n) ↔ (3 ∣ n ∧ 5 ∣ n) := by omega
    have hd30 : (30 ∣ n) ↔ (2 ∣ n ∧ 3 ∣ n ∧ 5 ∣ n) := by omega
    by_cases h2 : 2 ∣ n <;> by_cases h3 : 3 ∣ n <;> by_cases h5 : 5 ∣ n <;>
      simp [hcop_iff, hd6, hd10, hd15, hd30, h2, h3, h5]
  rw [Finset.sum_filter]
  rw [Finset.sum_congr rfl fun n _ => hpt n]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_filter]
  rw [sum_inv_dvd_eq X 2 (by norm_num), sum_inv_dvd_eq X 3 (by norm_num),
    sum_inv_dvd_eq X 5 (by norm_num), sum_inv_dvd_eq X 6 (by norm_num),
    sum_inv_dvd_eq X 10 (by norm_num), sum_inv_dvd_eq X 15 (by norm_num),
    sum_inv_dvd_eq X 30 (by norm_num)]
  rfl

/-- `O(1 / n³)` midpoint harmonic bounds for `Y ≥ 3`:
`11/6 + log((Y + 1/2) / (7/2)) - 1/196 ≤ harmSum Y ≤ 11/6 + log((Y + 1/2) / (7/2))`. -/
lemma inv_nat_le_log_mid {n : ℕ} (hn : 1 ≤ n) :
    1 / (n : ℝ) ≤ Real.log ((n : ℝ) + 1 / 2) - Real.log ((n : ℝ) - 1 / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlo_pos : (0 : ℝ) < (n : ℝ) - 1 / 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hhi_pos : (0 : ℝ) < (n : ℝ) + 1 / 2 := by linarith
  have habs_le : |1 / (n : ℝ)| ≤ 1 := by
    rw [abs_of_pos (by positivity)]
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_le_one_of_le₀ this (le_of_lt hn_pos)
  have hbnd := Real.exp_bound habs_le (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hbnd
  rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ))] at hbnd
  have hexp_ub : Real.exp (1 / (n : ℝ)) ≤
      1 + 1 / (n : ℝ) + (1 / (n : ℝ)) ^ 2 / 2 + 2 / (9 * (n : ℝ) ^ 3) := by
    have h1 := (abs_sub_le_iff.mp hbnd).1
    have h2 : (1 / (n : ℝ)) ^ 3 * (((3 + 1 : ℕ) : ℝ) * (((6 : ℕ) : ℝ) * ((3 : ℕ) : ℝ))⁻¹) =
        2 / (9 * (n : ℝ) ^ 3) := by push_cast; ring
    linarith
  have hrat : ((n : ℝ) - 1 / 2) *
      (1 + 1 / (n : ℝ) + (1 / (n : ℝ)) ^ 2 / 2 + 2 / (9 * (n : ℝ) ^ 3)) ≤ (n : ℝ) + 1 / 2 := by
    have hid : ((n : ℝ) + 1 / 2) -
        ((n : ℝ) - 1 / 2) * (1 + 1 / (n : ℝ) + (1 / (n : ℝ)) ^ 2 / 2 + 2 / (9 * (n : ℝ) ^ 3)) =
        1 / (36 * (n : ℝ) ^ 2) + 1 / (9 * (n : ℝ) ^ 3) := by
      field_simp [ne_of_gt hn_pos]; ring
    have hnn : (0 : ℝ) ≤ 1 / (36 * (n : ℝ) ^ 2) + 1 / (9 * (n : ℝ) ^ 3) := by positivity
    linarith
  have hexp_le_div : Real.exp (1 / (n : ℝ)) ≤ ((n : ℝ) + 1 / 2) / ((n : ℝ) - 1 / 2) := by
    rw [le_div_iff₀ hlo_pos]
    have hm := mul_le_mul_of_nonneg_left hexp_ub (le_of_lt hlo_pos)
    linarith
  rw [← Real.log_div (ne_of_gt hhi_pos) (ne_of_gt hlo_pos), ← Real.log_exp (1 / (n : ℝ))]
  exact Real.log_le_log (Real.exp_pos _) hexp_le_div

lemma log_mid_le_inv_nat_add {n : ℕ} (hn : 4 ≤ n) :
    Real.log ((n : ℝ) + 1 / 2) - Real.log ((n : ℝ) - 1 / 2) ≤
      1 / (n : ℝ) + (1 / 16 : ℝ) * (1 / ((n : ℝ) - 1 / 2) ^ 2 - 1 / ((n : ℝ) + 1 / 2) ^ 2) := by
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlo_pos : (0 : ℝ) < (n : ℝ) - 1 / 2 := by linarith
  have hhi_pos : (0 : ℝ) < (n : ℝ) + 1 / 2 := by linarith
  set d_term : ℝ := (1 / 16 : ℝ) * (1 / ((n : ℝ) - 1 / 2) ^ 2 - 1 / ((n : ℝ) + 1 / 2) ^ 2)
  have hd_pos : 0 < d_term := by
    dsimp only [d_term]
    have hsq_lt : ((n : ℝ) - 1 / 2) ^ 2 < ((n : ℝ) + 1 / 2) ^ 2 := by nlinarith
    have hdiv_gt : 1 / ((n : ℝ) + 1 / 2) ^ 2 < 1 / ((n : ℝ) - 1 / 2) ^ 2 :=
      one_div_lt_one_div_of_lt (by positivity) hsq_lt
    linarith
  set x : ℝ := 1 / (n : ℝ) + d_term
  have hx_ge : 1 / (n : ℝ) ≤ x := by dsimp only [x]; linarith
  have hexp_ge : 1 + x + (1 / (n : ℝ)) ^ 2 / 2 + (1 / (n : ℝ)) ^ 3 / 6 ≤ Real.exp x := by
    have h4 := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ x) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h4
    have hx2 : (1 / (n : ℝ)) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hx_ge 2
    have hx3 : (1 / (n : ℝ)) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by positivity) hx_ge 3
    linarith
  have hrat : ((n : ℝ) + 1 / 2) / ((n : ℝ) - 1 / 2) ≤
      1 + x + (1 / (n : ℝ)) ^ 2 / 2 + (1 / (n : ℝ)) ^ 3 / 6 := by
    rw [div_le_iff₀ hlo_pos]
    set t : ℝ := (n : ℝ) - 4
    have ht_nn : 0 ≤ t := by dsimp only [t]; linarith
    have h2m1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
    have h2p1_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by linarith
    have hid : ((1 + x + (1 / (n : ℝ)) ^ 2 / 2 + (1 / (n : ℝ)) ^ 3 / 6) * ((n : ℝ) - 1 / 2) -
        ((n : ℝ) + 1 / 2)) * (12 * (n : ℝ) ^ 3 * (2 * (n : ℝ) - 1) ^ 2 * (2 * (n : ℝ) + 1) ^ 2) =
        1659 + 3519 * t + 2536 * t ^ 2 + 840 * t ^ 3 + 132 * t ^ 4 + 8 * t ^ 5 := by
      dsimp only [x, d_term, t]
      have hsub : (n : ℝ) - 1 / 2 = (2 * (n : ℝ) - 1) / 2 := by ring
      have hadd : (n : ℝ) + 1 / 2 = (2 * (n : ℝ) + 1) / 2 := by ring
      rw [hsub, hadd]
      have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      have ha_ne : 2 * (n : ℝ) - 1 ≠ 0 := ne_of_gt h2m1_pos
      have hb_ne : 2 * (n : ℝ) + 1 ≠ 0 := ne_of_gt h2p1_pos
      generalize hA : 2 * (n : ℝ) - 1 = A at ha_ne ⊢
      generalize hB : 2 * (n : ℝ) + 1 = B at hb_ne ⊢
      field_simp [hn_ne, ha_ne, hb_ne]
      rw [← hA, ← hB]
      ring
    have hden_pos : 0 < 12 * (n : ℝ) ^ 3 * (2 * (n : ℝ) - 1) ^ 2 * (2 * (n : ℝ) + 1) ^ 2 := by
      positivity
    have hnum_nn : 0 ≤ ((1 + x + (1 / (n : ℝ)) ^ 2 / 2 + (1 / (n : ℝ)) ^ 3 / 6) *
        ((n : ℝ) - 1 / 2) - ((n : ℝ) + 1 / 2)) *
        (12 * (n : ℝ) ^ 3 * (2 * (n : ℝ) - 1) ^ 2 * (2 * (n : ℝ) + 1) ^ 2) := by
      rw [hid]; positivity
    have hdiff_nn : 0 ≤ (1 + x + (1 / (n : ℝ)) ^ 2 / 2 + (1 / (n : ℝ)) ^ 3 / 6) *
        ((n : ℝ) - 1 / 2) - ((n : ℝ) + 1 / 2) :=
      nonneg_of_mul_nonneg_left hnum_nn hden_pos
    linarith
  rw [← Real.log_div (ne_of_gt hhi_pos) (ne_of_gt hlo_pos), ← Real.log_exp x]
  exact Real.log_le_log (div_pos hhi_pos hlo_pos) (le_trans hrat hexp_ge)

lemma harmSum_bounds_of_ge_three {Y : ℕ} (hY : 3 ≤ Y) :
    (11 / 6 : ℝ) + Real.log (((Y : ℝ) + 1 / 2) / (7 / 2)) - 1 / 196 ≤ harmSum Y ∧
      harmSum Y ≤ (11 / 6 : ℝ) + Real.log (((Y : ℝ) + 1 / 2) / (7 / 2)) := by
  suffices hstrong : ∀ k : ℕ,
      (11 / 6 : ℝ) + Real.log ((((3 + k : ℕ) : ℝ) + 1 / 2) / (7 / 2)) -
          (1 / 16 : ℝ) * (1 / (7 / 2 : ℝ) ^ 2 - 1 / ((((3 + k : ℕ) : ℝ) + 1 / 2)) ^ 2) ≤
        harmSum (3 + k) ∧
      harmSum (3 + k) ≤ (11 / 6 : ℝ) + Real.log ((((3 + k : ℕ) : ℝ) + 1 / 2) / (7 / 2)) by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hY
    obtain ⟨hlo, hhi⟩ := hstrong k
    refine ⟨?_, hhi⟩
    have hpos_sq : (0 : ℝ) ≤ (1 / 16 : ℝ) * (1 / ((((3 + k : ℕ) : ℝ) + 1 / 2)) ^ 2) := by
      positivity
    have h196 : (1 / 16 : ℝ) * (1 / (7 / 2 : ℝ) ^ 2) = 1 / 196 := by norm_num
    linarith
  intro k
  induction k with
  | zero =>
      have h3 : harmSum 3 = 11 / 6 := by
        unfold harmSum
        have hset : Finset.Icc 1 3 = {1, 2, 3} := by decide
        rw [hset]; norm_num
      simp only [Nat.add_zero, h3]
      have hdiv1 : (((3 : ℕ) : ℝ) + 1 / 2) / (7 / 2 : ℝ) = 1 := by push_cast; norm_num
      have hsub0 : 1 / (7 / 2 : ℝ) ^ 2 - 1 / (((3 : ℕ) : ℝ) + 1 / 2) ^ 2 = 0 := by
        push_cast; norm_num
      rw [hdiv1, Real.log_one, hsub0]
      constructor <;> norm_num
  | succ m ihm =>
      have hstep : harmSum (3 + (m + 1)) = harmSum (3 + m) + 1 / (((3 + (m + 1) : ℕ) : ℝ)) := by
        unfold harmSum
        have hIcc : Finset.Icc 1 (3 + (m + 1)) = insert (3 + (m + 1)) (Finset.Icc 1 (3 + m)) := by
          ext x; simp [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : (3 + (m + 1)) ∉ Finset.Icc 1 (3 + m) := by simp [Finset.mem_Icc]
        rw [hIcc, Finset.sum_insert hnot, add_comm]
      set n := 3 + (m + 1)
      have hn4 : 4 ≤ n := by omega
      have hn1 : 1 ≤ n := by omega
      have h_ub := inv_nat_le_log_mid hn1
      have h_lb := log_mid_le_inv_nat_add hn4
      have h_eq_prev : (n : ℝ) - 1 / 2 = ((3 + m : ℕ) : ℝ) + 1 / 2 := by
        dsimp only [n]; push_cast; ring
      have hlog_split : Real.log (((n : ℝ) + 1 / 2) / (7 / 2)) =
          Real.log ((((3 + m : ℕ) : ℝ) + 1 / 2) / (7 / 2)) +
            (Real.log ((n : ℝ) + 1 / 2) - Real.log ((n : ℝ) - 1 / 2)) := by
        have h1 : (0 : ℝ) < ((3 + m : ℕ) : ℝ) + 1 / 2 := by positivity
        have h2 : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
        rw [Real.log_div (ne_of_gt h2) (by norm_num), Real.log_div (ne_of_gt h1) (by norm_num),
          h_eq_prev]
        ring
      rw [hstep]
      change _ ≤ harmSum (3 + m) + 1 / (n : ℝ) ∧ harmSum (3 + m) + 1 / (n : ℝ) ≤ _
      constructor
      · rw [h_eq_prev] at h_lb
        rw [hlog_split, h_eq_prev]
        linarith [ihm.1, h_lb]
      · rw [hlog_split]
        linarith [ihm.2, h_ub]

/-! #### 3B. Five-Decimal Certified Bounds on `log 2, log 3, log 5, log 7, log 11, log (12 / 5)` -/

lemma log_bounds_helper_ub {X : ℝ} (hX : 0 < X) (k : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (h : X ≤ (27182818283 / 10000000000 : ℝ) ^ k *
      (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 + r ^ 6 / 720 +
        r ^ 7 / 5040 + r ^ 8 / 40320 + r ^ 9 / 362880 + r ^ 10 / 3628800 + r ^ 11 / 39916800)) :
    Real.log X ≤ (k : ℝ) + r := by
  have he1 : (27182818283 / 10000000000 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have hek : (27182818283 / 10000000000 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
    rw [show (k : ℝ) = (k : ℝ) * 1 by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) he1 k
  have her := WheelSmallY.exp_ge_taylor hr
  have hX_exp : X ≤ Real.exp ((k : ℝ) + r) := by
    rw [Real.exp_add]
    exact le_trans h (mul_le_mul hek her (by positivity) (le_of_lt (Real.exp_pos _)))
  rw [← Real.log_exp ((k : ℝ) + r)]
  exact Real.log_le_log hX hX_exp

lemma log_bounds_helper_lb {X : ℝ} (hX : 0 < X) (k : ℕ) {r : ℝ} (hr : r ≤ 1)
    (h : (27182818286 / 10000000000 : ℝ) ^ (k + 1) ≤ X *
      (1 + (1 - r) + (1 - r) ^ 2 / 2 + (1 - r) ^ 3 / 6 + (1 - r) ^ 4 / 24 +
        (1 - r) ^ 5 / 120 + (1 - r) ^ 6 / 720 + (1 - r) ^ 7 / 5040 + (1 - r) ^ 8 / 40320 +
        (1 - r) ^ 9 / 362880 + (1 - r) ^ 10 / 3628800 + (1 - r) ^ 11 / 39916800)) :
    (k : ℝ) + r ≤ Real.log X := by
  have he1 : Real.exp 1 ≤ (27182818286 / 10000000000 : ℝ) := by
    have := Real.exp_one_lt_d9; linarith
  have hek : Real.exp (((k + 1 : ℕ) : ℝ)) ≤ (27182818286 / 10000000000 : ℝ) ^ (k + 1) := by
    rw [show ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * 1 by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) he1 (k + 1)
  have h1r : 0 ≤ 1 - r := by linarith
  have her := WheelSmallY.exp_ge_taylor h1r
  have hexp_mul : Real.exp ((k : ℝ) + r) * Real.exp (1 - r) = Real.exp (((k + 1 : ℕ) : ℝ)) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have hexp_le_X : Real.exp ((k : ℝ) + r) ≤ X := by
    have hpos_er : 0 < Real.exp (1 - r) := Real.exp_pos _
    rw [← mul_le_mul_iff_of_pos_right hpos_er, hexp_mul]
    refine le_trans hek (le_trans h ?_)
    exact mul_le_mul_of_nonneg_left her (le_of_lt hX)
  rw [← Real.log_exp ((k : ℝ) + r)]
  exact Real.log_le_log (Real.exp_pos _) hexp_le_X

lemma log_two_bounds : (69314 / 100000 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (69315 / 100000 : ℝ) := by
  constructor
  · simpa using log_bounds_helper_lb (X := 2) (by norm_num) 0 (r := 69314 / 100000)
      (by norm_num) (by norm_num)
  · simpa using log_bounds_helper_ub (X := 2) (by norm_num) 0 (r := 69315 / 100000)
      (by norm_num) (by norm_num)

lemma log_three_lb : (109861 / 100000 : ℝ) ≤ Real.log 3 := by
  have h := log_bounds_helper_lb (X := 3) (by norm_num) 1 (r := 9861 / 100000)
    (by norm_num) (by norm_num)
  linarith

lemma log_five_lb : (160943 / 100000 : ℝ) ≤ Real.log 5 := by
  have h := log_bounds_helper_lb (X := 5) (by norm_num) 1 (r := 60943 / 100000)
    (by norm_num) (by norm_num)
  linarith

lemma log_seven_ub : Real.log 7 ≤ (194592 / 100000 : ℝ) := by
  have h := log_bounds_helper_ub (X := 7) (by norm_num) 1 (r := 94592 / 100000)
    (by norm_num) (by norm_num)
  linarith

lemma log_eleven_bounds :
    (239789 / 100000 : ℝ) ≤ Real.log 11 ∧ Real.log 11 ≤ (239790 / 100000 : ℝ) := by
  constructor
  · have h := log_bounds_helper_lb (X := 11) (by norm_num) 2 (r := 39789 / 100000)
      (by norm_num) (by norm_num)
    linarith
  · have h := log_bounds_helper_ub (X := 11) (by norm_num) 2 (r := 39790 / 100000)
      (by norm_num) (by norm_num)
    linarith

lemma log_twelve_fifths_ub : Real.log (12 / 5 : ℝ) ≤ (87547 / 100000 : ℝ) := by
  simpa using log_bounds_helper_ub (X := 12 / 5) (by norm_num) 0 (r := 87547 / 100000)
    (by norm_num) (by norm_num)

/-! #### 3C. Universal Bound `log(q + 1) + 1151 / 1000 ≤ S(q)` for All `q ≥ 10` -/

lemma log_one_sub_ge {t : ℝ} (ht0 : 0 ≤ t) (ht12 : t ≤ 1 / 12) :
    -(12 / 11 : ℝ) * t ≤ Real.log (1 - t) := by
  have h1t_pos : 0 < 1 - t := by linarith
  have hrat : 1 / (1 - t) ≤ 1 + (12 / 11 : ℝ) * t := by
    rw [div_le_iff₀ h1t_pos]
    nlinarith
  have hexp : 1 + (12 / 11 : ℝ) * t ≤ Real.exp ((12 / 11 : ℝ) * t) := by
    have := Real.add_one_le_exp ((12 / 11 : ℝ) * t)
    linarith
  have hle : 1 / (1 - t) ≤ Real.exp ((12 / 11 : ℝ) * t) := le_trans hrat hexp
  have hlog := Real.log_le_log (by positivity) hle
  rw [one_div, Real.log_inv, Real.log_exp] at hlog
  linarith

lemma log_one_add_le {t : ℝ} (ht : -1 < t) : Real.log (1 + t) ≤ t := by
  have h1t : 0 < 1 + t := by linarith
  conv_rhs => rw [← Real.log_exp t]
  apply Real.log_le_log h1t
  have := Real.add_one_le_exp t
  linarith

lemma harm_pos_term_lb {q m : ℕ} (hm_pos : 1 ≤ m) (hm_le : m ≤ 900) (hq : 5400 ≤ q) :
    (11 / 6 : ℝ) - Real.log (7 / 2 : ℝ) + Real.log (q : ℝ) - Real.log (m : ℝ) -
        (12 / 11 : ℝ) * ((m : ℝ) / (2 * (q : ℝ))) - 1 / 196 ≤
      harmSum (q / m) := by
  have hY3 : 3 ≤ q / m := by
    rw [Nat.le_div_iff_mul_le hm_pos]
    omega
  have hlo := (harmSum_bounds_of_ge_three hY3).1
  have hm_r_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hq_r_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  -- Show (q : ℝ) / m - 1 / 2 ≤ (q / m : ℝ) + 1 / 2
  have hdiv_gt : (q : ℝ) / (m : ℝ) - 1 < ((q / m : ℕ) : ℝ) := by
    have hlt : q < (q / m + 1) * m := by
      have := Nat.lt_mul_div_succ q hm_pos
      linarith [mul_comm m (q / m + 1)]
    have hlt_r : (q : ℝ) < (((q / m : ℕ) : ℝ) + 1) * (m : ℝ) := by exact_mod_cast hlt
    rw [div_sub_one (ne_of_gt hm_r_pos), div_lt_iff₀ hm_r_pos]
    linarith
  have ht_le : (m : ℝ) / (2 * (q : ℝ)) ≤ 1 / 12 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hm900 : (m : ℝ) ≤ 900 := by exact_mod_cast hm_le
    have hq5400 : (5400 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hqm_sub_pos : 0 < (q : ℝ) / (m : ℝ) - 1 / 2 := by
    have : (6 : ℝ) ≤ (q : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_r_pos]
      have hm900 : (m : ℝ) ≤ 900 := by exact_mod_cast hm_le
      have hq5400 : (5400 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    linarith
  have hlog_ge : Real.log ((q : ℝ) / (m : ℝ) - 1 / 2) ≤ Real.log (((q / m : ℕ) : ℝ) + 1 / 2) :=
    Real.log_le_log hqm_sub_pos (by linarith)
  have hfac : (q : ℝ) / (m : ℝ) - 1 / 2 = ((q : ℝ) / (m : ℝ)) * (1 - (m : ℝ) / (2 * (q : ℝ))) := by
    field_simp [ne_of_gt hm_r_pos, ne_of_gt hq_r_pos]
  have h1t_pos : 0 < 1 - (m : ℝ) / (2 * (q : ℝ)) := by linarith
  have hlog_fac : Real.log ((q : ℝ) / (m : ℝ) - 1 / 2) =
      Real.log (q : ℝ) - Real.log (m : ℝ) + Real.log (1 - (m : ℝ) / (2 * (q : ℝ))) := by
    rw [hfac, Real.log_mul (ne_of_gt (div_pos hq_r_pos hm_r_pos)) (ne_of_gt h1t_pos),
      Real.log_div (ne_of_gt hq_r_pos) (ne_of_gt hm_r_pos)]
  have hlog1 := log_one_sub_ge (by positivity) ht_le
  have hlog_div72 : Real.log ((((q / m : ℕ) : ℝ) + 1 / 2) / (7 / 2)) =
      Real.log (((q / m : ℕ) : ℝ) + 1 / 2) - Real.log (7 / 2 : ℝ) :=
    Real.log_div (ne_of_gt (by positivity)) (by norm_num)
  linarith

lemma harm_neg_term_ub {q m : ℕ} (hm_pos : 1 ≤ m) (hm_le : m ≤ 900) (hq : 5400 ≤ q) :
    harmSum (q / m) ≤
      (11 / 6 : ℝ) - Real.log (7 / 2 : ℝ) + Real.log (q : ℝ) - Real.log (m : ℝ) +
        (m : ℝ) / (2 * (q : ℝ)) := by
  have hY3 : 3 ≤ q / m := by
    rw [Nat.le_div_iff_mul_le hm_pos]; omega
  have hhi := (harmSum_bounds_of_ge_three hY3).2
  have hm_r_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hq_r_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hdiv_le : ((q / m : ℕ) : ℝ) ≤ (q : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hm_r_pos]
    have := Nat.div_mul_le_self q m
    exact_mod_cast this
  have hlog_le : Real.log (((q / m : ℕ) : ℝ) + 1 / 2) ≤ Real.log ((q : ℝ) / (m : ℝ) + 1 / 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have hfac : (q : ℝ) / (m : ℝ) + 1 / 2 = ((q : ℝ) / (m : ℝ)) * (1 + (m : ℝ) / (2 * (q : ℝ))) := by
    field_simp [ne_of_gt hm_r_pos, ne_of_gt hq_r_pos]
  have hlog_fac : Real.log ((q : ℝ) / (m : ℝ) + 1 / 2) =
      Real.log (q : ℝ) - Real.log (m : ℝ) + Real.log (1 + (m : ℝ) / (2 * (q : ℝ))) := by
    rw [hfac, Real.log_mul (ne_of_gt (div_pos hq_r_pos hm_r_pos)) (ne_of_gt (by positivity)),
      Real.log_div (ne_of_gt hq_r_pos) (ne_of_gt hm_r_pos)]
  have hlog1 := log_one_add_le (t := (m : ℝ) / (2 * (q : ℝ))) (lt_trans (b := 0) (by norm_num) (by positivity))
  have hlog_div72 : Real.log ((((q / m : ℕ) : ℝ) + 1 / 2) / (7 / 2)) =
      Real.log (((q / m : ℕ) : ℝ) + 1 / 2) - Real.log (7 / 2 : ℝ) :=
    Real.log_div (ne_of_gt (by positivity)) (by norm_num)
  linarith

theorem s_totient_ge_of_ge_5400 {q : ℕ} (hq : 5400 ≤ q) :
    Real.log ((q : ℝ) + 1) + 1151 / 1000 ≤
      ∑ j ∈ (Finset.Icc 1 q).filter Squarefree, (1 / (Nat.totient j : ℝ)) := by
  refine le_trans ?_ (s_totient_ge_sum_divs30 q)
  have hexpand : ∀ f : ℕ → ℝ,
      (∑ d ∈ divs30, f d) = f 1 + f 2 + f 3 + f 5 + f 6 + f 10 + f 15 + f 30 := by
    intro f
    unfold divs30
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 5, 6, 10, 15, 30} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 5, 6, 10, 15, 30} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({5, 6, 10, 15, 30} : Finset ℕ)),
      Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6, 10, 15, 30} : Finset ℕ)),
      Finset.sum_insert (by decide : (6 : ℕ) ∉ ({10, 15, 30} : Finset ℕ)),
      Finset.sum_insert (by decide : (10 : ℕ) ∉ ({15, 30} : Finset ℕ)),
      Finset.sum_insert (by decide : (15 : ℕ) ∉ ({30} : Finset ℕ)),
      Finset.sum_singleton]
    ring
  rw [hexpand]
  have hphi1 : (Nat.totient 1 : ℝ) = 1 := by norm_num [show Nat.totient 1 = 1 by decide]
  have hphi2 : (Nat.totient 2 : ℝ) = 1 := by norm_num [show Nat.totient 2 = 1 by decide]
  have hphi3 : (Nat.totient 3 : ℝ) = 2 := by norm_num [show Nat.totient 3 = 2 by decide]
  have hphi5 : (Nat.totient 5 : ℝ) = 4 := by norm_num [show Nat.totient 5 = 4 by decide]
  have hphi6 : (Nat.totient 6 : ℝ) = 2 := by norm_num [show Nat.totient 6 = 2 by decide]
  have hphi10 : (Nat.totient 10 : ℝ) = 4 := by norm_num [show Nat.totient 10 = 4 by decide]
  have hphi15 : (Nat.totient 15 : ℝ) = 8 := by norm_num [show Nat.totient 15 = 8 by decide]
  have hphi30 : (Nat.totient 30 : ℝ) = 8 := by norm_num [show Nat.totient 30 = 8 by decide]
  rw [hphi1, hphi2, hphi3, hphi5, hphi6, hphi10, hphi15, hphi30]
  have h_tight : ∀ d : ℕ, 1 ≤ d → d ≤ 30 →
      (4 / 15 : ℝ) * ((11 / 6 : ℝ) - Real.log (7 / 2 : ℝ) + Real.log (q : ℝ) - Real.log (d : ℝ)) +
        ((4 / 15 : ℝ) * (1 * Real.log 2 + (1 / 2 : ℝ) * Real.log 3 + (1 / 4 : ℝ) * Real.log 5) -
          (4 / 3 : ℝ) * (1 / 196 : ℝ) -
          (d : ℝ) * (1 / (q : ℝ)) * ((12 / 11 : ℝ) * 2 + 2)) ≤
        ∑ n ∈ (Finset.Icc 1 (q / d)).filter (Nat.Coprime · 30), (1 / (n : ℝ)) := by
    intro d hd1 hd30
    rw [h_cop30_eq_ie (q / d)]
    simp only [Nat.div_div_eq_div_mul]
    have hp1 := harm_pos_term_lb (m := d * 1) (by omega) (by omega) hq
    have hp6 := harm_pos_term_lb (m := d * 6) (by omega) (by omega) hq
    have hp10 := harm_pos_term_lb (m := d * 10) (by omega) (by omega) hq
    have hp15 := harm_pos_term_lb (m := d * 15) (by omega) (by omega) hq
    have hn2 := harm_neg_term_ub (m := d * 2) (by omega) (by omega) hq
    have hn3 := harm_neg_term_ub (m := d * 3) (by omega) (by omega) hq
    have hn5 := harm_neg_term_ub (m := d * 5) (by omega) (by omega) hq
    have hn30 := harm_neg_term_ub (m := d * 30) (by omega) (by omega) hq
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have hl1 : Real.log (((d * 1 : ℕ) : ℝ)) = Real.log (d : ℝ) := by simp
    have hl2 : Real.log (((d * 2 : ℕ) : ℝ)) = Real.log (d : ℝ) + Real.log 2 := by
      push_cast; exact Real.log_mul hd_ne (by norm_num)
    have hl3 : Real.log (((d * 3 : ℕ) : ℝ)) = Real.log (d : ℝ) + Real.log 3 := by
      push_cast; exact Real.log_mul hd_ne (by norm_num)
    have hl5 : Real.log (((d * 5 : ℕ) : ℝ)) = Real.log (d : ℝ) + Real.log 5 := by
      push_cast; exact Real.log_mul hd_ne (by norm_num)
    have hl6 : Real.log (((d * 6 : ℕ) : ℝ)) = Real.log (d : ℝ) + Real.log 2 + Real.log 3 := by
      have h6 : ((d * 6 : ℕ) : ℝ) = (d : ℝ) * 2 * 3 := by push_cast; ring
      rw [h6, Real.log_mul (mul_ne_zero hd_ne (by norm_num)) (by norm_num),
        Real.log_mul hd_ne (by norm_num)]
    have hl10 : Real.log (((d * 10 : ℕ) : ℝ)) = Real.log (d : ℝ) + Real.log 2 + Real.log 5 := by
      have h10 : ((d * 10 : ℕ) : ℝ) = (d : ℝ) * 2 * 5 := by push_cast; ring
      rw [h10, Real.log_mul (mul_ne_zero hd_ne (by norm_num)) (by norm_num),
        Real.log_mul hd_ne (by norm_num)]
    have hl15 : Real.log (((d * 15 : ℕ) : ℝ)) = Real.log (d : ℝ) + Real.log 3 + Real.log 5 := by
      have h15 : ((d * 15 : ℕ) : ℝ) = (d : ℝ) * 3 * 5 := by push_cast; ring
      rw [h15, Real.log_mul (mul_ne_zero hd_ne (by norm_num)) (by norm_num),
        Real.log_mul hd_ne (by norm_num)]
    have hl30 : Real.log (((d * 30 : ℕ) : ℝ)) =
        Real.log (d : ℝ) + Real.log 2 + Real.log 3 + Real.log 5 := by
      have h30 : ((d * 30 : ℕ) : ℝ) = (d : ℝ) * 2 * 3 * 5 := by push_cast; ring
      rw [h30, Real.log_mul (mul_ne_zero (mul_ne_zero hd_ne (by norm_num)) (by norm_num)) (by norm_num),
        Real.log_mul (mul_ne_zero hd_ne (by norm_num)) (by norm_num),
        Real.log_mul hd_ne (by norm_num)]
    rw [hl1, Nat.mul_one] at hp1
    rw [hl6] at hp6; rw [hl10] at hp10; rw [hl15] at hp15
    rw [hl2] at hn2; rw [hl3] at hn3; rw [hl5] at hn5; rw [hl30] at hn30
    push_cast at hp1 hp6 hp10 hp15 hn2 hn3 hn5 hn30
    have hnorm : ∀ a : ℝ, a / (2 * (q : ℝ)) = (a / 2) * (1 / (q : ℝ)) := fun a => by ring
    rw [hnorm] at hp1 hp6 hp10 hp15 hn2 hn3 hn5 hn30
    linarith
  have hd1 := h_tight 1 (by norm_num) (by norm_num)
  have hd2 := h_tight 2 (by norm_num) (by norm_num)
  have hd3 := h_tight 3 (by norm_num) (by norm_num)
  have hd5 := h_tight 5 (by norm_num) (by norm_num)
  have hd6 := h_tight 6 (by norm_num) (by norm_num)
  have hd10 := h_tight 10 (by norm_num) (by norm_num)
  have hd15 := h_tight 15 (by norm_num) (by norm_num)
  have hd30 := h_tight 30 (by norm_num) (by norm_num)
  have hlog6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlog10 : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlog15 : Real.log (15 : ℝ) = Real.log 3 + Real.log 5 := by
    rw [show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlog30 : Real.log (30 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have hlog72 : Real.log (7 / 2 : ℝ) = Real.log 7 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  simp only [Nat.cast_one, Real.log_one] at hd1
  push_cast at hd2 hd3 hd5 hd6 hd10 hd15 hd30
  rw [hlog6] at hd6; rw [hlog10] at hd10; rw [hlog15] at hd15; rw [hlog30] at hd30
  rw [hlog72] at hd1 hd2 hd3 hd5 hd6 hd10 hd15 hd30
  have hq5400 : (5400 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_inv : 1 / (q : ℝ) ≤ 1 / 5400 :=
    one_div_le_one_div_of_le (by norm_num) hq5400
  have hlog_q1 : Real.log ((q : ℝ) + 1) ≤ Real.log (q : ℝ) + 1 / 5400 := by
    have hfac : (q : ℝ) + 1 = (q : ℝ) * (1 + 1 / (q : ℝ)) := by
      field_simp [ne_of_gt (by linarith : (0 : ℝ) < (q : ℝ))]
    rw [hfac, Real.log_mul (ne_of_gt (by linarith)) (ne_of_gt (by positivity))]
    have h1 := log_one_add_le (t := 1 / (q : ℝ)) (lt_trans (b := 0) (by norm_num) (by positivity))
    linarith
  obtain ⟨hl2_lo, _⟩ := log_two_bounds
  have hl3_lo := log_three_lb
  have hl5_lo := log_five_lb
  have hl7_hi := log_seven_ub
  linarith

theorem s_totient_ge_universal {q : ℕ} (hq : 10 ≤ q) :
    Real.log ((q : ℝ) + 1) + 1151 / 1000 ≤
      ∑ j ∈ (Finset.Icc 1 q).filter Squarefree, (1 / (Nat.totient j : ℝ)) := by
  by_cases h5400 : q ≤ 5400
  · have h := CertTable.s_totient_ge_on_10_5400 hq h5400
    linarith
  · exact s_totient_ge_of_ge_5400 (by omega)

/-! ### 4. Discrete Abel Summation, Concave-Log Telescoping, and `y > 250000` -/

/-- Discrete Abel comparison: if `∑_{j=1}^q a_j ≥ L(q)` for all `1 ≤ q ≤ Q`, `L(0) = 0`, and
`f(q) ≥ f(q + 1) ≥ 0`, then `∑_{q=1}^Q a_q f(q) ≥ ∑_{q=1}^Q (L(q) - L(q - 1)) f(q)`. -/
lemma abel_lower_bound (a L f : ℕ → ℝ) (hL0 : L 0 = 0) : ∀ (Q : ℕ),
    (∀ q, 1 ≤ q → q ≤ Q → L q ≤ ∑ j ∈ Finset.Icc 1 q, a j) →
    (∀ q, 1 ≤ q → q < Q → f (q + 1) ≤ f q) →
    (∀ q, 1 ≤ q → q ≤ Q → 0 ≤ f q) →
    (∑ q ∈ Finset.Icc 1 Q, (L q - L (q - 1)) * f q) ≤
      ∑ q ∈ Finset.Icc 1 Q, a q * f q := by
  let S : ℕ → ℝ := fun q => ∑ j ∈ Finset.Icc 1 q, a j
  have hS0 : S 0 = 0 := by
    dsimp only [S]
    have : Finset.Icc 1 0 = ∅ := by decide
    rw [this, Finset.sum_empty]
  have htele : ∀ (g : ℕ → ℝ), g 0 = 0 → ∀ (Q : ℕ), 1 ≤ Q →
      (∑ q ∈ Finset.Icc 1 Q, (g q - g (q - 1)) * f q) =
        g Q * f Q + ∑ q ∈ Finset.Icc 1 (Q - 1), g q * (f q - f (q + 1)) := by
    intro g hg0 Q hQ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hQ
    clear hQ
    induction m with
    | zero =>
        simp only [Nat.add_zero, Nat.sub_self]
        have h1 : Finset.Icc 1 1 = {1} := by decide
        have h0 : Finset.Icc 1 0 = ∅ := by decide
        rw [h1, h0, Finset.sum_singleton, Finset.sum_empty, hg0]
        ring
    | succ k ih =>
        have h1k : 1 + (k + 1) - 1 = 1 + k := by omega
        have h1prev : 1 + k - 1 = k := by omega
        have hIcc1 : Finset.Icc 1 (1 + (k + 1)) = insert (1 + (k + 1)) (Finset.Icc 1 (1 + k)) := by
          ext x; simp [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot1 : (1 + (k + 1)) ∉ Finset.Icc 1 (1 + k) := by simp [Finset.mem_Icc]
        have hIcc2 : Finset.Icc 1 (1 + k) = insert (1 + k) (Finset.Icc 1 k) := by
          ext x; simp [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot2 : (1 + k) ∉ Finset.Icc 1 k := by simp [Finset.mem_Icc]
        have hassoc : (1 + k) + 1 = 1 + (k + 1) := by omega
        rw [hIcc1, Finset.sum_insert hnot1, ih, h1prev, h1k, hIcc2, Finset.sum_insert hnot2, hassoc]
        ring
  intro Q hSL hf_dec hf_nn
  rcases Nat.eq_zero_or_pos Q with rfl | hQ_pos
  · simp
  · have hS_step : ∀ q, 1 ≤ q → a q = S q - S (q - 1) := by
      intro q hq1
      dsimp only [S]
      have hIcc : Finset.Icc 1 q = insert q (Finset.Icc 1 (q - 1)) := by
        ext x; simp [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : q ∉ Finset.Icc 1 (q - 1) := by simp [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnot]; ring
    have ha_sum : (∑ q ∈ Finset.Icc 1 Q, a q * f q) =
        ∑ q ∈ Finset.Icc 1 Q, (S q - S (q - 1)) * f q := by
      apply Finset.sum_congr rfl; intro q hq
      rw [hS_step q (Finset.mem_Icc.mp hq).1]
    rw [ha_sum, htele L hL0 Q hQ_pos, htele S hS0 Q hQ_pos]
    have h1 : L Q * f Q ≤ S Q * f Q :=
      mul_le_mul_of_nonneg_right (hSL Q hQ_pos (le_refl Q)) (hf_nn Q hQ_pos (le_refl Q))
    have h2 : (∑ q ∈ Finset.Icc 1 (Q - 1), L q * (f q - f (q + 1))) ≤
        ∑ q ∈ Finset.Icc 1 (Q - 1), S q * (f q - f (q + 1)) := by
      apply Finset.sum_le_sum; intro q hq
      rw [Finset.mem_Icc] at hq
      exact mul_le_mul_of_nonneg_right (hSL q hq.1 (by omega))
        (sub_nonneg.mpr (hf_dec q hq.1 (by omega)))
    linarith

/-- Concavity of `Real.log` telescopes `(log(q + 1) - log q) / (B + C * q)` cleanly! -/
lemma concave_log_step {B C : ℝ} (hB : 0 < B) (hC : 0 < C) {q : ℕ} (hq : 1 ≤ q) :
    (1 / B) * (Real.log (((q + 1 : ℕ) : ℝ) / (B + C * ((q + 1 : ℕ) : ℝ))) -
        Real.log ((q : ℝ) / (B + C * (q : ℝ)))) ≤
      (Real.log (((q + 1 : ℕ) : ℝ)) - Real.log (q : ℝ)) / (B + C * (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq1_pos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
  set D0 := B + C * (q : ℝ)
  set D1 := B + C * ((q + 1 : ℕ) : ℝ)
  have hD0_pos : 0 < D0 := by dsimp only [D0]; positivity
  have hD1_pos : 0 < D1 := by dsimp only [D1]; positivity
  set β : ℝ := C * (q : ℝ) / D0
  have hβ_nn : 0 ≤ β := by dsimp only [β]; positivity
  have h1β_nn : 0 ≤ 1 - β := by
    have : 1 - β = B / D0 := by dsimp only [β, D0]; field_simp [ne_of_gt hD0_pos]; ring
    rw [this]; positivity
  have hconv := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1 : ℝ) ∈ Set.Ioi 0 by simp)
    (show 1 + 1 / (q : ℝ) ∈ Set.Ioi 0 by simp; positivity)
    h1β_nn hβ_nn (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hconv
  have hcomb : (1 - β) * 1 + β * (1 + 1 / (q : ℝ)) = D1 / D0 := by
    dsimp only [β, D0, D1]; push_cast
    field_simp [ne_of_gt hD0_pos, ne_of_gt hq_pos]; ring
  have h1q : 1 + 1 / (q : ℝ) = ((q + 1 : ℕ) : ℝ) / (q : ℝ) := by
    push_cast; field_simp [ne_of_gt hq_pos]
  rw [hcomb, h1q, Real.log_div (ne_of_gt hD1_pos) (ne_of_gt hD0_pos),
    Real.log_div (ne_of_gt hq1_pos) (ne_of_gt hq_pos)] at hconv
  -- Subtract both sides from log(q + 1) - log(q):
  have hdiff : Real.log (((q + 1 : ℕ) : ℝ) / D1) - Real.log ((q : ℝ) / D0) ≤
      (1 - β) * (Real.log (((q + 1 : ℕ) : ℝ)) - Real.log (q : ℝ)) := by
    rw [Real.log_div (ne_of_gt hq1_pos) (ne_of_gt hD1_pos),
      Real.log_div (ne_of_gt hq_pos) (ne_of_gt hD0_pos)]
    linarith
  have h1β_eq : 1 - β = B / D0 := by dsimp only [β, D0]; field_simp [ne_of_gt hD0_pos]; ring
  rw [h1β_eq] at hdiff
  have hm := mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ 1 / B)
  have hR : (1 / B) * ((B / D0) * (Real.log (((q + 1 : ℕ) : ℝ)) - Real.log (q : ℝ))) =
      (Real.log (((q + 1 : ℕ) : ℝ)) - Real.log (q : ℝ)) / D0 := by
    field_simp [ne_of_gt hB, ne_of_gt hD0_pos]
  linarith

lemma log_one_add_ge_sub_sq {t : ℝ} (ht : 0 ≤ t) : t - t ^ 2 ≤ Real.log (1 + t) := by
  have h1t_pos : 0 < 1 + t := by linarith
  have hexp : 1 / (1 + t) ≤ Real.exp (-t / (1 + t)) := by
    have h1 : 1 / (1 + t) = -t / (1 + t) + 1 := by field_simp [ne_of_gt h1t_pos]; ring
    rw [h1]
    exact Real.add_one_le_exp (-t / (1 + t))
  have hlog := Real.log_le_log (by positivity) hexp
  rw [one_div, Real.log_inv, Real.log_exp] at hlog
  have hrat : t - t ^ 2 ≤ t / (1 + t) := by
    rw [le_div_iff₀ h1t_pos]
    have : t - (t - t ^ 2) * (1 + t) = t ^ 3 := by ring
    have : 0 ≤ t ^ 3 := by positivity
    linarith
  have : -t / (1 + t) = -(t / (1 + t)) := by ring
  linarith

lemma sum_concave_log_Icc {B C : ℝ} (hB : 0 < B) (hC : 0 < C) {Q : ℕ} (hQ : 10 ≤ Q) :
    (1 / B) * (Real.log (((Q + 1 : ℕ) : ℝ) / (B + C * ((Q + 1 : ℕ) : ℝ))) -
        Real.log ((11 : ℝ) / (B + C * 11))) ≤
      ∑ q ∈ Finset.Icc 11 Q,
        (Real.log (((q + 1 : ℕ) : ℝ)) - Real.log (q : ℝ)) / (B + C * (q : ℝ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hQ
  clear hQ
  induction k with
  | zero =>
      have hempty : Finset.Icc 11 10 = ∅ := by decide
      rw [hempty, Finset.sum_empty]
      push_cast; norm_num
  | succ m ihm =>
      have hIcc : Finset.Icc 11 (10 + (m + 1)) =
          insert (10 + (m + 1)) (Finset.Icc 11 (10 + m)) := by
        ext x; simp [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : (10 + (m + 1)) ∉ Finset.Icc 11 (10 + m) := by simp [Finset.mem_Icc]
      rw [hIcc, Finset.sum_insert hnot]
      have hstep := concave_log_step hB hC (q := (10 + m) + 1) (by omega)
      have hnat1 : 10 + (m + 1) = (10 + m) + 1 := by omega
      rw [hnat1]
      linarith

def abelProfile (q : ℕ) : ℝ :=
  if q = 0 then 0
  else if q = 1 then 1
  else if q = 2 then 2
  else if q ≤ 4 then 5 / 2
  else if q = 5 then 11 / 4
  else if q = 6 then 13 / 4
  else if q ≤ 9 then 41 / 12
  else Real.log ((q : ℝ) + 1) + 1151 / 1000

lemma abelProfile_le_s_small {q : ℕ} (hq1 : 1 ≤ q) (hq9 : q ≤ 9) :
    abelProfile q ≤ ∑ j ∈ (Finset.Icc 1 q).filter Squarefree, (1 / (Nat.totient j : ℝ)) := by
  have h1 : Squarefree 1 := sqfree_of_list [] rfl rfl
  have h2 : Squarefree 2 := sqfree_of_list [2] (by decide) (by decide)
  have h3 : Squarefree 3 := sqfree_of_list [3] (by decide) (by decide)
  have h5 : Squarefree 5 := sqfree_of_list [5] (by decide) (by decide)
  have h6 : Squarefree 6 := sqfree_of_list [2, 3] (by decide) (by decide)
  have h7 : Squarefree 7 := sqfree_of_list [7] (by decide) (by decide)
  have hp1 : (Nat.totient 1 : ℝ) = 1 := by norm_num [show Nat.totient 1 = 1 by decide]
  have hp2 : (Nat.totient 2 : ℝ) = 1 := by norm_num [show Nat.totient 2 = 1 by decide]
  have hp3 : (Nat.totient 3 : ℝ) = 2 := by norm_num [show Nat.totient 3 = 2 by decide]
  have hp5 : (Nat.totient 5 : ℝ) = 4 := by norm_num [show Nat.totient 5 = 4 by decide]
  have hp6 : (Nat.totient 6 : ℝ) = 2 := by norm_num [show Nat.totient 6 = 2 by decide]
  have hp7 : (Nat.totient 7 : ℝ) = 6 := by norm_num [show Nat.totient 7 = 6 by decide]
  have hmem : ∀ x : ℕ, 1 ≤ x → x ≤ q → Squarefree x → x ∈ (Finset.Icc 1 q).filter Squarefree :=
    fun x hx1 hxq hsq => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx1, hxq⟩, hsq⟩
  have hsub_sum : ∀ S : Finset ℕ, S ⊆ (Finset.Icc 1 q).filter Squarefree →
      (∑ j ∈ S, (1 / (Nat.totient j : ℝ))) ≤
        ∑ j ∈ (Finset.Icc 1 q).filter Squarefree, (1 / (Nat.totient j : ℝ)) :=
    fun S hS => Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => by positivity
  have hcases : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine le_trans ?_ (hsub_sum {1} ?_)
    · unfold abelProfile; norm_num [hp1]
    · intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; exact hmem 1 (by omega) (by omega) h1
  · refine le_trans ?_ (hsub_sum {1, 2} ?_)
    · unfold abelProfile; norm_num [hp1, hp2]
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hmem 1 (by omega) (by omega) h1
      · exact hmem 2 (by omega) (by omega) h2
  · refine le_trans ?_ (hsub_sum {1, 2, 3} ?_)
    · unfold abelProfile; norm_num [hp1, hp2, hp3]
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hmem 1 (by omega) (by omega) h1
      · exact hmem 2 (by omega) (by omega) h2
      · exact hmem 3 (by omega) (by omega) h3
  · refine le_trans ?_ (hsub_sum {1, 2, 3} ?_)
    · unfold abelProfile; norm_num [hp1, hp2, hp3]
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hmem 1 (by omega) (by omega) h1
      · exact hmem 2 (by omega) (by omega) h2
      · exact hmem 3 (by omega) (by omega) h3
  · refine le_trans ?_ (hsub_sum {1, 2, 3, 5} ?_)
    · unfold abelProfile; norm_num [hp1, hp2, hp3, hp5]
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hmem 1 (by omega) (by omega) h1
      · exact hmem 2 (by omega) (by omega) h2
      · exact hmem 3 (by omega) (by omega) h3
      · exact hmem 5 (by omega) (by omega) h5
  · refine le_trans ?_ (hsub_sum {1, 2, 3, 5, 6} ?_)
    · unfold abelProfile
      simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 5, 6} : Finset ℕ)),
        Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 5, 6} : Finset ℕ)),
        Finset.sum_insert (by decide : (3 : ℕ) ∉ ({5, 6} : Finset ℕ)),
        Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6} : Finset ℕ)), Finset.sum_singleton]
      norm_num [hp1, hp2, hp3, hp5, hp6]
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact hmem 1 (by omega) (by omega) h1
      · exact hmem 2 (by omega) (by omega) h2
      · exact hmem 3 (by omega) (by omega) h3
      · exact hmem 5 (by omega) (by omega) h5
      · exact hmem 6 (by omega) (by omega) h6
  · refine le_trans ?_ (hsub_sum {1, 2, 3, 5, 6, 7} ?_)
    · unfold abelProfile
      simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 5, 6, 7} : Finset ℕ)),
        Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 5, 6, 7} : Finset ℕ)),
        Finset.sum_insert (by decide : (3 : ℕ) ∉ ({5, 6, 7} : Finset ℕ)),
        Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6, 7} : Finset ℕ)),
        Finset.sum_insert (by decide : (6 : ℕ) ∉ ({7} : Finset ℕ)), Finset.sum_singleton]
      norm_num [hp1, hp2, hp3, hp5, hp6, hp7]
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hmem 1 (by omega) (by omega) h1
      · exact hmem 2 (by omega) (by omega) h2
      · exact hmem 3 (by omega) (by omega) h3
      · exact hmem 5 (by omega) (by omega) h5
      · exact hmem 6 (by omega) (by omega) h6
      · exact hmem 7 (by omega) (by omega) h7
  · refine le_trans ?_ (hsub_sum {1, 2, 3, 5, 6, 7} ?_)
    · unfold abelProfile
      simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 5, 6, 7} : Finset ℕ)),
        Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 5, 6, 7} : Finset ℕ)),
        Finset.sum_insert (by decide : (3 : ℕ) ∉ ({5, 6, 7} : Finset ℕ)),
        Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6, 7} : Finset ℕ)),
        Finset.sum_insert (by decide : (6 : ℕ) ∉ ({7} : Finset ℕ)), Finset.sum_singleton]
      norm_num [hp1, hp2, hp3, hp5, hp6, hp7]
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hmem 1 (by omega) (by omega) h1
      · exact hmem 2 (by omega) (by omega) h2
      · exact hmem 3 (by omega) (by omega) h3
      · exact hmem 5 (by omega) (by omega) h5
      · exact hmem 6 (by omega) (by omega) h6
      · exact hmem 7 (by omega) (by omega) h7
  · refine le_trans ?_ (hsub_sum {1, 2, 3, 5, 6, 7} ?_)
    · unfold abelProfile
      simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 5, 6, 7} : Finset ℕ)),
        Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 5, 6, 7} : Finset ℕ)),
        Finset.sum_insert (by decide : (3 : ℕ) ∉ ({5, 6, 7} : Finset ℕ)),
        Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6, 7} : Finset ℕ)),
        Finset.sum_insert (by decide : (6 : ℕ) ∉ ({7} : Finset ℕ)), Finset.sum_singleton]
      norm_num [hp1, hp2, hp3, hp5, hp6, hp7]
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hmem 1 (by omega) (by omega) h1
      · exact hmem 2 (by omega) (by omega) h2
      · exact hmem 3 (by omega) (by omega) h3
      · exact hmem 5 (by omega) (by omega) h5
      · exact hmem 6 (by omega) (by omega) h6
      · exact hmem 7 (by omega) (by omega) h7

lemma abelProfile_head10_eq (f : ℕ → ℝ) :
    (∑ q ∈ Finset.Icc 1 10, (abelProfile q - abelProfile (q - 1)) * f q) =
      1 * f 1 + 1 * f 2 + (1 / 2 : ℝ) * f 3 + (1 / 4 : ℝ) * f 5 +
        (1 / 2 : ℝ) * f 6 + (1 / 6 : ℝ) * f 7 +
        (Real.log 11 + 1151 / 1000 - 41 / 12) * f 10 := by
  have hset10 : Finset.Icc 1 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
  rw [hset10]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4, 5, 6, 7, 8, 9, 10} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5, 6, 7, 8, 9, 10} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5, 6, 7, 8, 9, 10} : Finset ℕ)),
    Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5, 6, 7, 8, 9, 10} : Finset ℕ)),
    Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6, 7, 8, 9, 10} : Finset ℕ)),
    Finset.sum_insert (by decide : (6 : ℕ) ∉ ({7, 8, 9, 10} : Finset ℕ)),
    Finset.sum_insert (by decide : (7 : ℕ) ∉ ({8, 9, 10} : Finset ℕ)),
    Finset.sum_insert (by decide : (8 : ℕ) ∉ ({9, 10} : Finset ℕ)),
    Finset.sum_insert (by decide : (9 : ℕ) ∉ ({10} : Finset ℕ)),
    Finset.sum_singleton]
  unfold abelProfile
  norm_num
  ring

lemma bfB_linear_lb {B : ℝ} (hB : 0 < B) (Q q : ℕ) :
    1 - (12 / 5 : ℝ) * (q : ℝ) * ((Q : ℝ) / B) ≤
      B * (1 / (B + (12 / 5 : ℝ) * (Q : ℝ) * (q : ℝ))) := by
  have hden_pos : 0 < B + (12 / 5 : ℝ) * (Q : ℝ) * (q : ℝ) := by positivity
  rw [show B * (1 / (B + (12 / 5 : ℝ) * (Q : ℝ) * (q : ℝ))) =
    B / (B + (12 / 5 : ℝ) * (Q : ℝ) * (q : ℝ)) by ring, le_div_iff₀ hden_pos]
  have hid : B - (1 - (12 / 5 : ℝ) * (q : ℝ) * ((Q : ℝ) / B)) *
      (B + (12 / 5 : ℝ) * (Q : ℝ) * (q : ℝ)) =
      ((12 / 5 : ℝ) * (q : ℝ) * (Q : ℝ)) ^ 2 / B := by
    field_simp [ne_of_gt hB]; ring
  have : 0 ≤ ((12 / 5 : ℝ) * (q : ℝ) * (Q : ℝ)) ^ 2 / B := by positivity
  linarith

lemma y_add_one_mul_w_ge_finish {y : ℝ} (hy : 250000 < y) {Q : ℕ}
    (hQ288 : 288 ≤ Q) (hQ_le_sqrt : (Q : ℝ) ≤ Real.sqrt (5 * y / 12))
    (hsqrt_lt_Q1 : Real.sqrt (5 * y / 12) < (Q : ℝ) + 1)
    (hcQ_sq_le : (12 / 5 : ℝ) * (Q : ℝ) ^ 2 ≤ y)
    {W : ℝ}
    (hW_ge : (∑ q ∈ Finset.Icc 1 10,
        (abelProfile q - abelProfile (q - 1)) * (1 / ((y + 1) + ((12 / 5 : ℝ) * (Q : ℝ)) * (q : ℝ)))) +
      (∑ q ∈ Finset.Icc 11 Q,
        (abelProfile q - abelProfile (q - 1)) * (1 / ((y + 1) + ((12 / 5 : ℝ) * (Q : ℝ)) * (q : ℝ)))) ≤ W)
    (htail_congr : (∑ q ∈ Finset.Icc 11 Q,
        (abelProfile q - abelProfile (q - 1)) * (1 / ((y + 1) + ((12 / 5 : ℝ) * (Q : ℝ)) * (q : ℝ)))) =
      ∑ q ∈ Finset.Icc 11 Q,
        (Real.log (((q + 1 : ℕ) : ℝ)) - Real.log (q : ℝ)) /
          ((y + 1) + ((12 / 5 : ℝ) * (Q : ℝ)) * (q : ℝ)))
    (htail_ge : (1 / (y + 1)) *
      (Real.log (((Q + 1 : ℕ) : ℝ) / ((y + 1) + ((12 / 5 : ℝ) * (Q : ℝ)) * ((Q + 1 : ℕ) : ℝ))) -
        Real.log ((11 : ℝ) / ((y + 1) + ((12 / 5 : ℝ) * (Q : ℝ)) * 11))) ≤
      ∑ q ∈ Finset.Icc 11 Q,
        (Real.log (((q + 1 : ℕ) : ℝ)) - Real.log (q : ℝ)) /
          ((y + 1) + ((12 / 5 : ℝ) * (Q : ℝ)) * (q : ℝ))) :
    0 < W ∧ (1 / 2 : ℝ) * Real.log y + 16 / 1000 ≤ (y + 1) * W := by
  set B : ℝ := y + 1
  have hB_pos : 0 < B := by dsimp only [B]; linarith
  set C : ℝ := (12 / 5 : ℝ) * (Q : ℝ)
  let f_B : ℕ → ℝ := fun q => 1 / (B + C * (q : ℝ))
  have hhead_eq := abelProfile_head10_eq f_B
  set u : ℝ := (Q : ℝ) / B
  have hu_pos : 0 < u := by
    dsimp only [u]; have : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
    positivity
  have hu_lt : u < 1 / 750 := by
    dsimp only [u, B]
    rw [div_lt_div_iff₀ hB_pos (by norm_num)]
    have h512 : (5 * y / 12 : ℝ) < (4 / 9 : ℝ) * y := by linarith
    have hQ_lt : (Q : ℝ) < (2 / 3 : ℝ) * Real.sqrt y := by
      calc (Q : ℝ) ≤ Real.sqrt (5 * y / 12) := hQ_le_sqrt
        _ < Real.sqrt ((4 / 9 : ℝ) * y) := Real.sqrt_lt_sqrt (by positivity) h512
        _ = (2 / 3 : ℝ) * Real.sqrt y := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt (4 / 9 : ℝ) = 2 / 3 by
              rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
    have hsy_gt500 : (500 : ℝ) < Real.sqrt y := by
      rw [Real.lt_sqrt (by norm_num)]; linarith
    have h1 : 750 * (Q : ℝ) < 500 * Real.sqrt y := by linarith
    have h2 : 500 * Real.sqrt y < Real.sqrt y * Real.sqrt y :=
      mul_lt_mul_of_pos_right hsy_gt500 (by positivity)
    rw [Real.mul_self_sqrt (by positivity)] at h2
    linarith
  have hBfB_ge : ∀ q : ℕ, 1 - (12 / 5 : ℝ) * (q : ℝ) * u ≤ B * f_B q :=
    fun q => bfB_linear_lb hB_pos Q q
  obtain ⟨hl11_lo, hl11_hi⟩ := log_eleven_bounds
  obtain ⟨_, hl2_hi⟩ := log_two_bounds
  have hl24_hi := log_twelve_fifths_ub
  have hw10_nn : 0 ≤ Real.log 11 + 1151 / 1000 - 41 / 12 := by linarith
  have hB_head : Real.log 11 + 1151 / 1000 -
      (12 / 5 : ℝ) * (119 / 12 : ℝ) * u -
      (12 / 5 : ℝ) * 10 * ((Real.log 11 + 1151 / 1000 - 41 / 12) * u) ≤
      B * (∑ q ∈ Finset.Icc 1 10, (abelProfile q - abelProfile (q - 1)) * f_B q) := by
    rw [hhead_eq]
    have hdist : B * (1 * f_B 1 + 1 * f_B 2 + (1 / 2 : ℝ) * f_B 3 + (1 / 4 : ℝ) * f_B 5 +
        (1 / 2 : ℝ) * f_B 6 + (1 / 6 : ℝ) * f_B 7 +
        (Real.log 11 + 1151 / 1000 - 41 / 12) * f_B 10) =
        1 * (B * f_B 1) + 1 * (B * f_B 2) + (1 / 2 : ℝ) * (B * f_B 3) +
          (1 / 4 : ℝ) * (B * f_B 5) + (1 / 2 : ℝ) * (B * f_B 6) +
          (1 / 6 : ℝ) * (B * f_B 7) +
          (Real.log 11 + 1151 / 1000 - 41 / 12) * (B * f_B 10) := by ring
    rw [hdist]
    have h1 := hBfB_ge 1; have h2 := hBfB_ge 2; have h3 := hBfB_ge 3
    have h5 := hBfB_ge 5; have h6 := hBfB_ge 6; have h7 := hBfB_ge 7
    have h10 := mul_le_mul_of_nonneg_left (hBfB_ge 10) hw10_nn
    push_cast at h1 h2 h3 h5 h6 h7 h10
    have h10_exp : (Real.log 11 + 1151 / 1000 - 41 / 12) * (1 - (12 / 5 : ℝ) * 10 * u) =
        (Real.log 11 + 1151 / 1000 - 41 / 12) -
          (12 / 5 : ℝ) * 10 * ((Real.log 11 + 1151 / 1000 - 41 / 12) * u) := by ring
    rw [h10_exp] at h10
    linarith
  have hlog_Q1_ge : (1 / 2 : ℝ) * Real.log y - (1 / 2 : ℝ) * Real.log (12 / 5 : ℝ) ≤
      Real.log (((Q + 1 : ℕ) : ℝ)) := by
    have hQ1_cast : ((Q + 1 : ℕ) : ℝ) = (Q : ℝ) + 1 := by push_cast; ring
    rw [hQ1_cast]
    have hlog_sq : Real.log (Real.sqrt (5 * y / 12)) =
        (1 / 2 : ℝ) * (Real.log y - Real.log (12 / 5 : ℝ)) := by
      rw [Real.log_sqrt (by positivity), show (5 * y / 12 : ℝ) = y / (12 / 5 : ℝ) by ring,
        Real.log_div (ne_of_gt (by positivity)) (by norm_num)]
      ring
    have hle := Real.log_le_log (by positivity) (le_of_lt hsqrt_lt_Q1)
    linarith
  have hlog_den_Q1 : Real.log (B + C * ((Q + 1 : ℕ) : ℝ)) ≤
      Real.log B + Real.log 2 + (6 / 5 : ℝ) * u := by
    have hQ1_cast : ((Q + 1 : ℕ) : ℝ) = (Q : ℝ) + 1 := by push_cast; ring
    rw [hQ1_cast]
    have hCQQ1 : C * ((Q : ℝ) + 1) ≤ B + (12 / 5 : ℝ) * (Q : ℝ) := by
      dsimp only [C, B]
      have : (12 / 5 : ℝ) * (Q : ℝ) * ((Q : ℝ) + 1) =
          (12 / 5 : ℝ) * (Q : ℝ) ^ 2 + (12 / 5 : ℝ) * (Q : ℝ) := by ring
      linarith
    have hsum_le : B + C * ((Q : ℝ) + 1) ≤ 2 * B * (1 + (6 / 5 : ℝ) * u) := by
      dsimp only [u]
      have : 2 * B * (1 + (6 / 5 : ℝ) * ((Q : ℝ) / B)) = 2 * B + (12 / 5 : ℝ) * (Q : ℝ) := by
        field_simp [ne_of_gt hB_pos]; ring
      linarith
    have hC_nn : 0 ≤ C * ((Q : ℝ) + 1) := by
      dsimp only [C]; have : (0 : ℝ) ≤ (Q : ℝ) := by positivity
      positivity
    have hlog1 := Real.log_le_log (by positivity) hsum_le
    rw [Real.log_mul (ne_of_gt (by positivity)) (ne_of_gt (by positivity)),
      Real.log_mul (by norm_num) (ne_of_gt hB_pos)] at hlog1
    have hlog_u := log_one_add_le (t := (6 / 5 : ℝ) * u)
      (lt_trans (b := 0) (by norm_num) (by positivity))
    linarith
  have hlog_den_11 : Real.log B + (132 / 5 : ℝ) * u - 700 * u ^ 2 ≤
      Real.log (B + C * 11) := by
    have hfac : B + C * 11 = B * (1 + (132 / 5 : ℝ) * u) := by
      dsimp only [C, u]; field_simp [ne_of_gt hB_pos]; ring
    rw [hfac, Real.log_mul (ne_of_gt hB_pos) (ne_of_gt (by positivity))]
    have hq1 := log_one_add_ge_sub_sq (t := (132 / 5 : ℝ) * u) (by positivity)
    have h700 : ((132 / 5 : ℝ) * u) ^ 2 ≤ 700 * u ^ 2 := by nlinarith
    linarith
  have hB_tail : (1 / 2 : ℝ) * Real.log y - (1 / 2 : ℝ) * Real.log (12 / 5 : ℝ) -
      Real.log 2 - Real.log 11 + (126 / 5 : ℝ) * u - 700 * u ^ 2 ≤
      B * (∑ q ∈ Finset.Icc 11 Q, (abelProfile q - abelProfile (q - 1)) * f_B q) := by
    change _ ≤ B * (∑ q ∈ Finset.Icc 11 Q,
      (abelProfile q - abelProfile (q - 1)) * (1 / ((y + 1) + ((12 / 5 : ℝ) * (Q : ℝ)) * (q : ℝ))))
    rw [htail_congr]
    have hm := mul_le_mul_of_nonneg_left htail_ge (le_of_lt hB_pos)
    change B * ((1 / B) *
        (Real.log (((Q + 1 : ℕ) : ℝ) / (B + C * ((Q + 1 : ℕ) : ℝ))) -
          Real.log ((11 : ℝ) / (B + C * 11)))) ≤ _ at hm
    have hC11_nn : 0 ≤ C * 11 := by
      dsimp only [C]; have : (0 : ℝ) ≤ (Q : ℝ) := by positivity
      positivity
    have hCQQ1_nn : 0 ≤ C * ((Q + 1 : ℕ) : ℝ) := by
      dsimp only [C]; have : (0 : ℝ) ≤ (Q : ℝ) := by positivity
      positivity
    have hcancel : B * ((1 / B) *
        (Real.log (((Q + 1 : ℕ) : ℝ) / (B + C * ((Q + 1 : ℕ) : ℝ))) -
          Real.log ((11 : ℝ) / (B + C * 11)))) =
        (Real.log (((Q + 1 : ℕ) : ℝ)) - Real.log (B + C * ((Q + 1 : ℕ) : ℝ))) -
          (Real.log 11 - Real.log (B + C * 11)) := by
      rw [← mul_assoc, mul_one_div_cancel (ne_of_gt hB_pos), one_mul,
        Real.log_div (ne_of_gt (by positivity)) (ne_of_gt (by positivity)),
        Real.log_div (by norm_num) (ne_of_gt (by positivity))]
    rw [hcancel] at hm
    linarith
  have hBW_ge : (1 / 2 : ℝ) * Real.log y + 16 / 1000 ≤ B * W := by
    have htot := mul_le_mul_of_nonneg_left hW_ge (le_of_lt hB_pos)
    change B * ((∑ q ∈ Finset.Icc 1 10, (abelProfile q - abelProfile (q - 1)) * f_B q) +
      (∑ q ∈ Finset.Icc 11 Q, (abelProfile q - abelProfile (q - 1)) * f_B q)) ≤ B * W at htot
    rw [mul_add] at htot
    have hu_sq : u ^ 2 < (1 / 750 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hu_lt (le_of_lt hu_pos) (by norm_num)
    have hw10_u : (Real.log 11 + 1151 / 1000 - 41 / 12) * u ≤
        (239790 / 100000 + 1151 / 1000 - 41 / 12) * u :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hu_pos)
    linarith
  have hW_pos : 0 < W := by
    have hly_pos : 0 < Real.log y := Real.log_pos (by linarith)
    have hBW_pos : 0 < B * W := by linarith
    exact pos_of_mul_pos_right hBW_pos (le_of_lt hB_pos)
  exact ⟨hW_pos, hBW_ge⟩

/-- Lower bound `(y + 1) * W(N, Q) ≥ (1 / 2) * log y + 16 / 1000` for all `y > 250000` and
`(N : ℝ) < y + 1`, with `Q = ⌊√(5 * y / 12)⌋₊`. -/
lemma y_add_one_mul_w_ge {y : ℝ} (hy : 250000 < y) {N : ℕ} (hNy : (N : ℝ) < y + 1) :
    let Q := ⌊Real.sqrt (5 * y / 12)⌋₊
    10 ≤ Q ∧
      (0 < ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
        1 / ((Nat.totient q : ℝ) * ((N : ℝ) + (12 / 5 : ℝ) * (q : ℝ) * (Q : ℝ)))) ∧
      (1 / 2 : ℝ) * Real.log y + 16 / 1000 ≤
        (y + 1) * ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
          1 / ((Nat.totient q : ℝ) * ((N : ℝ) + (12 / 5 : ℝ) * (q : ℝ) * (Q : ℝ))) := by
  dsimp only
  have hsqrt_ge288 : (288 : ℝ) ≤ Real.sqrt (5 * y / 12) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  have hQ288 : 288 ≤ ⌊Real.sqrt (5 * y / 12)⌋₊ := Nat.le_floor hsqrt_ge288
  have hQ_le_sqrt : (⌊Real.sqrt (5 * y / 12)⌋₊ : ℝ) ≤ Real.sqrt (5 * y / 12) :=
    Nat.floor_le (by positivity)
  have hsqrt_lt_Q1 : Real.sqrt (5 * y / 12) < (⌊Real.sqrt (5 * y / 12)⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  generalize ⌊Real.sqrt (5 * y / 12)⌋₊ = Q at hQ288 hQ_le_sqrt hsqrt_lt_Q1 ⊢
  have hQ10 : 10 ≤ Q := by omega
  have hcQ_sq_le : (12 / 5 : ℝ) * (Q : ℝ) ^ 2 ≤ y := by
    have hsq : (Q : ℝ) ^ 2 ≤ 5 * y / 12 := by
      have h1 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (Q : ℝ)) hQ_le_sqrt 2
      rw [Real.sq_sqrt (by positivity)] at h1
      exact h1
    linarith
  set B : ℝ := y + 1
  set C : ℝ := (12 / 5 : ℝ) * (Q : ℝ)
  have hB_pos : 0 < B := by dsimp only [B]; linarith
  have hC_pos : 0 < C := by
    dsimp only [C]; have : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
    positivity
  let a_sqf : ℕ → ℝ := fun q => if Squarefree q then 1 / (Nat.totient q : ℝ) else 0
  let f_B : ℕ → ℝ := fun q => 1 / (B + C * (q : ℝ))
  have hW_ge_B : (∑ q ∈ Finset.Icc 1 Q, a_sqf q * f_B q) ≤
      ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
        1 / ((Nat.totient q : ℝ) * ((N : ℝ) + (12 / 5 : ℝ) * (q : ℝ) * (Q : ℝ))) := by
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum; intro q hq
    rw [Finset.mem_Icc] at hq
    dsimp only [a_sqf, f_B]
    by_cases hsq : Squarefree q
    · simp only [hsq, ↓reduceIte]
      have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) :=
        Nat.cast_pos.mpr (Nat.totient_pos.2 (by omega))
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.1
      have hN_pos : (0 : ℝ) < (N : ℝ) + (12 / 5 : ℝ) * (q : ℝ) * (Q : ℝ) := by
        have : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
        positivity
      rw [one_div_mul_one_div]
      apply one_div_le_one_div_of_le (mul_pos hphi_pos hN_pos)
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hphi_pos)
      dsimp only [B, C]; linarith
    · simp [hsq]
  have hL_le_S : ∀ q, 1 ≤ q → q ≤ Q → abelProfile q ≤ ∑ j ∈ Finset.Icc 1 q, a_sqf j := by
    intro q hq1 _
    have hsum_eq : (∑ j ∈ Finset.Icc 1 q, a_sqf j) =
        ∑ j ∈ (Finset.Icc 1 q).filter Squarefree, (1 / (Nat.totient j : ℝ)) := by
      rw [Finset.sum_filter]
    rw [hsum_eq]
    by_cases hq9 : q ≤ 9
    · exact abelProfile_le_s_small hq1 hq9
    · have hq10' : 10 ≤ q := by omega
      have hLq : abelProfile q = Real.log ((q : ℝ) + 1) + 1151 / 1000 := by
        unfold abelProfile
        simp [show q ≠ 0 by omega, show q ≠ 1 by omega, show q ≠ 2 by omega,
          show ¬(q ≤ 4) by omega, show q ≠ 5 by omega, show q ≠ 6 by omega, show ¬(q ≤ 9) by omega]
      rw [hLq]
      exact s_totient_ge_universal hq10'
  have hfB_dec : ∀ q, 1 ≤ q → q < Q → f_B (q + 1) ≤ f_B q := by
    intro q _ _
    dsimp only [f_B]
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by positivity
    apply one_div_le_one_div_of_le (by positivity)
    push_cast; linarith
  have hfB_nn : ∀ q, 1 ≤ q → q ≤ Q → 0 ≤ f_B q := by
    intro q _ _; dsimp only [f_B]; positivity
  have habel := abel_lower_bound a_sqf abelProfile f_B (by unfold abelProfile; simp) Q hL_le_S hfB_dec hfB_nn
  have hsplit_10 : Finset.Icc 1 Q = Finset.Icc 1 10 ∪ Finset.Icc 11 Q := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj_10 : Disjoint (Finset.Icc 1 10) (Finset.Icc 11 Q) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2; rw [Finset.mem_Icc] at hx1 hx2; omega
  rw [hsplit_10] at habel
  have habel' : (∑ q ∈ Finset.Icc 1 10, (abelProfile q - abelProfile (q - 1)) * f_B q) +
      (∑ q ∈ Finset.Icc 11 Q, (abelProfile q - abelProfile (q - 1)) * f_B q) ≤
      ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
        1 / ((Nat.totient q : ℝ) * ((N : ℝ) + (12 / 5 : ℝ) * (q : ℝ) * (Q : ℝ))) := by
    rw [Finset.sum_union hdisj_10] at habel
    rw [← hsplit_10] at habel
    exact le_trans habel hW_ge_B
  have htail_congr : (∑ q ∈ Finset.Icc 11 Q, (abelProfile q - abelProfile (q - 1)) * f_B q) =
      ∑ q ∈ Finset.Icc 11 Q,
        (Real.log (((q + 1 : ℕ) : ℝ)) - Real.log (q : ℝ)) / (B + C * (q : ℝ)) := by
    apply Finset.sum_congr rfl; intro q hq
    rw [Finset.mem_Icc] at hq
    have hLq : abelProfile q = Real.log ((q : ℝ) + 1) + 1151 / 1000 := by
      unfold abelProfile
      simp [show q ≠ 0 by omega, show q ≠ 1 by omega, show q ≠ 2 by omega,
        show ¬(q ≤ 4) by omega, show q ≠ 5 by omega, show q ≠ 6 by omega, show ¬(q ≤ 9) by omega]
    have hLq1 : abelProfile (q - 1) = Real.log (((q - 1 : ℕ) : ℝ) + 1) + 1151 / 1000 := by
      unfold abelProfile
      simp [show q - 1 ≠ 0 by omega, show q - 1 ≠ 1 by omega, show q - 1 ≠ 2 by omega,
        show ¬(q - 1 ≤ 4) by omega, show q - 1 ≠ 5 by omega, show q - 1 ≠ 6 by omega,
        show ¬(q - 1 ≤ 9) by omega]
    have hcast1 : ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 := by push_cast; ring
    have hcast2 : (((q - 1 : ℕ) : ℝ) + 1) = (q : ℝ) := by
      have : (q - 1) + 1 = q := by omega
      exact_mod_cast this
    rw [hLq, hLq1, hcast1, hcast2]
    dsimp only [f_B]; ring
  have htail_ge := sum_concave_log_Icc hB_pos hC_pos hQ10
  exact ⟨hQ10, y_add_one_mul_w_ge_finish hy hQ288 hQ_le_sqrt hsqrt_lt_Q1 hcQ_sq_le
    habel' htail_congr htail_ge⟩

/-- Growth bound `(log y)² ≤ (5 / 16) * √y` for all `y > 250000`. -/
lemma log_sq_le_five_sixteenths_sqrt {y : ℝ} (hy : 250000 < y) :
    (Real.log y) ^ 2 ≤ (5 / 16 : ℝ) * Real.sqrt y ∧ 0 < Real.log y ∧ Real.log y ≤ (1 / 1000 : ℝ) * y := by
  have hy_pos : 0 < y := by linarith
  have hly_pos : 0 < Real.log y := Real.log_pos (by linarith)
  -- Anchor at 250000: log 250000 <= 25 / 2 (via CertTable.log_le_of_checkExpCert!)
  have hlog250k : Real.log (250000 : ℝ) ≤ 25 / 2 := by
    have hcert : CertTable.checkExpCert 250000 125000 = true := by decide
    have h := CertTable.log_le_of_checkExpCert (b := 250000) (m := 125000) (by norm_num) hcert
    norm_num at h ⊢
    exact h
  set s : ℝ := y / 250000
  have hs_gt1 : 1 < s := by dsimp only [s]; rw [ one_lt_div (by norm_num) ]; exact hy
  set t : ℝ := Real.sqrt (Real.sqrt s)
  have ht_ge1 : 1 ≤ t := by
    dsimp only [t]
    have h1 : (1 : ℝ) ≤ Real.sqrt s := by rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
    rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have ht4 : t ^ 4 = s := by
    dsimp only [t]
    have h2 : t ^ 2 = Real.sqrt s := Real.sq_sqrt (by positivity)
    calc t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = (Real.sqrt s) ^ 2 := by rw [h2]
      _ = s := Real.sq_sqrt (by positivity)
  have hsqrt_y : Real.sqrt y = 500 * t ^ 2 := by
    have hy_eq : y = 250000 * t ^ 4 := by rw [ht4]; dsimp only [s]; ring
    have hsq2 : (500 * t ^ 2) ^ 2 = y := by rw [hy_eq]; ring
    rw [← hsq2, Real.sqrt_sq (by positivity)]
  have hlog_t : Real.log t ≤ t - 1 := by
    have := log_one_add_le (t := t - 1) (by linarith)
    have h1 : 1 + (t - 1) = t := by ring
    rw [h1] at this; exact this
  have hlog_y_le : Real.log y ≤ 4 * t + 17 / 2 := by
    have hy_eq : y = 250000 * t ^ 4 := by rw [ht4]; dsimp only [s]; ring
    rw [hy_eq, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast; linarith
  refine ⟨?_, hly_pos, ?_⟩
  · calc (Real.log y) ^ 2
        ≤ (4 * t + 17 / 2) ^ 2 := pow_le_pow_left₀ (le_of_lt hly_pos) hlog_y_le 2
      _ ≤ (5 / 16 : ℝ) * (500 * t ^ 2) := by

          have hid2 : (5 / 16 : ℝ) * (500 * t ^ 2) - (4 * t + 17 / 2) ^ 2 =
              (289 / 4 : ℝ) * (t ^ 2 - 1) + 68 * t * (t - 1) := by ring
          have ht2_ge1 : 1 ≤ t ^ 2 := by nlinarith
          have hnn : 0 ≤ (5 / 16 : ℝ) * (500 * t ^ 2) - (4 * t + 17 / 2) ^ 2 := by
            rw [hid2]
            exact add_nonneg (mul_nonneg (by norm_num) (by linarith))
              (mul_nonneg (by positivity) (by linarith))
          linarith
      _ = (5 / 16 : ℝ) * Real.sqrt y := by rw [hsqrt_y]
  · have hy_eq : y = 250000 * t ^ 4 := by rw [ht4]; dsimp only [s]; ring
    have ht_le_t4 : t ≤ t ^ 4 := by
      have ht2 : t ≤ t ^ 2 := by nlinarith
      have ht4_ge : t ^ 2 ≤ (t ^ 2) ^ 2 := by nlinarith
      calc t ≤ t ^ 2 := ht2
        _ ≤ (t ^ 2) ^ 2 := ht4_ge
        _ = t ^ 4 := by ring
    linarith

/-- Large-range closure `y > 250000`. -/
theorem brun_titchmarsh_gt_250000 {x y : ℝ} (hx : 0 < x) (hy : 250000 < y) :
    IEANTN.primeCounting (x + y) - IEANTN.primeCounting x < 2 * y / Real.log y := by
  obtain ⟨M, N, _, _, hNy, hpc_eq⟩ := WheelSmallY.primeCounting_sub_eq_card_Ioc hx (by linarith)
  rw [hpc_eq]
  obtain ⟨hQ10, hW_pos, hBW_ge⟩ := y_add_one_mul_w_ge hy hNy
  set Q := ⌊Real.sqrt (5 * y / 12)⌋₊
  set W := ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
    1 / ((Nat.totient q : ℝ) * ((N : ℝ) + (12 / 5 : ℝ) * (q : ℝ) * (Q : ℝ)))
  have hsieve := prime_Ioc_card_le_sieve M N Q (by omega) hW_pos
  obtain ⟨hlog_sq, hly_pos, hlog_le_y⟩ := log_sq_le_five_sixteenths_sqrt hy
  -- Upper bound 1 / W <= (y + 1) / ((1/2) * log y + 16 / 1000)
  have hden_pos : 0 < (1 / 2 : ℝ) * Real.log y + 16 / 1000 := by positivity
  have hinvW : 1 / W ≤ (y + 1) / ((1 / 2 : ℝ) * Real.log y + 16 / 1000) := by
    rw [div_le_div_iff₀ hW_pos hden_pos]
    linarith
  -- Upper bound Nat.primeCounting Q <= (8 / 45) * sqrt y + 18 / 5
  have hpi15 : (15 : ℝ) * (Nat.primeCounting Q : ℝ) ≤ 4 * (Q : ℝ) + 54 := by
    exact_mod_cast WheelSmallY.fifteen_mul_primeCounting_le Q
  have hQ_lt : (Q : ℝ) < (2 / 3 : ℝ) * Real.sqrt y := by
    have hQ_le : (Q : ℝ) ≤ Real.sqrt (5 * y / 12) := Nat.floor_le (by positivity)
    have h512 : (5 * y / 12 : ℝ) < (4 / 9 : ℝ) * y := by linarith
    calc (Q : ℝ) ≤ Real.sqrt (5 * y / 12) := hQ_le
      _ < Real.sqrt ((4 / 9 : ℝ) * y) := Real.sqrt_lt_sqrt (by positivity) h512
      _ = (2 / 3 : ℝ) * Real.sqrt y := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt (4 / 9 : ℝ) = 2 / 3 by
            rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
  have hpi_lt : (Nat.primeCounting Q : ℝ) < (8 / 45 : ℝ) * Real.sqrt y + 18 / 5 := by linarith
  -- Show (8/45) * sqrt y + 18/5 < 2 * y / log y - (y + 1) / ((1/2) * log y + 16/1000)
  have hsy_gt500 : (500 : ℝ) < Real.sqrt y := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have hsy_sq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt (by positivity)
  have hgap : (8 / 45 : ℝ) * Real.sqrt y + 18 / 5 <
      2 * y / Real.log y - (y + 1) / ((1 / 2 : ℝ) * Real.log y + 16 / 1000) := by
    have hdiff_eq : 2 * y / Real.log y - (y + 1) / ((1 / 2 : ℝ) * Real.log y + 16 / 1000) =
        ((32 / 1000 : ℝ) * y - Real.log y) /
          (Real.log y * ((1 / 2 : ℝ) * Real.log y + 16 / 1000)) := by
      field_simp [ne_of_gt hly_pos, ne_of_gt hden_pos]; ring
    rw [hdiff_eq, lt_div_iff₀ (mul_pos hly_pos hden_pos)]
    -- Bound Real.log y <= (5/8) * (sqrt y)^(1/2)? Even simpler: (log y)^2 <= (5/16) * sqrt y and log y <= (5/16) * sqrt y (since log y > 1 => log y <= (log y)^2 <= (5/16) * sqrt y!!)
    have hly_gt1 : 1 < Real.log y := by
      have : Real.exp 1 < y := lt_trans Real.exp_one_lt_three (by linarith)
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) this
    have hly_le_sq : Real.log y ≤ (Real.log y) ^ 2 := by nlinarith
    have hly_le_sy : Real.log y ≤ (5 / 16 : ℝ) * Real.sqrt y := le_trans hly_le_sq hlog_sq
    have hden_ub : Real.log y * ((1 / 2 : ℝ) * Real.log y + 16 / 1000) ≤
        (162 / 1000 : ℝ) * Real.sqrt y := by
      have : Real.log y * ((1 / 2 : ℝ) * Real.log y + 16 / 1000) =
          (1 / 2 : ℝ) * (Real.log y) ^ 2 + (16 / 1000 : ℝ) * Real.log y := by ring
      linarith
    have hprod_ub : ((8 / 45 : ℝ) * Real.sqrt y + 18 / 5) *
        (Real.log y * ((1 / 2 : ℝ) * Real.log y + 16 / 1000)) ≤
        ((8 / 45 : ℝ) * Real.sqrt y + 18 / 5) * ((162 / 1000 : ℝ) * Real.sqrt y) :=
      mul_le_mul_of_nonneg_left hden_ub (by positivity)
    have hexpand : ((8 / 45 : ℝ) * Real.sqrt y + 18 / 5) * ((162 / 1000 : ℝ) * Real.sqrt y) =
        (1296 / 45000 : ℝ) * y + (2916 / 5000 : ℝ) * Real.sqrt y := by
      calc ((8 / 45 : ℝ) * Real.sqrt y + 18 / 5) * ((162 / 1000 : ℝ) * Real.sqrt y)
          = (1296 / 45000 : ℝ) * (Real.sqrt y * Real.sqrt y) + (2916 / 5000 : ℝ) * Real.sqrt y := by
            ring
        _ = (1296 / 45000 : ℝ) * y + (2916 / 5000 : ℝ) * Real.sqrt y := by rw [hsy_sq]
    have hy_gt_500sy : 500 * Real.sqrt y < y := by
      calc 500 * Real.sqrt y < Real.sqrt y * Real.sqrt y :=
            mul_lt_mul_of_pos_right hsy_gt500 (by positivity)
        _ = y := hsy_sq
    linarith
  linarith

/-! ### 5. Master Theorem `brun_titchmarsh_gt_1500` -/

theorem brun_titchmarsh_gt_1500 {x y : ℝ} (hx : 0 < x) (hy : 1500 < y) :
    IEANTN.primeCounting (x + y) - IEANTN.primeCounting x < 2 * y / Real.log y := by
  by_cases hy250k : y ≤ 250000
  · obtain ⟨M, N, _, _, hNy, hpc_eq⟩ := WheelSmallY.primeCounting_sub_eq_card_Ioc hx (by linarith)
    rw [hpc_eq]
    obtain ⟨Q, hQ1, hW_pos, hwin_lt⟩ := CertTable.sieve_window_1500_to_250000 hy hy250k hNy
    exact lt_of_le_of_lt (prime_Ioc_card_le_sieve M N Q hQ1 hW_pos) hwin_lt
  · exact brun_titchmarsh_gt_250000 hx (by linarith)

end
end MontgomeryVaughan1973.v1.LargeSieveBrunTitchmarsh
