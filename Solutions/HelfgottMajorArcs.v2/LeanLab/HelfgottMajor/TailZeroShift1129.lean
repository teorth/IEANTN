module

public import LeanLab.HelfgottMajor.Prep1121TailReal

/-!
burst fable-20261129, session S3, step tailzeroshift. P0014, Helfgott, Major arcs for Goldbach's
problem, arXiv 1305.2897v4, Lemma 4.5, page 41, display 4.33.

The paper pairs a zero ρ with 1 - ρ, which is a symmetry of the zeros only for real χ; that case
is `Prep1121TailReal.tail_mass_bound_repaired_real`. Here the shift δ is ZERO and χ is ANY
primitive character. The pairing is ρ ↦ 1 - conj ρ:
  * the functional equation, Mathlib `DirichletCharacter.IsPrimitive.completedLFunction_one_sub`,
    takes s to 1 - s and χ to χ⁻¹, and conjugation takes L(s, χ⁻¹) to conj L(conj s, χ),
    `ZeroCount1623.LFunction_inv_conj` and `ZeroCount1623.mult_inv_conj`; so 1 - conj ρ is a
    zero of L(s, χ) of the same multiplicity as ρ, Montgomery Vaughan Corollary 10.8;
  * at zero shift the Gaussian Mellin transform is real on the real axis, so its norm at
    1 - conj ρ = conj (1 - ρ) equals its norm at 1 - ρ, and hcor bounds the pair;
  * ρ ↦ 1 - conj ρ keeps the imaginary part, so it is an involution of the tail zeros.
The constants are those of the real case: 4.226 and 2 · 4.226. The boundary term of display
4.28 stays, so this is still NOT the sealed `MainTail123.tail_mass_bound_leaf`.

Status: every lemma in this file is PROVED, CONDITIONAL ON hB and hcor as in the repaired file.
No open step and no admission in this file.

AI wrote this Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor.TailZeroShift1129
open Real MeasureTheory Filter Topology LeanLab.HelfgottArcs
open LeanLab.HelfgottMajor.SplitGaussian123 LeanLab.HelfgottMajor.Prep1121TailRepair
open LeanLab.HelfgottMajor.Prep1121TailReal
open scoped ComplexConjugate

/-! ## The inverse of a primitive character is primitive -/

/-- PROVED. An inverse character factors through the same levels. Used for the character χ⁻¹
of the functional equation, P0014 page 41, display 4.33. -/
theorem factorsThrough_inv {n : ℕ} [NeZero n] {χ : DirichletCharacter ℂ n} {d : ℕ}
    (h : χ⁻¹.FactorsThrough d) : χ.FactorsThrough d := by
  obtain ⟨hd, χ₀, hχ⟩ := h
  refine ⟨hd, χ₀⁻¹, ?_⟩
  have hinv := congrArg (fun y : DirichletCharacter ℂ n => y⁻¹) hχ
  rw [inv_inv, ← map_inv] at hinv
  exact hinv

/-- PROVED. The inverse of a primitive character is primitive. Used for the character χ⁻¹ of
the functional equation, P0014 page 41, display 4.33. -/
theorem isPrimitive_inv {n : ℕ} [NeZero n] {χ : DirichletCharacter ℂ n} (h : χ.IsPrimitive) :
    χ⁻¹.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def] at h ⊢
  have h1 : (χ⁻¹).conductor ∣ χ.conductor :=
    (DirichletCharacter.mem_conductorSet_iff_conductor_dvd (χ := χ⁻¹) (d := χ.conductor)
      χ.conductor_dvd_level).mp
      (factorsThrough_inv (χ := χ⁻¹) (by simpa using χ.factorsThrough_conductor))
  have h2 : χ.conductor ∣ (χ⁻¹).conductor :=
    (DirichletCharacter.mem_conductorSet_iff_conductor_dvd (χ := χ) (d := (χ⁻¹).conductor)
      (χ⁻¹).conductor_dvd_level).mp (factorsThrough_inv (χ⁻¹).factorsThrough_conductor)
  rw [Nat.dvd_antisymm h1 h2]
  exact h

/-! ## Multiplicity symmetry under ρ ↦ 1 - conj ρ -/

/-- PROVED. One direction of the functional equation for multiplicities, P0014 page 41,
display 4.33: for primitive ψ, the order of the completed L-function of ψ⁻¹ at ρ is at most
the order of the completed L-function of ψ at 1 - ρ. -/
theorem order_completed_inv_le_one_sub {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q}
    (hψ : ψ.IsPrimitive) {ρ : ℂ} (hρ : 0 < ρ.re ∧ ρ.re < 1) :
    analyticOrderAt (DirichletCharacter.completedLFunction ψ⁻¹) ρ ≤
      analyticOrderAt (DirichletCharacter.completedLFunction ψ) (1 - ρ) := by
  have hg : AnalyticAt ℂ (fun z : ℂ => 1 - z) ρ := by fun_prop
  have hg' : deriv (fun z : ℂ => 1 - z) ρ ≠ 0 := by
    rw [deriv_const_sub]; simp
  have hcomp := analyticOrderAt_comp_of_deriv_ne_zero
    (f := DirichletCharacter.completedLFunction ψ) hg hg'
  have he : (DirichletCharacter.completedLFunction ψ ∘ fun z : ℂ => 1 - z) =
      (fun z : ℂ => (q : ℂ) ^ (z - 1 / 2) * DirichletCharacter.rootNumber ψ) *
        DirichletCharacter.completedLFunction ψ⁻¹ := by
    funext z; simp only [Function.comp_apply, Pi.mul_apply]
    exact hψ.completedLFunction_one_sub z
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hc : AnalyticAt ℂ
      (fun z : ℂ => (q : ℂ) ^ (z - 1 / 2) * DirichletCharacter.rootNumber ψ) ρ := by
    apply Differentiable.analyticAt
    intro z
    exact ((differentiableAt_id.sub_const _).const_cpow (Or.inl hq)).mul_const _
  rw [he, analyticOrderAt_mul hc (analyticAt_completed ψ⁻¹ hρ)] at hcomp
  rw [← hcomp]
  exact le_add_self

/-- PROVED. P0014 page 41, display 4.33, with Montgomery Vaughan Corollary 10.8: for primitive
χ, the multiplicity of the zero of L(s, χ⁻¹) at 1 - ρ equals that of L(s, χ) at ρ, for ρ in
the open strip. -/
theorem mult_inv_one_sub {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {ρ : ℂ} (hρ : 0 < ρ.re ∧ ρ.re < 1) :
    ZeroCount1623.mult χ⁻¹ (1 - ρ) = ZeroCount1623.mult χ ρ := by
  have hρ' : 0 < (1 - ρ).re ∧ (1 - ρ).re < 1 := by
    simp only [Complex.sub_re, Complex.one_re]; constructor <;> linarith [hρ.1, hρ.2]
  -- order Λ(χ) ρ ≤ order Λ(χ⁻¹) (1 - ρ)
  have h1 := order_completed_inv_le_one_sub (isPrimitive_inv hχ) hρ
  rw [inv_inv] at h1
  -- order Λ(χ⁻¹) (1 - ρ) ≤ order Λ(χ) ρ
  have h2 := order_completed_inv_le_one_sub hχ hρ'
  rw [sub_sub_cancel] at h2
  simp only [ZeroCount1623.mult, analyticOrderNatAt]
  rw [order_LFunction_eq_completed χ hρ, order_LFunction_eq_completed χ⁻¹ hρ',
    le_antisymm h2 h1]

/-- PROVED. P0014 page 41, display 4.33, the symmetry valid for every primitive χ: the
multiplicity of 1 - conj ρ as a zero of L(s, χ) equals that of ρ, for ρ in the open strip. -/
theorem mult_one_sub_conj {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {ρ : ℂ} (hρ : 0 < ρ.re ∧ ρ.re < 1) :
    ZeroCount1623.mult χ (1 - conj ρ) = ZeroCount1623.mult χ ρ := by
  have hne : (1 - ρ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith [hρ.1]
  have h := ZeroCount1623.mult_inv_conj χ⁻¹ hne
  rw [inv_inv, map_sub, map_one] at h
  rw [h, mult_inv_one_sub hχ hρ]

/-- PROVED. P0014 page 41, display 4.33: for every primitive χ, a zero ρ of L(s, χ) in the
open strip gives the zero 1 - conj ρ. -/
theorem LFunction_one_sub_conj_eq_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {ρ : ℂ} (hρ : 0 < ρ.re ∧ ρ.re < 1)
    (hz : DirichletCharacter.LFunction χ ρ = 0) :
    DirichletCharacter.LFunction χ (1 - conj ρ) = 0 := by
  have h0 : ρ ≠ 0 := by intro h; simp [h] at hρ
  have h0' : 1 - ρ ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith [hρ.2]
  have hne : (1 - ρ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith [hρ.1]
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ ρ (Or.inl h0),
    div_eq_zero_iff] at hz
  have hΛ : DirichletCharacter.completedLFunction χ ρ = 0 := by
    rcases hz with h | h
    · exact h
    · exact absurd h (gammaFactor_ne_zero χ hρ.1)
  have hfe := (isPrimitive_inv hχ).completedLFunction_one_sub ρ
  rw [inv_inv, hΛ, mul_zero] at hfe
  have hL : DirichletCharacter.LFunction χ⁻¹ (1 - ρ) = 0 := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ _ (Or.inl h0'),
      hfe, zero_div]
  have h := ZeroCount1623.LFunction_inv_conj χ⁻¹ hne
  rw [inv_inv, map_sub, map_one, hL, map_zero] at h
  exact h

/-! ## The Gaussian Mellin transform at zero shift is real on the real axis -/

/-- PROVED. At zero shift the Gaussian Mellin transform F_0 of P0014 page 43 commutes with
conjugation, since its integrand exp(-t^2/2) is real. -/
theorem gaussianMellin_zero_conj (s : ℂ) :
    gaussianMellin 0 (conj s) = conj (gaussianMellin 0 s) := by
  unfold gaussianMellin mellin
  rw [← integral_conj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : (0 : ℝ) < t := ht
  have h1 : (t : ℂ) ^ (conj s - 1) = conj ((t : ℂ) ^ (s - 1)) := by
    have := Complex.cpow_conj (t : ℂ) (s - 1)
      (by rw [Complex.arg_ofReal_of_nonneg ht'.le]; exact Real.pi_pos.ne)
    simpa [map_sub] using this
  simp only [smul_eq_mul, map_mul, h1]
  congr 1
  simp only [e, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, map_one]
  rw [Complex.conj_ofReal]

/-- PROVED. At zero shift the norm of the Gaussian Mellin transform is invariant under
conjugation of the argument. -/
theorem norm_gaussianMellin_zero_conj (s : ℂ) :
    ‖gaussianMellin 0 (conj s)‖ = ‖gaussianMellin 0 s‖ := by
  rw [gaussianMellin_zero_conj, Complex.norm_conj]

/-! ## The involution of the tail zeros -/

/-- P0014 page 41, display 4.33, in the form valid for every primitive χ: ρ ↦ 1 - conj ρ maps
the tail zeros to themselves. -/
def oneSubConjTail {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (T : ℝ) (ρ : TailIdx χ T) : TailIdx χ T :=
  ⟨1 - conj ρ.val, LFunction_one_sub_conj_eq_zero hχ ⟨ρ.property.2.1, ρ.property.2.2.1⟩
      ρ.property.1, by
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]; linarith [ρ.property.2.2.1], by
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]; linarith [ρ.property.2.1], by
    simpa [Complex.sub_im] using ρ.property.2.2.2⟩

/-- The pairing ρ ↦ 1 - conj ρ, the form of display 4.33, page 41, valid for every primitive
χ, as an equivalence of the tail zeros, an involution. -/
def oneSubConjEquiv {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (T : ℝ) : TailIdx χ T ≃ TailIdx χ T where
  toFun := oneSubConjTail hχ T
  invFun := oneSubConjTail hχ T
  left_inv ρ := Subtype.ext (by simp [oneSubConjTail])
  right_inv ρ := Subtype.ext (by simp [oneSubConjTail])

/-- PROVED. P0014 page 41, display 4.33 with hcor, Corollary 3.2 at k equal to 0, at zero
shift: the Mellin mass of a pair ρ, 1 - conj ρ is at most 4.226 times the multiplicity times
the majorant of display 4.34. -/
theorem pair_mass_le_zero_shift {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (T : ℝ)
    (hT : max (4 * π ^ 2 * |(0 : ℝ)|) 100 ≤ T)
    (hcor : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → max 100 (4 * π ^ 2 * |(0 : ℝ)|) ≤ |s.im| →
      ‖gaussianMellin 0 s‖ + ‖gaussianMellin 0 (1 - s)‖ ≤ 4.226 * corEnvelope 0 s.im)
    (ρ : TailIdx χ T) :
    mellinMassTerm χ 0 ρ.val + mellinMassTerm χ 0 (oneSubConjEquiv hχ T ρ).val ≤
      4.226 * ((ZeroCount1623.mult χ ρ.val : ℝ) * tailEnv 0 |ρ.val.im|) := by
  have hT' : max 100 (4 * π ^ 2 * |(0 : ℝ)|) ≤ |ρ.val.im| := by
    rw [max_comm]; exact hT.trans ρ.property.2.2.2.le
  have h := hcor ρ.val ρ.property.2.1.le ρ.property.2.2.1.le hT'
  have hm := mult_one_sub_conj hχ ⟨ρ.property.2.1, ρ.property.2.2.1⟩
  have h2 := corEnvelope_le 0 ρ.val.im
  have hval : (oneSubConjEquiv hχ T ρ).val = 1 - conj ρ.val := rfl
  have hnorm : ‖gaussianMellin 0 (1 - conj ρ.val)‖ = ‖gaussianMellin 0 (1 - ρ.val)‖ := by
    rw [← norm_gaussianMellin_zero_conj (1 - ρ.val), map_sub, map_one]
  have hmn : (0 : ℝ) ≤ (ZeroCount1623.mult χ ρ.val : ℝ) := Nat.cast_nonneg _
  unfold mellinMassTerm
  rw [hval, hnorm]
  simp only [ZeroCount1623.mult] at hm hmn ⊢
  rw [hm]
  calc (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
        ‖gaussianMellin 0 ρ.val‖ +
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
        ‖gaussianMellin 0 (1 - ρ.val)‖
      = (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
        (‖gaussianMellin 0 ρ.val‖ + ‖gaussianMellin 0 (1 - ρ.val)‖) := by ring
    _ ≤ (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
        (4.226 * corEnvelope 0 ρ.val.im) := mul_le_mul_of_nonneg_left h hmn
    _ ≤ (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
        (4.226 * tailEnv 0 |ρ.val.im|) := by
        have h3 : corEnvelope 0 ρ.val.im ≤ tailEnv 0 |ρ.val.im| := h2
        gcongr
    _ = _ := by ring

/-! ## The paired bound at zero shift -/

/-- PROVED, CONDITIONAL ON hB, the cited count of display 4.26, page 38, and on hcor, Corollary
3.2 at k equal to 0, page 10, at zero shift. P0014 Lemma 4.5, page 41, displays 4.33 to 4.35,
REPAIRED and PAIRED by ρ ↦ 1 - conj ρ for EVERY primitive χ at δ = 0: the constants are those
of `Prep1121TailReal.tail_mass_bound_repaired_real`. The boundary term of display 4.28 stays,
so this is NOT the sealed `MainTail123.tail_mass_bound_leaf`. -/
theorem tail_mass_bound_zero_shift (hB : MainHyps123.BookZeroCount)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (T : ℝ)
    (hT : max (4 * π ^ 2 * |(0 : ℝ)|) 100 ≤ T)
    (hcor : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → max 100 (4 * π ^ 2 * |(0 : ℝ)|) ≤ |s.im| →
      ‖gaussianMellin 0 s‖ + ‖gaussianMellin 0 (1 - s)‖ ≤ 4.226 * corEnvelope 0 s.im) :
    Summable (fun ρ : TailIdx χ T => mellinMassTerm χ 0 ρ.val) ∧
    (∑' ρ : TailIdx χ T, mellinMassTerm χ 0 ρ.val) ≤
      4.226 * (TailIntegral123.expTailIntegral q T +
        TailIntegral123.gaussianTailIntegral q 0 T) +
      2 * 4.226 * tailEnv 0 T * ZeroCount1623.bookError q T := by
  have hT1 : (1 : ℝ) ≤ T := by have := (le_max_right _ _).trans hT; linarith
  have hT0 : (0 : ℝ) ≤ T := by linarith
  set U : ℝ → ℝ := fun t => 2 * (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) +
    2 * (ZeroCount1623.bookError q t + ZeroCount1623.bookError q T) with hUdef
  obtain ⟨hgint, hGT⟩ := tailEnv_eq_integral 0 hT0
  obtain ⟨hI1, hI2⟩ := ibp_integrable q 0 hT1
  have hgU_eq : (fun t => tailEnvDeriv 0 t * U t) =
      fun t => (2 * (tailEnvDeriv 0 t * (ZeroCount1623.bookMain q t -
        ZeroCount1623.bookMain q T)) + 2 * (tailEnvDeriv 0 t * ZeroCount1623.bookError q t)) +
          (2 * ZeroCount1623.bookError q T) * tailEnvDeriv 0 t := by
    funext t; simp only [hUdef]; ring
  have hgU : IntegrableOn (fun t => tailEnvDeriv 0 t * U t) (Set.Ioi T) := by
    rw [hgU_eq]
    exact ((hI1.const_mul 2).add (hI2.const_mul 2)).add
      (hgint.const_mul (2 * ZeroCount1623.bookError q T))
  have hU : ∀ t, T < t → twoSidedCount χ t - twoSidedCount χ T ≤ U t :=
    fun t ht => count_increment_le hB χ hχ hT1 ht.le
  obtain ⟨hsum, hle⟩ := layer_cake_le χ T (tailEnvDeriv 0) U
    (fun t ht => tailEnvDeriv_nonneg 0 (hT0.trans ht.le)) hgint hU hgU
  set σ := oneSubConjEquiv hχ T
  have hpt : ∀ ρ : TailIdx χ T, mellinMassTerm χ 0 ρ.val + mellinMassTerm χ 0 (σ ρ).val ≤
      4.226 * ((ZeroCount1623.mult χ ρ.val : ℝ) *
        ∫ t in Set.Ioi |ρ.val.im|, tailEnvDeriv 0 t) := by
    intro ρ
    rw [← (tailEnv_eq_integral 0 (abs_nonneg ρ.val.im)).2]
    exact pair_mass_le_zero_shift hχ T hT hcor ρ
  have hsumM : Summable (fun ρ : TailIdx χ T => mellinMassTerm χ 0 ρ.val) :=
    MainTail123.tail_mass_summable_of_book hB q χ hχ 0 T hT hcor
  have hsumP : Summable (fun ρ : TailIdx χ T =>
      mellinMassTerm χ 0 ρ.val + mellinMassTerm χ 0 (σ ρ).val) :=
    hsumM.add ((σ.summable_iff (f := fun ρ : TailIdx χ T => mellinMassTerm χ 0 ρ.val)).mpr hsumM)
  refine ⟨hsumM, ?_⟩
  have hint : ∫ t in Set.Ioi T, tailEnvDeriv 0 t * U t =
      2 * (∫ t in Set.Ioi T, tailEnv 0 t * mainDensity q t) +
        2 * (∫ t in Set.Ioi T, tailEnv 0 t * (0.15 / t)) +
          4 * (tailEnv 0 T * ZeroCount1623.bookError q T) := by
    have hA : IntegrableOn (fun t => 2 * (tailEnvDeriv 0 t *
        (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T))) (Set.Ioi T) :=
      hI1.const_mul 2
    have hB2 : IntegrableOn (fun t => 2 * (tailEnvDeriv 0 t * ZeroCount1623.bookError q t))
        (Set.Ioi T) := hI2.const_mul 2
    have hC : IntegrableOn (fun t => 2 * ZeroCount1623.bookError q T * tailEnvDeriv 0 t)
        (Set.Ioi T) := hgint.const_mul _
    have hAB : IntegrableOn (fun t => 2 * (tailEnvDeriv 0 t *
        (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T)) +
          2 * (tailEnvDeriv 0 t * ZeroCount1623.bookError q t)) (Set.Ioi T) := hA.add hB2
    rw [hgU_eq, integral_add hAB hC, integral_add hA hB2,
      integral_const_mul, integral_const_mul, integral_const_mul, ← hGT,
      ibp_main q 0 hT1, ibp_error q 0 hT1]
    ring
  have hdens := density_integral_le q 0 hT1
  rw [tailEnv_integral_split q 0 hT1] at hdens
  have h2 : 2 * (∑' ρ : TailIdx χ T, mellinMassTerm χ 0 ρ.val) ≤
      4.226 * ∫ t in Set.Ioi T, tailEnvDeriv 0 t * U t := by
    rw [two_mul_tsum_eq_tsum_add σ hsumM]
    calc (∑' ρ : TailIdx χ T, (mellinMassTerm χ 0 ρ.val + mellinMassTerm χ 0 (σ ρ).val))
        ≤ ∑' ρ : TailIdx χ T, 4.226 * ((ZeroCount1623.mult χ ρ.val : ℝ) *
            ∫ t in Set.Ioi |ρ.val.im|, tailEnvDeriv 0 t) :=
          hsumP.tsum_le_tsum hpt (hsum.mul_left 4.226)
      _ = 4.226 * ∑' ρ : TailIdx χ T, (ZeroCount1623.mult χ ρ.val : ℝ) *
            ∫ t in Set.Ioi |ρ.val.im|, tailEnvDeriv 0 t := tsum_mul_left
      _ ≤ _ := by gcongr
  rw [hint] at h2
  linarith [hdens]

end LeanLab.HelfgottMajor.TailZeroShift1129

