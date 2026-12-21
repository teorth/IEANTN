module

public import LeanLab.HelfgottMajor.S16LargeNumeric

/-!
S16 large side unit, sixth pass, built on S16LargeNumeric, branch large-numeric-p7. Proof of the
MEDIUM LEAF `S16LargeNumeric.gaussTail_lower`: the Gaussian tail integral of P0014 page 42,
display 4.40, from below.

* `hasDerivAt_K`, `K_tendsto`: K(t) = - e^(-a t^2) (1/(2 a t) - 1/(4 a^2 t^3)) has derivative
  e^(-a t^2) (1 - 3/(4 a^2 t^4)), at most e^(-a t^2), and tends to 0.
* `gauss_tail_lower`: the integral of e^(-a t^2) over (T, oo) is at least
  e^(-a T^2) (1 - 1/(2 a T^2)) / (2 a T), for a T^2 at least 1.
* `gaussTail_lower_proved`: the exact statement of the LEAF, rfl check.

No unproved step. AI wrote this Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor.S16GaussTail
open Real MeasureTheory Filter Topology LeanLab.HelfgottArcs

/-- The antiderivative used for the lower bound of the Gaussian tail of P0014 display 4.40,
page 42: K(t) = - e^(-a t^2) (1/(2 a t) - 1/(4 a^2 t^3)), from one integration by parts of
e^(-a t^2) = (- 2 a t e^(-a t^2)) (- 1/(2 a t)). -/
noncomputable def K (a t : ℝ) : ℝ :=
  -(exp (-a * t ^ 2) * ((2 * a * t)⁻¹ - (4 * a ^ 2 * t ^ 3)⁻¹))

/-- PROVED. K has derivative e^(-a x^2) (1 - 3/(4 a^2 x^4)) at x above 0. -/
theorem hasDerivAt_K {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (K a) (exp (-a * x ^ 2) * (1 - 3 / (4 * a ^ 2 * x ^ 4))) x := by
  have h1 := ((hasDerivAt_pow 2 x).const_mul (-a)).exp
  have h2 := ((hasDerivAt_id' x).const_mul (2 * a)).inv (by positivity)
  have h3 := ((hasDerivAt_pow 3 x).const_mul (4 * a ^ 2)).inv (by positivity)
  have h := (h1.mul (h2.sub h3)).neg
  show HasDerivAt (fun t => -(exp (-a * t ^ 2) * ((2 * a * t)⁻¹ - (4 * a ^ 2 * t ^ 3)⁻¹))) _ x
  refine HasDerivAt.congr_deriv h ?_
  have hx' := hx.ne'
  have ha' := ha.ne'
  simp only [Pi.sub_apply, Pi.inv_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
  field_simp
  ring

/-- PROVED. K tends to 0 at infinity. -/
theorem K_tendsto {a : ℝ} (ha : 0 < a) : Tendsto (K a) atTop (𝓝 0) := by
  have hsq : Tendsto (fun t : ℝ => a * t ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num)).const_mul_atTop ha
  have hneg : Tendsto (fun t : ℝ => -(a * t ^ 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hsq
  have h1 : Tendsto (fun t : ℝ => exp (-a * t ^ 2)) atTop (𝓝 0) := by
    have e : (fun t : ℝ => exp (-a * t ^ 2)) = fun t => exp (-(a * t ^ 2)) := by
      funext t
      congr 1
      ring
    rw [e]
    exact tendsto_exp_atBot.comp hneg
  have h2a : Tendsto (fun t : ℝ => (2 * a * t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop (by positivity))
  have h2b : Tendsto (fun t : ℝ => (4 * a ^ 2 * t ^ 3)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (by norm_num)).const_mul_atTop (by positivity))
  have h := (h1.mul (h2a.sub h2b)).neg
  have h0 : -((0 : ℝ) * (0 - 0)) = 0 := by norm_num
  rw [h0] at h
  exact h

/-- PROVED. The Gaussian tail from below: for a above 0, T above 0 and a T^2 at least 1, the
integral of e^(-a t^2) over (T, oo) is at least e^(-a T^2) (1 - 1/(2 a T^2)) / (2 a T). -/
theorem gauss_tail_lower {a T : ℝ} (ha : 0 < a) (hT : 0 < T) (haT : 1 ≤ a * T ^ 2) :
    exp (-a * T ^ 2) * ((1 - 1 / (2 * a * T ^ 2)) / (2 * a * T)) ≤
      ∫ t in Set.Ioi T, exp (-a * t ^ 2) := by
  have hpos : ∀ x ∈ Set.Ioi T, 0 ≤ exp (-a * x ^ 2) * (1 - 3 / (4 * a ^ 2 * x ^ 4)) := by
    intro x hx
    have hx0 : 0 < x := hT.trans hx
    have hTx : T ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hT.le (le_of_lt hx) 2
    have hax : 1 ≤ a * x ^ 2 := haT.trans (mul_le_mul_of_nonneg_left hTx ha.le)
    have hsq : 1 ≤ (a * x ^ 2) ^ 2 := one_le_pow₀ hax
    have h4 : 3 / (4 * a ^ 2 * x ^ 4) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    exact mul_nonneg (exp_pos _).le (by linarith)
  have hcont : ContinuousWithinAt (K a) (Set.Ici T) T :=
    (hasDerivAt_K ha hT).continuousAt.continuousWithinAt
  have hd : ∀ x ∈ Set.Ioi T, HasDerivAt (K a)
      (exp (-a * x ^ 2) * (1 - 3 / (4 * a ^ 2 * x ^ 4))) x :=
    fun x hx => hasDerivAt_K ha (hT.trans hx)
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg hcont hd hpos (K_tendsto ha)
  have hi := integrableOn_Ioi_deriv_of_nonneg hcont hd hpos (K_tendsto ha)
  have hg : IntegrableOn (fun t : ℝ => exp (-a * t ^ 2)) (Set.Ioi T) :=
    (integrable_exp_neg_mul_sq ha).integrableOn
  have hle : (∫ x in Set.Ioi T, exp (-a * x ^ 2) * (1 - 3 / (4 * a ^ 2 * x ^ 4))) ≤
      ∫ t in Set.Ioi T, exp (-a * t ^ 2) := by
    apply setIntegral_mono_on hi hg measurableSet_Ioi
    intro x hx
    have hx0 : 0 < x := hT.trans hx
    have h3 : 0 ≤ 3 / (4 * a ^ 2 * x ^ 4) := by positivity
    have he := exp_pos (-a * x ^ 2)
    nlinarith
  rw [hint] at hle
  refine le_trans (le_of_eq ?_) hle
  have hT' := hT.ne'
  have ha' := ha.ne'
  unfold K
  field_simp
  ring

/-- PROVED. The exact statement of the MEDIUM LEAF `S16LargeNumeric.gaussTail_lower`: P0014
page 42, display 4.40, from below. The density is at least log(q T / 2 pi) / 2 pi on (T, oo),
and the Gaussian tail is bounded below by `gauss_tail_lower`. -/
theorem gaussTail_lower_proved (q : ℕ) [NeZero q] (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    exp (-(0.1065 / (π * δ) ^ 2) * T ^ 2) * (log (q * T / (2 * π)) / (2 * π)) *
        ((1 - 1 / (2 * (0.1065 / (π * δ) ^ 2) * T ^ 2)) / (2 * (0.1065 / (π * δ) ^ 2) * T)) ≤
      TailIntegral123.gaussianTailIntegral q δ T := by
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hTδ : 4 * π ^ 2 * |δ| ≤ T := (le_max_left _ _).trans hT
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hpd : 0 < (π * δ) ^ 2 := by positivity
  set a : ℝ := 0.1065 / (π * δ) ^ 2 with ha_def
  have ha : 0 < a := by positivity
  -- a T^2 is at least 1
  have haT : 1 ≤ a * T ^ 2 := by
    have h16 : (4 * π ^ 2 * |δ|) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) hTδ 2
    have e16 : (4 * π ^ 2 * |δ|) ^ 2 = 16 * π ^ 2 * (π * δ) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]
      ring
    have hpi : (9 : ℝ) ≤ π ^ 2 := by
      have := pi_gt_three
      nlinarith
    have h1 : (π * δ) ^ 2 ≤ 0.1065 * T ^ 2 := by nlinarith
    rw [ha_def, div_mul_eq_mul_div, le_div_iff₀ hpd]
    linarith
  -- the main density at T and the density on the tail
  have hm0 : 0 ≤ log (q * T / (2 * π)) / (2 * π) := by
    have h1 : (1 : ℝ) ≤ q * T / (2 * π) := by
      rw [le_div_iff₀ (by positivity)]
      have := pi_le_four
      nlinarith
    exact div_nonneg (log_nonneg h1) (by positivity)
  have hD : ∀ t, T ≤ t →
      log (q * T / (2 * π)) / (2 * π) ≤ TailIntegral123.countDensity q t := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have hmono : log (q * T / (2 * π)) ≤ log (q * t / (2 * π)) := by
      apply log_le_log (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left ht (by linarith)
    have h4 : 0 ≤ 1 / (4 * t) := by positivity
    have e : log (q * t / (2 * π)) / (2 * π) = 1 / (2 * π) * log (q * t / (2 * π)) := by ring
    have hdiv : log (q * T / (2 * π)) / (2 * π) ≤ log (q * t / (2 * π)) / (2 * π) :=
      div_le_div_of_nonneg_right hmono (by positivity)
    unfold TailIntegral123.countDensity
    linarith
  -- integrability of the Gaussian branch against the density
  have hb : ∀ t, T ≤ t → |TailIntegral123.countDensity q t| ≤ ((q : ℝ) + 8) * t ^ 2 :=
    fun t ht => Prep1121TailRepair.countDensity_bound q (hT1.trans ht)
  have h0 := (Prep1121TailRepair.integrable_env_mul 0 hT1 _
    (Prep1121TailRepair.continuousOn_countDensity q hT1) hb).1
  have hδI := (Prep1121TailRepair.integrable_env_mul δ hT1 _
    (Prep1121TailRepair.continuousOn_countDensity q hT1) hb).1
  have hgD : IntegrableOn (fun t => exp (-0.1065 * (t / (π * |δ|)) ^ 2) *
      TailIntegral123.countDensity q t) (Set.Ioi T) := by
    have := hδI.sub h0
    refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply, Prep1121TailRepair.tailEnv, hδ, ite_false, ite_true]
    ring
  have hexp : ∀ t : ℝ, exp (-0.1065 * (t / (π * |δ|)) ^ 2) = exp (-a * t ^ 2) := by
    intro t
    congr 1
    rw [ha_def, div_pow, mul_pow, sq_abs, mul_pow]
    ring
  have hg : IntegrableOn (fun t : ℝ => exp (-a * t ^ 2)) (Set.Ioi T) :=
    (integrable_exp_neg_mul_sq ha).integrableOn
  have hmono : (∫ t in Set.Ioi T, exp (-a * t ^ 2) * (log (q * T / (2 * π)) / (2 * π))) ≤
      ∫ t in Set.Ioi T, exp (-0.1065 * (t / (π * |δ|)) ^ 2) *
        TailIntegral123.countDensity q t := by
    apply setIntegral_mono_on (hg.mul_const _) hgD measurableSet_Ioi
    intro t ht
    rw [hexp t]
    exact mul_le_mul_of_nonneg_left (hD t ht.le) (exp_pos _).le
  rw [integral_mul_const] at hmono
  have hG := gauss_tail_lower ha hT0 haT
  unfold TailIntegral123.gaussianTailIntegral
  rw [if_neg hδ]
  refine le_trans ?_ hmono
  have hstep := mul_le_mul_of_nonneg_right hG hm0
  refine le_trans (le_of_eq ?_) hstep
  ring

/-- Match check: the proved statement has exactly the type of the MEDIUM LEAF. -/
example : type_of% @S16LargeNumeric.gaussTail_lower = type_of% @gaussTail_lower_proved := rfl

end LeanLab.HelfgottMajor.S16GaussTail

