module

public import LeanLab.HelfgottMajor.S16LargeCount

/-!
S16 large side unit, step CLOUD-S16-large-env, built on branch large-closed-p9. Proof of the
MEDIUM LEAF `S16LargeCount.bookEnv_integrable`: the function phi of book Part IV draft of
2020-04-01, Lemma 16.14, display 16.34, page 437, times the zero density, is integrable on
(T, oo) for T >= max(4 pi abs delta, 40).

Route, AI written, differing from the leaf note in that it does not use `bookEnv_antitone`:
* `ups_gt_one`, `ups_mono`: the function upsilon of display 15.3 exceeds 1 and is monotone.
* `E_ge`: with u = upsilon(r) and s = sqrt(u^2 - 1) one has r = 2 u s,
  arccos(1/u) = arctan s >= sin(arctan s) = s / u, so
  E(r) >= s/(2u) - (u - 1)/(2 u s) = (u - 1)/(2 s) >= (1 - 1/u)/2 >= (1 - 1/upsilon(r0))/2
  for r >= r0 > 0. This is a crude positive floor for E of display 15.2, enough for finiteness.
* `bookEnv_integrable_S16`: phi(t) <= 2 sqrt(2 pi) e^(- c t) with c the floor at
  r0 = T / (pi delta)^2, the density lies between 0 and q t + 1, and
  q t + 1 <= (2 q / c + 1) e^(c t / 2); domination by a multiple of e^(- (c/2) t).

AI wrote this Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor.S16EnvProof
open Real MeasureTheory
open LeanLab.HelfgottMajor.S16LargeSide

/-- PROVED. The function upsilon of book display 15.3 exceeds 1 at r above 0. -/
theorem ups_gt_one {r : ℝ} (hr : 0 < r) : 1 < BookE.ups r := by
  unfold BookE.ups
  have hw : 1 < √(1 + r ^ 2) := by
    rw [lt_sqrt (by norm_num)]
    nlinarith
  rw [lt_sqrt (by norm_num)]
  linarith

/-- PROVED. The function upsilon of book display 15.3 is monotone on r >= 0. -/
theorem ups_mono {r0 r : ℝ} (h0 : 0 ≤ r0) (h : r0 ≤ r) : BookE.ups r0 ≤ BookE.ups r := by
  unfold BookE.ups
  have h2 : r0 ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ h0 h 2
  apply sqrt_le_sqrt
  have h3 : √(1 + r0 ^ 2) ≤ √(1 + r ^ 2) := sqrt_le_sqrt (by linarith)
  linarith

/-- PROVED. A positive floor for E of book display 15.2: for r >= r0 > 0,
E(r) >= (1 - 1/upsilon(r0))/2. From arctan s >= sin(arctan s) = s / sqrt(1 + s^2). -/
theorem E_ge {r0 r : ℝ} (h0 : 0 < r0) (h : r0 ≤ r) :
    (1 - 1 / BookE.ups r0) / 2 ≤ BookE.E r := by
  have hr : 0 < r := lt_of_lt_of_le h0 h
  have hu0 : 1 < BookE.ups r0 := ups_gt_one h0
  have hu : 1 < BookE.ups r := ups_gt_one hr
  have hmono : BookE.ups r0 ≤ BookE.ups r := ups_mono h0.le h
  have hE : BookE.E r = arccos (1 / BookE.ups r) / 2 - (BookE.ups r - 1) / r := rfl
  have hw0 : (0 : ℝ) ≤ √(1 + r ^ 2) := sqrt_nonneg _
  have hw2 : √(1 + r ^ 2) ^ 2 = 1 + r ^ 2 := sq_sqrt (by positivity)
  have hu2 : BookE.ups r ^ 2 = (1 + √(1 + r ^ 2)) / 2 := by
    unfold BookE.ups
    exact sq_sqrt (by positivity)
  generalize BookE.ups r = u at *
  generalize √(1 + r ^ 2) = w at *
  have hs2 : √(u ^ 2 - 1) ^ 2 = u ^ 2 - 1 := sq_sqrt (by nlinarith)
  have hs0 : 0 < √(u ^ 2 - 1) := sqrt_pos.mpr (by nlinarith)
  have hacos : arccos (1 / u) = arctan √(u ^ 2 - 1) := BookE.arccos_inv hu.le
  have hsqu : √(1 + √(u ^ 2 - 1) ^ 2) = u := by
    rw [hs2]
    have : 1 + (u ^ 2 - 1) = u ^ 2 := by ring
    rw [this]
    exact sqrt_sq (by linarith)
  have hsin : √(u ^ 2 - 1) / u ≤ arctan √(u ^ 2 - 1) := by
    have h1 := Real.sin_arctan √(u ^ 2 - 1)
    rw [hsqu] at h1
    rw [← h1]
    exact Real.sin_le (Real.arctan_nonneg.mpr hs0.le)
  generalize √(u ^ 2 - 1) = s at *
  have hw : w = 2 * u ^ 2 - 1 := by linarith
  have hrus : r = 2 * u * s := by
    have h1 : r ^ 2 = (2 * u * s) ^ 2 := by
      have : r ^ 2 = w ^ 2 - 1 := by linarith
      rw [this, hw]
      have : (2 * u * s) ^ 2 = 4 * u ^ 2 * s ^ 2 := by ring
      rw [this, hs2]
      ring
    exact (sq_eq_sq₀ hr.le (by positivity)).mp h1
  have hu_pos : 0 < u := by linarith
  have hsu : s ≤ u := by nlinarith
  rw [hE, hacos, hrus]
  have hkey : s / u / 2 - (u - 1) / (2 * u * s) = (u - 1) / (2 * s) := by
    field_simp
    nlinarith
  have h3 : (u - 1) / (2 * u) ≤ (u - 1) / (2 * s) :=
    div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
  have h4 : (u - 1) / (2 * u) = (1 - 1 / u) / 2 := by
    field_simp
  have h5 : 1 / u ≤ 1 / BookE.ups r0 := one_div_le_one_div_of_le (by linarith) hmono
  linarith

/-- PROVED. The exact statement of the MEDIUM LEAF `S16LargeCount.bookEnv_integrable`: book
Part IV, Lemma 16.14, page 437, displays 16.35 and 16.36 at c = 0, finiteness only. -/
theorem bookEnv_integrable_S16 (q : ℕ) [NeZero q] (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π * |δ|) 40 ≤ T) :
    IntegrableOn (fun t => bookEnv δ t * TailIntegral123.countDensity q t) (Set.Ioi T) := by
  have hT40 : (40 : ℝ) ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hpd : 0 < (π * δ) ^ 2 := by have := pi_pos; positivity
  have hr0 : 0 < T / (π * δ) ^ 2 := div_pos hT0 hpd
  have hu0 : 1 < BookE.ups (T / (π * δ) ^ 2) := ups_gt_one hr0
  set c : ℝ := (1 - 1 / BookE.ups (T / (π * δ) ^ 2)) / 2 with hc
  have hc0 : 0 < c := by
    have : 1 / BookE.ups (T / (π * δ) ^ 2) < 1 := by
      rw [div_lt_one (by linarith)]
      exact hu0
    rw [hc]
    linarith
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hpi3 : 3 < π := pi_gt_three
  have hpi4 : π < 4 := pi_lt_four
  have hs0 : 0 ≤ √(2 * π) := sqrt_nonneg _
  have hmeas : Measurable (fun t => bookEnv δ t * TailIntegral123.countDensity q t) := by
    unfold bookEnv TailIntegral123.countDensity BookE.E BookE.ups
    have hcos : Measurable arccos := Real.continuous_arccos.measurable
    have hsq : Measurable Real.sqrt := Real.continuous_sqrt.measurable
    apply Measurable.mul
    · apply Measurable.mul
      · apply Measurable.mul
        · exact measurable_const.add (measurable_const.div measurable_id)
        · exact measurable_const.mul
            (measurable_const.min ((hsq.comp measurable_id).div measurable_const))
      · apply Real.measurable_exp.comp
        apply Measurable.mul _ measurable_id
        apply Measurable.neg
        have hr : Measurable (fun t : ℝ => t / (π * δ) ^ 2) := measurable_id.div measurable_const
        have hups : Measurable (fun t : ℝ => √((1 + √(1 + (t / (π * δ) ^ 2) ^ 2)) / 2)) :=
          hsq.comp ((measurable_const.add
            (hsq.comp (measurable_const.add (hr.pow_const 2)))).div_const 2)
        exact ((hcos.comp (measurable_const.div hups)).div_const 2).sub
          ((hups.sub measurable_const).div hr)
    · exact (measurable_const.mul (Real.measurable_log.comp
        ((measurable_const.mul measurable_id).div_const _))).add
        (measurable_const.div (measurable_const.mul measurable_id))
  have hg : IntegrableOn (fun t : ℝ => 2 * √(2 * π) * (2 * q / c + 1) * exp (-(c / 2) * t))
      (Set.Ioi T) :=
    (exp_neg_integrableOn_Ioi T (by positivity : 0 < c / 2)).const_mul _
  refine Integrable.mono' hg hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall ?_)
  intro t ht
  have htT : T < t := ht
  have ht0 : 0 < t := by linarith
  have hE : c ≤ BookE.E (t / (π * δ) ^ 2) :=
    E_ge hr0 (div_le_div_of_nonneg_right htT.le hpd.le)
  have hnn : 0 ≤ bookEnv δ t := S16LargeCount.bookEnv_nonneg δ ht0
  have hexp : exp (-BookE.E (t / (π * δ) ^ 2) * t) ≤ exp (-c * t) := by
    apply exp_le_exp.mpr
    nlinarith
  have hmin0 : 0 ≤ min 1 (√t / (2 * π * |δ|)) := le_min zero_le_one (by positivity)
  have hmin1 : min 1 (√t / (2 * π * |δ|)) ≤ 1 := min_le_left _ _
  have h56 : 1 + 5.6 / t ≤ 2 := by
    have : 5.6 / t ≤ 1 := by
      rw [div_le_one ht0]
      linarith
    linarith
  have h56' : 0 ≤ 1 + 5.6 / t := by positivity
  have henv : bookEnv δ t ≤ 2 * √(2 * π) * exp (-c * t) := by
    unfold bookEnv
    have h1 : (1 + 5.6 / t) * (√(2 * π) * min 1 (√t / (2 * π * |δ|))) ≤ 2 * √(2 * π) := by
      have : √(2 * π) * min 1 (√t / (2 * π * |δ|)) ≤ √(2 * π) := by nlinarith
      have h0 : 0 ≤ √(2 * π) * min 1 (√t / (2 * π * |δ|)) := mul_nonneg hs0 hmin0
      nlinarith
    exact mul_le_mul h1 hexp (exp_pos _).le (by positivity)
  have hx1 : 1 ≤ (q : ℝ) * t / (2 * π) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hlog0 : 0 ≤ log ((q : ℝ) * t / (2 * π)) := log_nonneg hx1
  have hlog1 : log ((q : ℝ) * t / (2 * π)) ≤ (q : ℝ) * t := by
    have h1 := log_le_sub_one_of_pos (by positivity : 0 < (q : ℝ) * t / (2 * π))
    have h2 : (q : ℝ) * t / (2 * π) ≤ (q : ℝ) * t := by
      apply div_le_self (by positivity)
      linarith
    linarith
  have hdnn : 0 ≤ TailIntegral123.countDensity q t := by
    unfold TailIntegral123.countDensity
    positivity
  have hdle : TailIntegral123.countDensity q t ≤ (q : ℝ) * t + 1 := by
    unfold TailIntegral123.countDensity
    have h1 : 1 / (2 * π) * log ((q : ℝ) * t / (2 * π)) ≤ log ((q : ℝ) * t / (2 * π)) := by
      have : 1 / (2 * π) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      nlinarith
    have h2 : 1 / (4 * t) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  have hexp2 : (q : ℝ) * t + 1 ≤ (2 * q / c + 1) * exp (c / 2 * t) := by
    have h1 : c / 2 * t + 1 ≤ exp (c / 2 * t) := add_one_le_exp _
    have h2 : (1 : ℝ) ≤ exp (c / 2 * t) := by
      have : 0 ≤ c / 2 * t := by positivity
      linarith
    have h3 : t ≤ 2 / c * exp (c / 2 * t) := by
      have : t = 2 / c * (c / 2 * t) := by field_simp
      have h4 : 2 / c * (c / 2 * t) ≤ 2 / c * exp (c / 2 * t) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have h5 : (q : ℝ) * t ≤ q * (2 / c * exp (c / 2 * t)) :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    have h6 : (2 * (q : ℝ) / c + 1) * exp (c / 2 * t) =
        q * (2 / c * exp (c / 2 * t)) + exp (c / 2 * t) := by ring
    linarith
  have hcomb : exp (-c * t) * exp (c / 2 * t) = exp (-(c / 2) * t) := by
    rw [← exp_add]
    congr 1
    ring
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn hdnn)]
  calc bookEnv δ t * TailIntegral123.countDensity q t
      ≤ (2 * √(2 * π) * exp (-c * t)) * ((2 * q / c + 1) * exp (c / 2 * t)) :=
        mul_le_mul henv (hdle.trans hexp2) hdnn (by positivity)
    _ = 2 * √(2 * π) * (2 * q / c + 1) * exp (-(c / 2) * t) := by
        rw [← hcomb]
        ring

/-- Match check: the proof has exactly the type of the MEDIUM LEAF it proves. -/
example : type_of% @S16LargeCount.bookEnv_integrable =
    type_of% @bookEnv_integrable_S16 := rfl

end LeanLab.HelfgottMajor.S16EnvProof

