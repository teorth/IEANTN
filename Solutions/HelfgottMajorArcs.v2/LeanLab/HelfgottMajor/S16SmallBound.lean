module

public import LeanLab.HelfgottMajor.S16LargeSide

/-!
S16 large side unit, third pass, built on S16LargeSide, branch large-side-p5. Proof of the EASY
LEAF `S16LargeSide.small_bound_zero_shift`, and more: for every delta and T at least
max(4 pi^2 abs delta, 100) the small side allowance of P0014 Theorem 3.1, display 3.3, page 10,
`S11TailSplit.smallBound`, is at most 10^(-6) times the exponential tail integral of display
4.35, page 41. So the small side costs nothing against the budget of Lemma 4.5.

* `smallEnv_le_exp`: the majorant of display 3.3 is at most 10^(-9) e^(-0.1598 t) for
  t at least max(4 pi^2 abs delta, 100), since pi/4 - 0.1598 - 0.12 is above 0.505 and e^(-50)
  is below 2^(-50).
* `bookError_le_mainDensity`: the book error 0.15 log(q T) + 3.389 is at most 20 times the main
  density log(q T / 2 pi) / 2 pi for T at least 100.
* `expTail_ge`: the exponential tail integral is at least 0.8 e^(-0.1598 T) times the main
  density at T, from the piece of the integral over (T, T + 1].
* `smallBound_le_expTail`: smallBound is at most 10^(-6) expTail.
* `small_bound_zero_shift_proved`: the exact statement of the LEAF, rfl check.

No unproved step. AI wrote this Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor.S16SmallBound
open Real MeasureTheory LeanLab.HelfgottArcs
open LeanLab.HelfgottMajor.S11TailSplit

/-- PROVED. e^(-50) is at most 2^(-50), since e is at least 2. -/
theorem exp_neg_50_le : exp (-50) ≤ 1 / 2 ^ 50 := by
  have h2 : (2 : ℝ) ≤ exp 1 := by
    have := add_one_le_exp (1 : ℝ)
    linarith
  have h : (2 : ℝ) ^ 50 ≤ exp 50 := by
    have e : exp 50 = exp 1 ^ 50 := by
      rw [← exp_nat_mul]
      norm_num
    rw [e]
    exact pow_le_pow_left₀ (by norm_num) h2 50
  rw [exp_neg, one_div]
  exact inv_anti₀ (by positivity) h

/-- PROVED. P0014 display 3.3, page 10, against display 4.34, page 41: the majorant
e^(pi/2) (sqrt t + 2 pi^(3/2) abs delta) e^(- pi t / 4) / 2 is at most 10^(-9) e^(-0.1598 t)
for t at least max(4 pi^2 abs delta, 100). -/
theorem smallEnv_le_exp (δ : ℝ) {t : ℝ} (ht : 100 ≤ t) (h4 : 4 * π ^ 2 * |δ| ≤ t) :
    smallEnv δ t ≤ 1 / 10 ^ 9 * exp (-0.1598 * t) := by
  have ht0 : 0 < t := by linarith
  rw [S11TailSmallProofs.smallEnv_eq δ ht0]
  have hs : sqrt t ≤ 4 * exp (0.06 * t) := by
    have h := S11TailSmallProofs.sqrt_le_exp (t / 10) (by positivity)
    have e : sqrt t = sqrt 10 * sqrt (t / 10) := by
      rw [← sqrt_mul (by norm_num)]
      congr 1
      ring
    have h10 : sqrt 10 ≤ 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have e2 : exp (0.6 * (t / 10)) = exp (0.06 * t) := by
      congr 1
      ring
    rw [e, ← e2]
    exact mul_le_mul h10 h (sqrt_nonneg _) (by norm_num)
  have he12 : exp (0.06 * t) * exp (0.06 * t) = exp (0.12 * t) := by
    rw [← exp_add]
    congr 1
    ring
  have he6 : exp (0.06 * t) ≤ exp (0.12 * t) := exp_le_exp.mpr (by linarith)
  have hp6 := exp_pos (0.06 * t)
  have hs0 := sqrt_nonneg t
  have ht16 : t ≤ 16 * exp (0.12 * t) := by
    have hsq : sqrt t * sqrt t = t := mul_self_sqrt ht0.le
    have hmul : sqrt t * sqrt t ≤ (4 * exp (0.06 * t)) * (4 * exp (0.06 * t)) :=
      mul_le_mul hs hs hs0 (by positivity)
    calc t = sqrt t * sqrt t := hsq.symm
      _ ≤ (4 * exp (0.06 * t)) * (4 * exp (0.06 * t)) := hmul
      _ = 16 * (exp (0.06 * t) * exp (0.06 * t)) := by ring
      _ = _ := by rw [he12]
  have hpi1 : (1 : ℝ) ≤ π := by
    have := pi_gt_three
    linarith
  have hpow : π ^ ((3 : ℝ) / 2) ≤ π ^ 2 := by
    have h := rpow_le_rpow_of_exponent_le hpi1 (by norm_num : (3 : ℝ) / 2 ≤ 2)
    rwa [rpow_two] at h
  have hd0 : 0 ≤ |δ| := abs_nonneg δ
  have hδt : 2 * π ^ ((3 : ℝ) / 2) * |δ| ≤ t := by
    have h1 : 2 * π ^ ((3 : ℝ) / 2) * |δ| ≤ 2 * π ^ 2 * |δ| := by
      apply mul_le_mul_of_nonneg_right _ hd0
      linarith
    have h2 : 0 ≤ π ^ 2 * |δ| := by positivity
    linarith
  have hsum : sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ| ≤ 20 * exp (0.12 * t) := by linarith
  have hpi : exp (π / 2) ≤ 8 := by
    have h1 : π / 2 ≤ 2 := by
      have := pi_le_four
      linarith
    have h2 : exp 2 ≤ 8 := by
      have e : exp 2 = exp 1 ^ 2 := by
        rw [← exp_nat_mul]
        norm_num
      rw [e]
      have h9 := exp_one_lt_d9
      have hp := exp_pos 1
      nlinarith
    exact (exp_le_exp.mpr h1).trans h2
  have hsplit : exp (-(π / 4) * t) ≤ exp (-0.12 * t) * (exp (-50) * exp (-0.1598 * t)) := by
    rw [← exp_add, ← exp_add]
    apply exp_le_exp.mpr
    have hp := pi_gt_d2
    have h3 : 3.14 / 4 * t ≤ π / 4 * t := by
      apply mul_le_mul_of_nonneg_right _ ht0.le
      linarith
    linarith
  have h50 := exp_neg_50_le
  have he : exp (0.12 * t) * exp (-0.12 * t) = 1 := by
    rw [← exp_add, show 0.12 * t + -0.12 * t = 0 by ring, exp_zero]
  have hE := exp_pos (-0.1598 * t)
  have hp2 := exp_pos (π / 2)
  have hc0 : 0 ≤ 2 * π ^ ((3 : ℝ) / 2) * |δ| := by positivity
  calc exp (π / 2) / 2 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) * exp (-(π / 4) * t)
      ≤ 8 / 2 * (20 * exp (0.12 * t)) *
          (exp (-0.12 * t) * (exp (-50) * exp (-0.1598 * t))) := by
        gcongr
    _ = 80 * (exp (0.12 * t) * exp (-0.12 * t)) * exp (-50) * exp (-0.1598 * t) := by ring
    _ = 80 * exp (-50) * exp (-0.1598 * t) := by rw [he]; ring
    _ ≤ 80 * (1 / 2 ^ 50) * exp (-0.1598 * t) := by gcongr
    _ ≤ 1 / 10 ^ 9 * exp (-0.1598 * t) := by
        apply mul_le_mul_of_nonneg_right _ hE.le
        norm_num

/-- PROVED. P0014 display 4.26, page 38, against display 4.35, page 41: for q at least 1 and
T at least 100 the error 0.15 log(q T) + 3.389 of the book count is at most 20 times the main
density log(q T / 2 pi) / 2 pi, which is nonnegative. -/
theorem bookError_le_mainDensity (q : ℕ) [NeZero q] {T : ℝ} (hT : 100 ≤ T) :
    ZeroCount1623.bookError q T ≤ 20 * Prep1121TailRepair.mainDensity q T ∧
      0 ≤ Prep1121TailRepair.mainDensity q T := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hT0 : 0 < T := by linarith
  have hqT : (64 : ℝ) ≤ q * T := by nlinarith
  have hL : 6 * log 2 ≤ log (q * T) := by
    have h64 : (2 : ℝ) ^ 6 = 64 := by norm_num
    have h : log ((2 : ℝ) ^ 6) ≤ log (q * T) := log_le_log (by norm_num) (by linarith)
    rw [log_pow] at h
    norm_num at h
    linarith
  have h2pi : log (2 * π) ≤ 3 * log 2 := by
    have h8 : (2 : ℝ) ^ 3 = 8 := by norm_num
    have hp4 := pi_le_four
    have h : log (2 * π) ≤ log ((2 : ℝ) ^ 3) := log_le_log (by positivity) (by linarith)
    rw [log_pow] at h
    norm_num at h
    linarith
  have e : log (q * T / (2 * π)) = log (q * T) - log (2 * π) :=
    log_div (by positivity) (by positivity)
  have hl2 := log_two_gt_d9
  have hl2' := log_two_lt_d9
  have hpi := pi_lt_d2
  have hpi0 := pi_pos
  have hA : 2 ≤ log (q * T) - log (2 * π) := by linarith
  have hc : (10 : ℝ) / 63 ≤ 1 / (2 * π) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have h1 : (10 : ℝ) / 63 * (log (q * T) - log (2 * π)) ≤
      1 / (2 * π) * (log (q * T) - log (2 * π)) :=
    mul_le_mul_of_nonneg_right hc (by linarith)
  have key : 0.15 * log (q * T) + 3.389 ≤
      20 * ((10 : ℝ) / 63 * (log (q * T) - log (2 * π))) := by
    linarith only [hL, h2pi, hl2]
  have hP : (0 : ℝ) ≤ (10 : ℝ) / 63 * (log (q * T) - log (2 * π)) :=
    mul_nonneg (by norm_num) (by linarith)
  unfold ZeroCount1623.bookError Prep1121TailRepair.mainDensity
  rw [e]
  constructor
  · exact key.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
  · exact hP.trans h1

/-- PROVED. P0014 display 4.35, page 41: the exponential tail integral is at least
0.8 e^(-0.1598 T) times the main density at T, from its piece over (T, T + 1]. Also it is
nonnegative. -/
theorem expTail_ge (q : ℕ) [NeZero q] {T : ℝ} (hT : 100 ≤ T) :
    0.8 * (exp (-0.1598 * T) * Prep1121TailRepair.mainDensity q T) ≤
      TailIntegral123.expTailIntegral q T := by
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  obtain ⟨-, hm0⟩ := bookError_le_mainDensity q hT
  have hb : ∀ t, T ≤ t → |TailIntegral123.countDensity q t| ≤ ((q : ℝ) + 8) * t ^ 2 :=
    fun t ht => Prep1121TailRepair.countDensity_bound q (hT1.trans ht)
  have h0 := (Prep1121TailRepair.integrable_env_mul 0 hT1 _
    (Prep1121TailRepair.continuousOn_countDensity q hT1) hb).1
  have e0 : (fun t => Prep1121TailRepair.tailEnv 0 t * TailIntegral123.countDensity q t) =
      fun t => exp (-0.1598 * t) * TailIntegral123.countDensity q t := by
    funext t
    simp [Prep1121TailRepair.tailEnv]
  rw [e0] at h0
  -- the density dominates the main density at T on the tail
  have hD : ∀ t, T ≤ t → Prep1121TailRepair.mainDensity q T ≤ TailIntegral123.countDensity q t := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have e : TailIntegral123.countDensity q t =
        Prep1121TailRepair.mainDensity q t + 1 / (4 * t) := rfl
    have hmono : Prep1121TailRepair.mainDensity q T ≤ Prep1121TailRepair.mainDensity q t := by
      unfold Prep1121TailRepair.mainDensity
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply log_le_log (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h4 : 0 ≤ 1 / (4 * t) := by positivity
    rw [e]
    linarith
  have hnn : ∀ t, T < t → 0 ≤ exp (-0.1598 * t) * TailIntegral123.countDensity q t :=
    fun t ht => mul_nonneg (exp_pos _).le (hm0.trans (hD t ht.le))
  have hsub : Set.Ioc T (T + 1) ⊆ Set.Ioi T := fun t ht => ht.1
  have hmono : (∫ t in Set.Ioc T (T + 1), exp (-0.1598 * t) * TailIntegral123.countDensity q t) ≤
      ∫ t in Set.Ioi T, exp (-0.1598 * t) * TailIntegral123.countDensity q t := by
    apply setIntegral_mono_set h0
    · exact (ae_restrict_mem measurableSet_Ioi).mono (fun t ht => hnn t ht)
    · exact Filter.Eventually.of_forall hsub
  have hconst : ∀ t ∈ Set.Ioc T (T + 1),
      exp (-0.1598 * (T + 1)) * Prep1121TailRepair.mainDensity q T ≤
        exp (-0.1598 * t) * TailIntegral123.countDensity q t := by
    intro t ht
    apply mul_le_mul _ (hD t ht.1.le) hm0 (exp_pos _).le
    apply exp_le_exp.mpr
    nlinarith [ht.2]
  have hlow := setIntegral_ge_of_const_le_real (μ := volume) measurableSet_Ioc
    (by simp) hconst (h0.mono_set hsub)
  have hvol : volume.real (Set.Ioc T (T + 1)) = 1 := by
    rw [Real.volume_real_Ioc_of_le (by linarith)]
    ring
  rw [hvol, mul_one] at hlow
  have hexp : 0.8 * exp (-0.1598 * T) ≤ exp (-0.1598 * (T + 1)) := by
    have e : exp (-0.1598 * (T + 1)) = exp (-0.1598 * T) * exp (-0.1598) := by
      rw [← exp_add]
      congr 1
      ring
    have h1 := add_one_le_exp (-0.1598 : ℝ)
    have hp := exp_pos (-0.1598 * T)
    rw [e]
    nlinarith
  unfold TailIntegral123.expTailIntegral
  calc 0.8 * (exp (-0.1598 * T) * Prep1121TailRepair.mainDensity q T)
      = 0.8 * exp (-0.1598 * T) * Prep1121TailRepair.mainDensity q T := by ring
    _ ≤ exp (-0.1598 * (T + 1)) * Prep1121TailRepair.mainDensity q T :=
        mul_le_mul_of_nonneg_right hexp hm0
    _ ≤ _ := hlow
    _ ≤ _ := hmono

/-- PROVED. P0014 Theorem 3.1, display 3.3, page 10, against display 4.35, page 41: for every
delta and T at least max(4 pi^2 abs delta, 100) the small side allowance
`S11TailSplit.smallBound` is at most 10^(-6) times the exponential tail integral. -/
theorem smallBound_le_expTail (q : ℕ) [NeZero q] (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    smallBound q δ T ≤ 1 / 10 ^ 6 * TailIntegral123.expTailIntegral q T := by
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hTδ : 4 * π ^ 2 * |δ| ≤ T := (le_max_left _ _).trans hT
  have hT1 : (1 : ℝ) ≤ T := by linarith
  obtain ⟨hbe, hm0⟩ := bookError_le_mainDensity q hT100
  have hX := expTail_ge q hT100
  have hb : ∀ t, T ≤ t → |TailIntegral123.countDensity q t| ≤ ((q : ℝ) + 8) * t ^ 2 :=
    fun t ht => Prep1121TailRepair.countDensity_bound q (hT1.trans ht)
  have h0 := (Prep1121TailRepair.integrable_env_mul 0 hT1 _
    (Prep1121TailRepair.continuousOn_countDensity q hT1) hb).1
  have e0 : (fun t => Prep1121TailRepair.tailEnv 0 t * TailIntegral123.countDensity q t) =
      fun t => exp (-0.1598 * t) * TailIntegral123.countDensity q t := by
    funext t
    simp [Prep1121TailRepair.tailEnv]
  rw [e0] at h0
  have h3 := S11TailSmallProofs.integrable_smallEnv_mul δ hT1 _
    (Prep1121TailRepair.continuousOn_countDensity q hT1) hb
  have hDnn : ∀ t, T < t → 0 ≤ TailIntegral123.countDensity q t := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have e : TailIntegral123.countDensity q t =
        Prep1121TailRepair.mainDensity q t + 1 / (4 * t) := rfl
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
    have hmono : Prep1121TailRepair.mainDensity q T ≤ Prep1121TailRepair.mainDensity q t := by
      unfold Prep1121TailRepair.mainDensity
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply log_le_log (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h4 : 0 ≤ 1 / (4 * t) := by positivity
    rw [e]
    linarith
  have hI : (∫ t in Set.Ioi T, smallEnv δ t * TailIntegral123.countDensity q t) ≤
      1 / 10 ^ 9 * TailIntegral123.expTailIntegral q T := by
    unfold TailIntegral123.expTailIntegral
    rw [← integral_const_mul]
    apply setIntegral_mono_on h3 (h0.const_mul _) measurableSet_Ioi
    intro t ht
    have h := smallEnv_le_exp δ (hT100.trans ht.le) (hTδ.trans ht.le)
    have := mul_le_mul_of_nonneg_right h (hDnn t ht)
    linarith
  have hE0 : 0 ≤ ZeroCount1623.bookError q T := by
    unfold ZeroCount1623.bookError
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
    have : 0 ≤ log ((q : ℝ) * T) := log_nonneg (by nlinarith)
    linarith
  have hsT := smallEnv_le_exp δ hT100 hTδ
  have hexp := exp_pos (-0.1598 * T)
  have hB : smallEnv δ T * ZeroCount1623.bookError q T ≤
      1 / 10 ^ 7 * TailIntegral123.expTailIntegral q T := by
    have hmm := mul_nonneg hexp.le hm0
    calc smallEnv δ T * ZeroCount1623.bookError q T
        ≤ (1 / 10 ^ 9 * exp (-0.1598 * T)) * (20 * Prep1121TailRepair.mainDensity q T) :=
          mul_le_mul hsT hbe hE0 (by positivity)
      _ = 1 / 40000000 * (0.8 * (exp (-0.1598 * T) * Prep1121TailRepair.mainDensity q T)) := by
          ring
      _ ≤ _ := by linarith
  have hXnn : 0 ≤ TailIntegral123.expTailIntegral q T :=
    le_trans (by have := mul_nonneg hexp.le hm0; linarith) hX
  unfold smallBound
  linarith

/-- PROVED. The exact statement of the EASY LEAF `S16LargeSide.small_bound_zero_shift`: at
delta = 0 the small side allowance of display 3.3 is at most 4.226 times the exponential tail
integral of P0014 display 4.35, page 41, for T at least 100. -/
theorem small_bound_zero_shift_proved (q : ℕ) [NeZero q] (T : ℝ) (hT : 100 ≤ T) :
    smallBound q 0 T ≤ 4.226 * TailIntegral123.expTailIntegral q T := by
  have h := smallBound_le_expTail q 0 T (by
    rw [abs_zero, mul_zero]
    exact max_le (by linarith) hT)
  have hX := expTail_ge q hT
  obtain ⟨-, hm0⟩ := bookError_le_mainDensity q hT
  have hmm := mul_nonneg (exp_pos (-0.1598 * T)).le hm0
  linarith

/-- Match check: the proved statement has exactly the type of the EASY LEAF. -/
example : type_of% @S16LargeSide.small_bound_zero_shift =
    type_of% @small_bound_zero_shift_proved := rfl

end LeanLab.HelfgottMajor.S16SmallBound

