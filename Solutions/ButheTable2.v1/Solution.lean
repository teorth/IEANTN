/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Nodes.Buthe.v1.Conclusions
import IEANTN.Nodes.ButheNumerics.v1.Conclusions
import IEANTN.Nodes.ButheTable2.v1.Conclusions
import Stieltjes
import BasepointCert

/-!
# Solution: `ButheTable2.v1`

Proves `ButheTable2.v1.challenge_table_2_interval_bounds`, establishing all 31 dyadic rows (62
upper and lower bounds) of Jan Büthe's Table 2 (`Buthe.v1.table_2_interval_bounds`) directly from
`ButheNumerics.v1.eq_6_2` and `Buthe.v1.table_1_interval_bounds`, without relying on the paper's
false integral bound (6.14).

The proof combines:
* Exact Stieltjes partial summation (`Stieltjes.li_sub_riemannPi_eq`) at basepoint `a = 100`.
* Kernel-certified basepoint bound `|C_100| ≤ 1` and integral upper bound
  `∫_{100}^x dt / (√t log² t) ≤ G₃(x)` for `x ≥ e¹⁶` (`BasepointCert`).
* Cumulative piecewise integration across all 31 Table 1 intervals `[x_k, x_{k+1}] ⊆ [x_k, 2 x_k]`
  together with endpoint monotonicity of `y ↦ 2/y + 8/y² + 96/y³` and `t ↦ log t / √t`, checked by
  an explicit `norm_num` rational certificate over all 31 rows.
-/

namespace ButheTable2Sol

open Real MeasureTheory Set Filter Topology IEANTN

/-! ### Elementary constant brackets and monotonicity -/

private lemma sqrt2_bounds :
    (1414213 / 1000000 : ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ (1414214 / 1000000 : ℝ) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

private lemma log2_bounds :
    (69314718 / 100000000 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (69314719 / 100000000 : ℝ) := by
  constructor
  · linarith [Real.log_two_gt_d9]
  · linarith [Real.log_two_lt_d9]

private lemma log10_bounds :
    (23025850 / 10000000 : ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ (23025852 / 10000000 : ℝ) := by
  have h1000 : (10 : ℝ) ^ (3 : ℕ) = (2 : ℝ) ^ (10 : ℕ) / (1 + (3 / 125 : ℝ)) := by norm_num
  have hlog : (3 : ℝ) * Real.log 10 = 10 * Real.log 2 - Real.log (1 + (3 / 125 : ℝ)) := by
    have h1 : Real.log ((10 : ℝ) ^ (3 : ℕ)) =
        Real.log ((2 : ℝ) ^ (10 : ℕ) / (1 + (3 / 125 : ℝ))) := congrArg Real.log h1000
    rw [Real.log_pow, Real.log_div (by positivity) (by norm_num), Real.log_pow] at h1
    push_cast at h1
    linarith
  have hr_ge := log_one_add_ge (r := (3 / 125 : ℝ)) (by norm_num)
  have hr_le := log_one_add_le (r := (3 / 125 : ℝ)) (by norm_num)
  have ⟨hl2_lo, hl2_hi⟩ := log2_bounds
  constructor <;> linarith

private lemma exp16_le_ten_pow_ten : Real.exp 16 ≤ (10 : ℝ) ^ (10 : ℕ) := by
  have h1 : Real.exp 16 ≤ (2.7182818286 : ℝ) ^ (16 : ℕ) := by
    simpa using exp_le_pow_nat 16
  have h2 : (2.7182818286 : ℝ) ^ (16 : ℕ) ≤ (10 : ℝ) ^ (10 : ℕ) := by norm_num
  exact h1.trans h2

private lemma integral_inv_sqrt_log_sq_le_G3_Icc {a x : ℝ}
    (ha : Real.exp 16 ≤ a) (hax : a ≤ x) :
    ∫ t in a..x, 1 / (Real.sqrt t * (Real.log t) ^ 2) ≤ G3 x - G3 a := by
  have he16_gt1 : (1 : ℝ) < Real.exp 16 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
  have ha_gt1 : (1 : ℝ) < a := lt_of_lt_of_le he16_gt1 ha
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ => 1 / (Real.sqrt t * (Real.log t) ^ 2) *
        (1 + 24 / (Real.log t) ^ 2 - 384 / (Real.log t) ^ 3)) volume a x := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hax]
    refine (contOn_inv_sqrt_log_sq ha_gt1 hax).mono (by rw [uIcc_of_le hax]) |>.mul ?_
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le ha_gt1 ht.1
    have hlog : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have hc1 : ContinuousAt (fun s : ℝ => 1 + 24 / (Real.log s) ^ 2) t :=
      continuousAt_const.add (continuousAt_const.div ((continuousAt_log (by linarith)).pow 2)
        (pow_ne_zero 2 hlog))
    have hc2 : ContinuousAt (fun s : ℝ => 384 / (Real.log s) ^ 3) t :=
      continuousAt_const.div ((continuousAt_log (by linarith)).pow 3) (pow_ne_zero 3 hlog)
    exact (hc1.sub hc2).continuousWithinAt
  have hFTC : ∫ t in a..x,
      1 / (Real.sqrt t * (Real.log t) ^ 2) *
        (1 + 24 / (Real.log t) ^ 2 - 384 / (Real.log t) ^ 3) = G3 x - G3 a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_) hint_rhs
    rw [uIcc_of_le hax] at ht
    exact hasDerivAt_G3 (lt_of_lt_of_le ha_gt1 ht.1)
  rw [← hFTC]
  refine intervalIntegral.integral_mono_on hax
    (contOn_inv_sqrt_log_sq ha_gt1 hax).intervalIntegrable hint_rhs fun t ht ↦ ?_
  have hlog16 : (16 : ℝ) ≤ Real.log t := by
    have := Real.log_le_log (Real.exp_pos 16) (ha.trans ht.1)
    rwa [Real.log_exp] at this
  have hlog_pos : 0 < Real.log t := by linarith
  have hfac : (1 : ℝ) ≤ 1 + 24 / (Real.log t) ^ 2 - 384 / (Real.log t) ^ 3 := by
    have hdiff : 24 / (Real.log t) ^ 2 - 384 / (Real.log t) ^ 3 =
        24 * (Real.log t - 16) / (Real.log t) ^ 3 := by
      field_simp; ring
    have hnn : 0 ≤ 24 * (Real.log t - 16) / (Real.log t) ^ 3 :=
      div_nonneg (by linarith) (pow_nonneg hlog_pos.le 3)
    linarith
  have hbase : 0 ≤ 1 / (Real.sqrt t * (Real.log t) ^ 2) := by positivity
  nlinarith

private lemma P_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    2 / b ^ 2 + 8 / b ^ 3 + 96 / b ^ 4 ≤ 2 / a ^ 2 + 8 / a ^ 3 + 96 / a ^ 4 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h2 : 2 / b ^ 2 ≤ 2 / a ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos ha 2) (pow_le_pow_left₀ ha.le hab 2)
  have h3 : 8 / b ^ 3 ≤ 8 / a ^ 3 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos ha 3) (pow_le_pow_left₀ ha.le hab 3)
  have h4 : 96 / b ^ 4 ≤ 96 / a ^ 4 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos ha 4) (pow_le_pow_left₀ ha.le hab 4)
  linarith

private lemma yP_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    2 / b + 8 / b ^ 2 + 96 / b ^ 3 ≤ 2 / a + 8 / a ^ 2 + 96 / a ^ 3 := by
  have h1 : 2 / b ≤ 2 / a := div_le_div_of_nonneg_left (by norm_num) ha hab
  have h2 : 8 / b ^ 2 ≤ 8 / a ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos ha 2) (pow_le_pow_left₀ ha.le hab 2)
  have h3 : 96 / b ^ 3 ≤ 96 / a ^ 3 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos ha 3) (pow_le_pow_left₀ ha.le hab 3)
  linarith

private lemma log_div_sqrt_antitone {a b : ℝ} (ha : Real.exp 2 ≤ a) (hab : a ≤ b) :
    Real.log b / Real.sqrt b ≤ Real.log a / Real.sqrt a := by
  let f : ℝ → ℝ := fun t => Real.log t / Real.sqrt t
  have hf_deriv : ∀ t : ℝ, Real.exp 2 ≤ t →
      HasDerivAt f ((2 - Real.log t) / (2 * t * Real.sqrt t)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 2) ht
    have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
    have h2 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := by
      simpa [one_div] using Real.hasDerivAt_sqrt ht_pos.ne'
    have hq := h1.div h2 hsq_pos.ne'
    refine hq.congr_deriv ?_
    have hsq2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
    field_simp [ht_pos.ne', hsq_pos.ne']
    rw [hsq2]; ring
  have hanti : AntitoneOn f (Ici (Real.exp 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici (Real.exp 2)) ?_ ?_ ?_
    · intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 2) (mem_Ici.mp ht)
      exact (ContinuousAt.div (continuousAt_log ht_pos.ne')
        (Real.continuous_sqrt.continuousAt) (Real.sqrt_pos.mpr ht_pos).ne').continuousWithinAt
    · intro t ht
      exact (hf_deriv t (mem_Ici.mp (interior_subset ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht2 : Real.exp 2 ≤ t := mem_Ici.mp (interior_subset ht)
      rw [(hf_deriv t ht2).deriv]
      have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 2) ht2
      have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
      have hlog2 : (2 : ℝ) ≤ Real.log t := by
        have := Real.log_le_log (Real.exp_pos 2) ht2
        rwa [Real.log_exp] at this
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  exact hanti (mem_Ici.mpr ha) (mem_Ici.mpr (ha.trans hab)) hab

private lemma G3_eq_sqrt_mul_P {t : ℝ} (ht : 1 < t) :
    G3 t = Real.sqrt t * (2 / Real.log t ^ 2 + 8 / Real.log t ^ 3 + 96 / Real.log t ^ 4) := by
  have hlog : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  unfold G3
  field_simp [hlog]
  ring

private lemma G3_mul_log_div_sqrt {t : ℝ} (ht : 1 < t) :
    G3 t * (Real.log t / Real.sqrt t) =
      2 / Real.log t + 8 / Real.log t ^ 2 + 96 / Real.log t ^ 3 := by
  have hlog : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have hsq : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  unfold G3
  field_simp [hlog, hsq]
  ring

/-! ### Pure rational 31-row certificate and kernel verification -/

structure RowCert where
  a : ℕ
  m : ℕ
  m1l : ℚ
  m1h : ℚ
  m2l : ℚ
  m2h : ℚ
  gLo : ℚ
  gHi : ℚ
  iLo : ℚ
  iHi : ℚ
deriving DecidableEq

def xVal (a m : ℕ) : ℚ := (2 : ℚ) ^ a * (10 : ℚ) ^ (2 * m)

def sLo (a m : ℕ) : ℚ :=
  (2 : ℚ) ^ (a / 2) * (10 : ℚ) ^ m * (if a % 2 = 0 then 1 else 1414213 / 1000000)

def sHi (a m : ℕ) : ℚ :=
  (2 : ℚ) ^ (a / 2) * (10 : ℚ) ^ m * (if a % 2 = 0 then 1 else 1414214 / 1000000)

def lLo (a m : ℕ) : ℚ :=
  (a : ℚ) * (69314718 / 100000000) + (2 * m : ℚ) * (23025850 / 10000000)

def lHi (a m : ℕ) : ℚ :=
  (a : ℚ) * (69314719 / 100000000) + (2 * m : ℚ) * (23025852 / 10000000)

def PQ (y : ℚ) : ℚ := 2 / y ^ 2 + 8 / y ^ 3 + 96 / y ^ 4

def yPQ (y : ℚ) : ℚ := 2 / y + 8 / y ^ 2 + 96 / y ^ 3

def checkRow (r : RowCert) : Bool :=
  let slo := sLo r.a r.m
  let shi := sHi r.a r.m
  let llo := lLo r.a r.m
  let lhi := lHi r.a r.m
  let s2hi := sHi (r.a + 1) r.m
  let l2lo := lLo (r.a + 1) r.m
  let ahi := r.iHi + 1 - r.m1h * r.gLo
  let alo := r.iLo - 1 - r.m1l * r.gLo
  let hiT2 := if 0 ≤ ahi then ahi * (lhi / slo) else ahi * (l2lo / s2hi)
  let loT2 := if 0 ≤ alo then alo * (l2lo / s2hi) else alo * (lhi / slo)
  decide (r.m1l ≤ 0) &&
  decide (0 ≤ r.m1h) &&
  decide (5 ≤ r.m) &&
  decide (r.gLo ≤ slo * PQ lhi) &&
  decide (shi * PQ llo ≤ r.gHi) &&
  decide (r.m1h + r.m1h * yPQ llo + hiT2 ≤ r.m2h) &&
  decide (r.m2l ≤ r.m1l + r.m1l * yPQ llo + loT2)

def checkStep (r r' : RowCert) : Bool :=
  decide (xVal r.a r.m ≤ xVal r'.a r'.m) &&
  decide (xVal r'.a r'.m ≤ 2 * xVal r.a r.m) &&
  decide (r.gLo ≤ r'.gHi) &&
  decide (r'.iLo ≤ r.iLo + r.m1l * (r'.gHi - r.gLo)) &&
  decide (r.iHi + r.m1h * (r'.gHi - r.gLo) ≤ r'.iHi)

def checkChain : List RowCert → Bool
  | [] => true
  | [_] => true
  | r :: r' :: rest => checkStep r r' && checkChain (r' :: rest)

def checkInit (r : RowCert) : Bool :=
  decide (r.a = 0) &&
  decide (r.m = 5) &&
  decide (r.iLo ≤ (-80 / 100) * r.gHi) &&
  decide ((81 / 100) * r.gHi ≤ r.iHi)

def certs : List RowCert :=
  [
    ⟨0, 5, -77/100, 17/20, -87/100, 19/20, 4769/10, 47691/100, -38153/100, 3863/10⟩,
    ⟨1, 5, -3/4, 16/25, -21/25, 73/100, 31521/50, 63043/100, -1999/4, 51681/100⟩,
    ⟨2, 5, -73/100, 4/5, -41/50, 89/100, 83523/100, 20881/25, -65337/100, 6479/10⟩,
    ⟨3, 5, -4/5, 43/50, -89/100, 19/20, 110887/100, 27722/25, -42657/50, 43341/50⟩,
    ⟨4, 5, -22/25, 17/25, -97/100, 19/25, 29501/20, 73753/50, -11461/10, 4727/4⟩,
    ⟨5, 5, -22/25, 39/50, -24/25, 43/50, 7863/4, 196577/100, -78897/50, 37886/25⟩,
    ⟨6, 5, -33/50, 37/50, -37/50, 41/50, 10497/4, 131213/50, -215743/100, 50727/25⟩,
    ⟨0, 6, -4/5, 81/100, -22/25, 89/100, 79088/25, 158177/50, -251337/100, 60704/25⟩,
    ⟨1, 6, -79/100, 19/25, -87/100, 21/25, 21172/5, 211721/50, -337009/100, 329559/100⟩,
    ⟨2, 6, -73/100, 73/100, -81/100, 81/100, 141906/25, 22705/4, -112729/25, 21957/5⟩,
    ⟨3, 6, -4/5, 19/25, -87/100, 21/25, 190494/25, 380989/50, -118559/20, 581019/100⟩,
    ⟨4, 6, -4/5, 17/25, -87/100, 19/25, 204849/20, 1024247/100, -200653/25, 156069/20⟩,
    ⟨5, 6, -67/100, 93/100, -37/50, 1/1, 689269/50, 68927/5, -271512/25, 510633/50⟩,
    ⟨6, 6, -39/50, 77/100, -17/20, 21/25, 1857629/100, 185763/10, -70352/5, 733411/50⟩,
    ⟨0, 7, -79/100, 18/25, -43/50, 79/100, 2252321/100, 1126161/50, -1714901/100, 442684/25⟩,
    ⟨1, 7, -3/5, 19/25, -67/100, 83/100, 760186/25, 760187/25, -2337759/100, 584601/25⟩,
    ⟨2, 7, -13/20, 73/100, -18/25, 4/5, 2054767/50, 1027384/25, -595807/20, 1575343/50⟩,
    ⟨3, 7, -81/100, 22/25, -87/100, 19/20, 2779821/50, 1389912/25, -392161/10, 420927/10⟩,
    ⟨4, 7, -33/50, 43/50, -18/25, 93/100, 7528767/100, 7528769/100, -5516603/100, 2971051/50⟩,
    ⟨5, 7, -37/50, 43/50, -4/5, 23/25, 5102403/50, 2551204/25, -1820699/25, 1648701/20⟩,
    ⟨6, 7, -73/100, 33/50, -79/100, 18/25, 13844371/100, 553775/4, -4988039/50, 2274707/20⟩,
    ⟨0, 8, -22/25, 37/50, -47/50, 4/5, 16856259/100, 16856263/100, -608738/5, 3340346/25⟩,
    ⟨1, 8, -87/100, 7/10, -93/100, 19/25, 4579959/20, 5724954/25, -17493091/100, 17833617/100⟩,
    ⟨2, 8, -13/20, 73/100, -71/100, 79/100, 15567517/50, 31135041/100, -6164439/25, 2359829/10⟩,
    ⟨3, 8, -41/50, 77/100, -22/25, 83/100, 10591079/25, 8472871/20, -6391363/20, 6359139/20⟩,
    ⟨4, 8, -71/100, 23/25, -77/100, 49/50, 57686213/100, 14421556/25, -2226039/5, 8718713/20⟩,
    ⟨5, 8, -39/50, 71/100, -21/25, 77/100, 78605343/100, 78605413/100, -14843353/25, 62839229/100⟩,
    ⟨6, 8, -47/50, 41/50, -1/1, 22/25, 107183909/100, 26795982/25, -81664709/100, 3325201/4⟩,
    ⟨7, 8, -47/50, 3/4, -1/1, 4/5, 146249071/100, 1462492/1, -118386083/100, 28790891/25⟩,
    ⟨8, 8, -41/50, 43/50, -87/100, 91/100, 199679337/100, 199679371/100, -33722113/20, 155236289/100⟩,
    ⟨9, 8, -83/100, 47/50, -22/25, 99/100, 136398393/50, 68199256/25, -228567069/100, 2181175/1⟩
  ]

private lemma certs_all_rows : certs.all checkRow = true := by
  norm_num [certs, checkRow, xVal, sLo, sHi, lLo, lHi, PQ, yPQ]

private lemma certs_chain : checkChain certs = true := by
  norm_num [certs, checkChain, checkStep, xVal]

/-! ### Soundness of the rational brackets -/

private lemma xVal_cast (a m : ℕ) :
    ((xVal a m : ℚ) : ℝ) = (2 : ℝ) ^ a * (10 : ℝ) ^ (2 * m) := by
  simp [xVal]

private lemma xVal_ge_exp16 {a m : ℕ} (hm : 5 ≤ m) :
    Real.exp 16 ≤ ((xVal a m : ℚ) : ℝ) := by
  rw [xVal_cast]
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ a := one_le_pow₀ (by norm_num)
  have h2 : (10 : ℝ) ^ (10 : ℕ) ≤ (10 : ℝ) ^ (2 * m) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : (10 : ℝ) ^ (10 : ℕ) ≤ (2 : ℝ) ^ a * (10 : ℝ) ^ (2 * m) := by
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 10) (2 * m)]
  exact exp16_le_ten_pow_ten.trans h3

private lemma sqrt_xVal_bounds (a m : ℕ) :
    ((sLo a m : ℚ) : ℝ) ≤ Real.sqrt ((xVal a m : ℚ) : ℝ) ∧
      Real.sqrt ((xVal a m : ℚ) : ℝ) ≤ ((sHi a m : ℚ) : ℝ) := by
  rw [xVal_cast]
  have hdiv : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
  have hpow2 : (2 : ℝ) ^ a = ((2 : ℝ) ^ (a / 2)) ^ 2 * (2 : ℝ) ^ (a % 2) := by
    conv_lhs => rw [hdiv, pow_add, mul_comm 2 (a / 2), pow_mul]
  have hpow10 : (10 : ℝ) ^ (2 * m) = ((10 : ℝ) ^ m) ^ 2 := by
    rw [mul_comm, pow_mul]
  have hbase_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (a / 2) * (10 : ℝ) ^ m := by positivity
  have hsqrt : Real.sqrt ((2 : ℝ) ^ a * (10 : ℝ) ^ (2 * m)) =
      (2 : ℝ) ^ (a / 2) * (10 : ℝ) ^ m * Real.sqrt ((2 : ℝ) ^ (a % 2)) := by
    rw [hpow2, hpow10]
    have hmul : ((2 : ℝ) ^ (a / 2)) ^ 2 * (2 : ℝ) ^ (a % 2) * ((10 : ℝ) ^ m) ^ 2 =
        ((2 : ℝ) ^ (a / 2) * (10 : ℝ) ^ m) ^ 2 * (2 : ℝ) ^ (a % 2) := by ring
    rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hbase_nn]
  rw [hsqrt]
  have hmod : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
  rcases hmod with h0 | h1
  · simp [sLo, sHi, h0]
  · simp only [sLo, sHi, h1, Nat.one_ne_zero, ↓reduceIte, pow_one, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_ofNat, Rat.cast_div]
    have ⟨hlo, hhi⟩ := sqrt2_bounds
    exact ⟨mul_le_mul_of_nonneg_left hlo hbase_nn, mul_le_mul_of_nonneg_left hhi hbase_nn⟩

private lemma log_xVal_bounds (a m : ℕ) :
    ((lLo a m : ℚ) : ℝ) ≤ Real.log ((xVal a m : ℚ) : ℝ) ∧
      Real.log ((xVal a m : ℚ) : ℝ) ≤ ((lHi a m : ℚ) : ℝ) := by
  rw [xVal_cast, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  simp only [lLo, lHi, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_div, Rat.cast_ofNat,
    Nat.cast_mul, Nat.cast_ofNat]
  have ⟨hl2_lo, hl2_hi⟩ := log2_bounds
  have ⟨hl10_lo, hl10_hi⟩ := log10_bounds
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hm : (0 : ℝ) ≤ 2 * (m : ℝ) := by positivity
  constructor <;> nlinarith

private lemma lLo_pos {a m : ℕ} (hm : 5 ≤ m) : (0 : ℝ) < ((lLo a m : ℚ) : ℝ) := by
  simp only [lLo, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_div, Rat.cast_ofNat]
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hm' : (5 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith

private lemma sLo_pos (a m : ℕ) : (0 : ℝ) < ((sLo a m : ℚ) : ℝ) := by
  unfold sLo
  split_ifs <;> push_cast <;> positivity

private lemma PQ_cast (y : ℚ) :
    ((PQ y : ℚ) : ℝ) = 2 / (y : ℝ) ^ 2 + 8 / (y : ℝ) ^ 3 + 96 / (y : ℝ) ^ 4 := by
  simp [PQ]

private lemma yPQ_cast (y : ℚ) :
    ((yPQ y : ℚ) : ℝ) = 2 / (y : ℝ) + 8 / (y : ℝ) ^ 2 + 96 / (y : ℝ) ^ 3 := by
  simp [yPQ]

private lemma G3_bounds_of_checkRow {r : RowCert} (hcr : checkRow r = true) :
    ((r.gLo : ℚ) : ℝ) ≤ G3 ((xVal r.a r.m : ℚ) : ℝ) ∧
      G3 ((xVal r.a r.m : ℚ) : ℝ) ≤ ((r.gHi : ℚ) : ℝ) := by
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hcr
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, hm⟩, hgLo⟩, hgHi⟩, _⟩, _⟩ := hcr
  have hx_e16 : Real.exp 16 ≤ ((xVal r.a r.m : ℚ) : ℝ) := xVal_ge_exp16 hm
  have hx_gt1 : (1 : ℝ) < ((xVal r.a r.m : ℚ) : ℝ) := by
    have : (1 : ℝ) < Real.exp 16 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
    exact lt_of_lt_of_le this hx_e16
  rw [G3_eq_sqrt_mul_P hx_gt1]
  have ⟨hsLo, hsHi⟩ := sqrt_xVal_bounds r.a r.m
  have ⟨hlLo, hlHi⟩ := log_xVal_bounds r.a r.m
  have hlLo_pos : (0 : ℝ) < ((lLo r.a r.m : ℚ) : ℝ) := lLo_pos hm
  have hlog_pos : 0 < Real.log ((xVal r.a r.m : ℚ) : ℝ) := lt_of_lt_of_le hlLo_pos hlLo
  have hP_lo : ((PQ (lHi r.a r.m) : ℚ) : ℝ) ≤
      2 / Real.log ((xVal r.a r.m : ℚ) : ℝ) ^ 2 +
      8 / Real.log ((xVal r.a r.m : ℚ) : ℝ) ^ 3 +
      96 / Real.log ((xVal r.a r.m : ℚ) : ℝ) ^ 4 := by
    rw [PQ_cast]
    exact P_antitone hlog_pos hlHi
  have hP_hi : 2 / Real.log ((xVal r.a r.m : ℚ) : ℝ) ^ 2 +
      8 / Real.log ((xVal r.a r.m : ℚ) : ℝ) ^ 3 +
      96 / Real.log ((xVal r.a r.m : ℚ) : ℝ) ^ 4 ≤ ((PQ (lLo r.a r.m) : ℚ) : ℝ) := by
    rw [PQ_cast]
    exact P_antitone hlLo_pos hlLo
  have hP_lo_nn : 0 ≤ ((PQ (lHi r.a r.m) : ℚ) : ℝ) := by
    rw [PQ_cast]
    have : (0 : ℝ) < ((lHi r.a r.m : ℚ) : ℝ) := lt_of_lt_of_le hlog_pos hlHi
    positivity
  have hP_real_nn : 0 ≤ 2 / Real.log ((xVal r.a r.m : ℚ) : ℝ) ^ 2 +
      8 / Real.log ((xVal r.a r.m : ℚ) : ℝ) ^ 3 +
      96 / Real.log ((xVal r.a r.m : ℚ) : ℝ) ^ 4 := by positivity
  have hgLoR : ((r.gLo : ℚ) : ℝ) ≤ ((sLo r.a r.m : ℚ) : ℝ) * ((PQ (lHi r.a r.m) : ℚ) : ℝ) := by
    exact_mod_cast hgLo
  have hgHiR : ((sHi r.a r.m : ℚ) : ℝ) * ((PQ (lLo r.a r.m) : ℚ) : ℝ) ≤ ((r.gHi : ℚ) : ℝ) := by
    exact_mod_cast hgHi
  constructor
  · exact hgLoR.trans (mul_le_mul hsLo hP_lo hP_lo_nn (Real.sqrt_nonneg _))
  · exact (mul_le_mul hsHi hP_hi hP_real_nn (by linarith [sLo_pos r.a r.m])).trans hgHiR

/-! ### Row soundness and cumulative integral propagation -/

private lemma row_integral_bounds {x0 y m1l m1h : ℝ}
    (hx0 : Real.exp 16 ≤ x0) (hxy : x0 ≤ y) (hm1l : m1l ≤ 0) (hm1h : 0 ≤ m1h)
    (ht1 : ∀ u : ℝ, x0 ≤ u → u ≤ y →
      m1l ≤ (u - Chebyshev.psi u) / Real.sqrt u ∧ (u - Chebyshev.psi u) / Real.sqrt u ≤ m1h) :
    m1l * (G3 y - G3 x0) ≤ ∫ u in x0..y, (u - Chebyshev.psi u) / (u * Real.log u ^ 2) ∧
      ∫ u in x0..y, (u - Chebyshev.psi u) / (u * Real.log u ^ 2) ≤ m1h * (G3 y - G3 x0) := by
  have he16_gt1 : (1 : ℝ) < Real.exp 16 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
  have hx0_gt1 : (1 : ℝ) < x0 := lt_of_lt_of_le he16_gt1 hx0
  have hint_main := intervalIntegrable_sub_psi_div hx0_gt1 hxy
  have hint_base := (contOn_inv_sqrt_log_sq hx0_gt1 hxy).intervalIntegrable (μ := volume)
  have hJ_nn : 0 ≤ ∫ u in x0..y, 1 / (Real.sqrt u * Real.log u ^ 2) :=
    intervalIntegral.integral_nonneg hxy fun u hu => by positivity
  have hJ_ub : ∫ u in x0..y, 1 / (Real.sqrt u * Real.log u ^ 2) ≤ G3 y - G3 x0 :=
    integral_inv_sqrt_log_sq_le_G3_Icc hx0 hxy
  have hrewrite : ∀ u ∈ Icc x0 y,
      (u - Chebyshev.psi u) / (u * Real.log u ^ 2) =
        ((u - Chebyshev.psi u) / Real.sqrt u) * (1 / (Real.sqrt u * Real.log u ^ 2)) := by
    intro u hu
    have hu_pos : 0 < u := by linarith [hu.1, hx0_gt1]
    have hsq_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
    have hlog_pos : 0 < Real.log u := Real.log_pos (by linarith [hu.1, hx0_gt1])
    have hsq2 : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu_pos.le
    field_simp [hu_pos.ne', hsq_pos.ne', hlog_pos.ne']
    rw [hsq2]; ring
  constructor
  · have h1 : m1l * ∫ u in x0..y, 1 / (Real.sqrt u * Real.log u ^ 2) ≤
        ∫ u in x0..y, (u - Chebyshev.psi u) / (u * Real.log u ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hxy (hint_base.const_mul m1l) hint_main fun u hu => ?_
      rw [hrewrite u hu]
      exact mul_le_mul_of_nonneg_right (ht1 u hu.1 hu.2).1 (by positivity)
    exact (mul_le_mul_of_nonpos_left hJ_ub hm1l).trans h1
  · have h2 : ∫ u in x0..y, (u - Chebyshev.psi u) / (u * Real.log u ^ 2) ≤
        m1h * ∫ u in x0..y, 1 / (Real.sqrt u * Real.log u ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hxy hint_main (hint_base.const_mul m1h) fun u hu => ?_
      rw [hrewrite u hu]
      exact mul_le_mul_of_nonneg_right (ht1 u hu.1 hu.2).2 (by positivity)
    exact h2.trans (mul_le_mul_of_nonneg_left hJ_ub hm1h)

private lemma row_table2_bounds {r : RowCert}
    (hcr : checkRow r = true)
    (hI_lo : ((r.iLo : ℚ) : ℝ) ≤
      ∫ u in (100 : ℝ)..((xVal r.a r.m : ℚ) : ℝ), (u - Chebyshev.psi u) / (u * Real.log u ^ 2))
    (hI_hi : ∫ u in (100 : ℝ)..((xVal r.a r.m : ℚ) : ℝ),
        (u - Chebyshev.psi u) / (u * Real.log u ^ 2) ≤ ((r.iHi : ℚ) : ℝ))
    (ht1 : ∀ u : ℝ, ((xVal r.a r.m : ℚ) : ℝ) ≤ u → u ≤ 2 * ((xVal r.a r.m : ℚ) : ℝ) →
      ((r.m1l : ℚ) : ℝ) ≤ (u - Chebyshev.psi u) / Real.sqrt u ∧
        (u - Chebyshev.psi u) / Real.sqrt u ≤ ((r.m1h : ℚ) : ℝ)) :
    ∀ t : ℝ, ((xVal r.a r.m : ℚ) : ℝ) ≤ t → t ≤ 2 * ((xVal r.a r.m : ℚ) : ℝ) →
      ((r.m2l : ℚ) : ℝ) ≤ (li t - riemannPrimeCounting t) * Real.log t / Real.sqrt t ∧
        (li t - riemannPrimeCounting t) * Real.log t / Real.sqrt t ≤ ((r.m2h : ℚ) : ℝ) := by
  have ⟨hgLo, _⟩ := G3_bounds_of_checkRow hcr
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hcr
  obtain ⟨⟨⟨⟨⟨⟨hm1lQ, hm1hQ⟩, hm⟩, _⟩, _⟩, hhiQ⟩, hloQ⟩ := hcr
  have hm1l : ((r.m1l : ℚ) : ℝ) ≤ 0 := by exact_mod_cast hm1lQ
  have hm1h : (0 : ℝ) ≤ ((r.m1h : ℚ) : ℝ) := by exact_mod_cast hm1hQ
  set x0 : ℝ := ((xVal r.a r.m : ℚ) : ℝ)
  have hx0_e16 : Real.exp 16 ≤ x0 := xVal_ge_exp16 hm
  have hx0_e2 : Real.exp 2 ≤ x0 := (Real.exp_le_exp.mpr (by norm_num)).trans hx0_e16
  have hx0_ge100 : (100 : ℝ) ≤ x0 := by
    have h100_e16 : (100 : ℝ) ≤ Real.exp 16 :=
      (by norm_num : (100 : ℝ) ≤ (2.7182818283 : ℝ) ^ (16 : ℕ)).trans (by simpa using exp_ge_pow_nat 16)
    exact h100_e16.trans hx0_e16
  have h100_gt1 : (1 : ℝ) < 100 := by norm_num
  have ⟨hsLo, _⟩ := sqrt_xVal_bounds r.a r.m
  have ⟨hlLo, hlHi⟩ := log_xVal_bounds r.a r.m
  have hlLo_pos : (0 : ℝ) < ((lLo r.a r.m : ℚ) : ℝ) := lLo_pos hm
  have hsLo_pos' : (0 : ℝ) < ((sLo r.a r.m : ℚ) : ℝ) := sLo_pos r.a r.m
  have h2x0_eq : 2 * x0 = ((xVal (r.a + 1) r.m : ℚ) : ℝ) := by
    simp only [x0, xVal_cast, pow_succ]
    ring
  have ⟨_, hs2Hi⟩ := sqrt_xVal_bounds (r.a + 1) r.m
  have ⟨hl2Lo, _⟩ := log_xVal_bounds (r.a + 1) r.m
  rw [← h2x0_eq] at hs2Hi hl2Lo
  have hs2Hi_pos : (0 : ℝ) < ((sHi (r.a + 1) r.m : ℚ) : ℝ) :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr (by linarith)) hs2Hi
  have hl2Lo_pos : (0 : ℝ) < ((lLo (r.a + 1) r.m : ℚ) : ℝ) := lLo_pos hm
  -- Endpoint bounds on log t / sqrt t for t ∈ [x0, 2*x0]
  have hrat_hi : Real.log x0 / Real.sqrt x0 ≤ ((lHi r.a r.m : ℚ) : ℝ) / ((sLo r.a r.m : ℚ) : ℝ) :=
    div_le_div₀ (by linarith) hlHi hsLo_pos' hsLo
  have hrat_lo : ((lLo (r.a + 1) r.m : ℚ) : ℝ) / ((sHi (r.a + 1) r.m : ℚ) : ℝ) ≤
      Real.log (2 * x0) / Real.sqrt (2 * x0) :=
    div_le_div₀ (by linarith) hl2Lo (Real.sqrt_pos.mpr (by linarith)) hs2Hi
  intro t htx0 ht2x0
  have ht_ge100 : (100 : ℝ) ≤ t := hx0_ge100.trans htx0
  have ht_gt1 : (1 : ℝ) < t := by linarith
  have ht_pos : 0 < t := by linarith
  have hlogt_pos : 0 < Real.log t := Real.log_pos ht_gt1
  have hsqt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hfac_pos : 0 < Real.log t / Real.sqrt t := div_pos hlogt_pos hsqt_pos
  have hlogt_ge : ((lLo r.a r.m : ℚ) : ℝ) ≤ Real.log t :=
    hlLo.trans (Real.log_le_log (by linarith) htx0)
  have hG3_fac_le : G3 t * (Real.log t / Real.sqrt t) ≤ ((yPQ (lLo r.a r.m) : ℚ) : ℝ) := by
    rw [G3_mul_log_div_sqrt ht_gt1, yPQ_cast]
    exact yP_antitone hlLo_pos hlogt_ge
  have hfac_le_hi : Real.log t / Real.sqrt t ≤ ((lHi r.a r.m : ℚ) : ℝ) / ((sLo r.a r.m : ℚ) : ℝ) :=
    (log_div_sqrt_antitone hx0_e2 htx0).trans hrat_hi
  have hfac_ge_lo : ((lLo (r.a + 1) r.m : ℚ) : ℝ) / ((sHi (r.a + 1) r.m : ℚ) : ℝ) ≤
      Real.log t / Real.sqrt t :=
    hrat_lo.trans (log_div_sqrt_antitone (hx0_e2.trans htx0) ht2x0)
  -- Stieltjes identity at a = 100 and integral split at x0
  have hSt := li_sub_riemannPi_eq (a := 100) (x := t) (by norm_num) ht_ge100
  have hsplit : ∫ u in (100 : ℝ)..t, (u - Chebyshev.psi u) / (u * Real.log u ^ 2) =
      (∫ u in (100 : ℝ)..x0, (u - Chebyshev.psi u) / (u * Real.log u ^ 2)) +
        ∫ u in x0..t, (u - Chebyshev.psi u) / (u * Real.log u ^ 2) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sub_psi_div h100_gt1 hx0_ge100)
      (intervalIntegrable_sub_psi_div (by linarith) htx0)).symm
  have ⟨hseg_lo, hseg_hi⟩ := row_integral_bounds hx0_e16 htx0 hm1l hm1h
    (fun u hu1 hu2 => ht1 u hu1 (hu2.trans ht2x0))
  have ⟨hC_lo, hC_hi⟩ := abs_le.mp abs_C100_le_one
  have ⟨hR_lo, hR_hi⟩ := ht1 t htx0 ht2x0
  have hkey : (li t - riemannPrimeCounting t) * Real.log t / Real.sqrt t =
      (t - Chebyshev.psi t) / Real.sqrt t +
        ((li 100 - riemannPrimeCounting 100 - (100 - Chebyshev.psi 100) / Real.log 100) +
          (∫ u in (100 : ℝ)..x0, (u - Chebyshev.psi u) / (u * Real.log u ^ 2)) +
          (∫ u in x0..t, (u - Chebyshev.psi u) / (u * Real.log u ^ 2))) *
          (Real.log t / Real.sqrt t) := by
    rw [hSt, hsplit]
    field_simp [hlogt_pos.ne', hsqt_pos.ne']
    ring
  rw [hkey]
  constructor
  · -- Lower bound
    set aloQ : ℚ := r.iLo - 1 - r.m1l * r.gLo
    have hsum_ge : ((r.m1l : ℚ) : ℝ) * G3 t + (aloQ : ℝ) ≤
        (li 100 - riemannPrimeCounting 100 - (100 - Chebyshev.psi 100) / Real.log 100) +
          (∫ u in (100 : ℝ)..x0, (u - Chebyshev.psi u) / (u * Real.log u ^ 2)) +
          (∫ u in x0..t, (u - Chebyshev.psi u) / (u * Real.log u ^ 2)) := by
      have halo_cast : (aloQ : ℝ) = ((r.iLo : ℚ) : ℝ) - 1 - ((r.m1l : ℚ) : ℝ) * ((r.gLo : ℚ) : ℝ) := by
        simp [aloQ]
      rw [halo_cast]
      have hgm : -((r.m1l : ℚ) : ℝ) * ((r.gLo : ℚ) : ℝ) ≤ -((r.m1l : ℚ) : ℝ) * G3 x0 :=
        mul_le_mul_of_nonneg_left hgLo (by linarith)
      linarith
    have hmul_ge : ((r.m1l : ℚ) : ℝ) * (G3 t * (Real.log t / Real.sqrt t)) +
        (aloQ : ℝ) * (Real.log t / Real.sqrt t) ≤
        ((li 100 - riemannPrimeCounting 100 - (100 - Chebyshev.psi 100) / Real.log 100) +
          (∫ u in (100 : ℝ)..x0, (u - Chebyshev.psi u) / (u * Real.log u ^ 2)) +
          (∫ u in x0..t, (u - Chebyshev.psi u) / (u * Real.log u ^ 2))) *
          (Real.log t / Real.sqrt t) := by
      have := mul_le_mul_of_nonneg_right hsum_ge hfac_pos.le
      linarith
    have hT1_ge : ((r.m1l : ℚ) : ℝ) * ((yPQ (lLo r.a r.m) : ℚ) : ℝ) ≤
        ((r.m1l : ℚ) : ℝ) * (G3 t * (Real.log t / Real.sqrt t)) :=
      mul_le_mul_of_nonpos_left hG3_fac_le hm1l
    by_cases hsign : (0 : ℚ) ≤ aloQ
    · have hsignR : (0 : ℝ) ≤ (aloQ : ℝ) := by exact_mod_cast hsign
      have hT2_ge : (aloQ : ℝ) *
          (((lLo (r.a + 1) r.m : ℚ) : ℝ) / ((sHi (r.a + 1) r.m : ℚ) : ℝ)) ≤
          (aloQ : ℝ) * (Real.log t / Real.sqrt t) :=
        mul_le_mul_of_nonneg_left hfac_ge_lo hsignR
      simp only [hsign, ↓reduceIte] at hloQ
      have hloR : ((r.m2l : ℚ) : ℝ) ≤ ((r.m1l : ℚ) : ℝ) +
          ((r.m1l : ℚ) : ℝ) * ((yPQ (lLo r.a r.m) : ℚ) : ℝ) +
          (aloQ : ℝ) * (((lLo (r.a + 1) r.m : ℚ) : ℝ) / ((sHi (r.a + 1) r.m : ℚ) : ℝ)) := by
        exact_mod_cast hloQ
      linarith
    · have hsignR : (aloQ : ℝ) ≤ 0 := by
        have : aloQ ≤ 0 := le_of_not_ge hsign
        exact_mod_cast this
      have hT2_ge : (aloQ : ℝ) *
          (((lHi r.a r.m : ℚ) : ℝ) / ((sLo r.a r.m : ℚ) : ℝ)) ≤
          (aloQ : ℝ) * (Real.log t / Real.sqrt t) :=
        mul_le_mul_of_nonpos_left hfac_le_hi hsignR
      simp only [hsign, ↓reduceIte] at hloQ
      have hloR : ((r.m2l : ℚ) : ℝ) ≤ ((r.m1l : ℚ) : ℝ) +
          ((r.m1l : ℚ) : ℝ) * ((yPQ (lLo r.a r.m) : ℚ) : ℝ) +
          (aloQ : ℝ) * (((lHi r.a r.m : ℚ) : ℝ) / ((sLo r.a r.m : ℚ) : ℝ)) := by
        exact_mod_cast hloQ
      linarith
  · -- Upper bound
    set ahiQ : ℚ := r.iHi + 1 - r.m1h * r.gLo
    have hsum_le : (li 100 - riemannPrimeCounting 100 - (100 - Chebyshev.psi 100) / Real.log 100) +
          (∫ u in (100 : ℝ)..x0, (u - Chebyshev.psi u) / (u * Real.log u ^ 2)) +
          (∫ u in x0..t, (u - Chebyshev.psi u) / (u * Real.log u ^ 2)) ≤
        ((r.m1h : ℚ) : ℝ) * G3 t + (ahiQ : ℝ) := by
      have hahi_cast : (ahiQ : ℝ) = ((r.iHi : ℚ) : ℝ) + 1 - ((r.m1h : ℚ) : ℝ) * ((r.gLo : ℚ) : ℝ) := by
        simp [ahiQ]
      rw [hahi_cast]
      have hgm : ((r.m1h : ℚ) : ℝ) * ((r.gLo : ℚ) : ℝ) ≤ ((r.m1h : ℚ) : ℝ) * G3 x0 :=
        mul_le_mul_of_nonneg_left hgLo hm1h
      linarith
    have hmul_le : ((li 100 - riemannPrimeCounting 100 - (100 - Chebyshev.psi 100) / Real.log 100) +
          (∫ u in (100 : ℝ)..x0, (u - Chebyshev.psi u) / (u * Real.log u ^ 2)) +
          (∫ u in x0..t, (u - Chebyshev.psi u) / (u * Real.log u ^ 2))) *
          (Real.log t / Real.sqrt t) ≤
        ((r.m1h : ℚ) : ℝ) * (G3 t * (Real.log t / Real.sqrt t)) +
          (ahiQ : ℝ) * (Real.log t / Real.sqrt t) := by
      have := mul_le_mul_of_nonneg_right hsum_le hfac_pos.le
      linarith
    have hT1_le : ((r.m1h : ℚ) : ℝ) * (G3 t * (Real.log t / Real.sqrt t)) ≤
        ((r.m1h : ℚ) : ℝ) * ((yPQ (lLo r.a r.m) : ℚ) : ℝ) :=
      mul_le_mul_of_nonneg_left hG3_fac_le hm1h
    by_cases hsign : (0 : ℚ) ≤ ahiQ
    · have hsignR : (0 : ℝ) ≤ (ahiQ : ℝ) := by exact_mod_cast hsign
      have hT2_le : (ahiQ : ℝ) * (Real.log t / Real.sqrt t) ≤
          (ahiQ : ℝ) * (((lHi r.a r.m : ℚ) : ℝ) / ((sLo r.a r.m : ℚ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hfac_le_hi hsignR
      simp only [hsign, ↓reduceIte] at hhiQ
      have hhiR : ((r.m1h : ℚ) : ℝ) +
          ((r.m1h : ℚ) : ℝ) * ((yPQ (lLo r.a r.m) : ℚ) : ℝ) +
          (ahiQ : ℝ) * (((lHi r.a r.m : ℚ) : ℝ) / ((sLo r.a r.m : ℚ) : ℝ)) ≤
          ((r.m2h : ℚ) : ℝ) := by
        exact_mod_cast hhiQ
      linarith
    · have hsignR : (ahiQ : ℝ) ≤ 0 := by
        have : ahiQ ≤ 0 := le_of_not_ge hsign
        exact_mod_cast this
      have hT2_le : (ahiQ : ℝ) * (Real.log t / Real.sqrt t) ≤
          (ahiQ : ℝ) * (((lLo (r.a + 1) r.m : ℚ) : ℝ) / ((sHi (r.a + 1) r.m : ℚ) : ℝ)) :=
        mul_le_mul_of_nonpos_left hfac_ge_lo hsignR
      simp only [hsign, ↓reduceIte] at hhiQ
      have hhiR : ((r.m1h : ℚ) : ℝ) +
          ((r.m1h : ℚ) : ℝ) * ((yPQ (lLo r.a r.m) : ℚ) : ℝ) +
          (ahiQ : ℝ) * (((lLo (r.a + 1) r.m : ℚ) : ℝ) / ((sHi (r.a + 1) r.m : ℚ) : ℝ)) ≤
          ((r.m2h : ℚ) : ℝ) := by
        exact_mod_cast hhiQ
      linarith

private lemma step_integral_bounds {r r' : RowCert}
    (hcr : checkRow r = true) (hcr' : checkRow r' = true) (hstep : checkStep r r' = true)
    (hI_lo : ((r.iLo : ℚ) : ℝ) ≤
      ∫ u in (100 : ℝ)..((xVal r.a r.m : ℚ) : ℝ), (u - Chebyshev.psi u) / (u * Real.log u ^ 2))
    (hI_hi : ∫ u in (100 : ℝ)..((xVal r.a r.m : ℚ) : ℝ),
        (u - Chebyshev.psi u) / (u * Real.log u ^ 2) ≤ ((r.iHi : ℚ) : ℝ))
    (ht1 : ∀ u : ℝ, ((xVal r.a r.m : ℚ) : ℝ) ≤ u → u ≤ 2 * ((xVal r.a r.m : ℚ) : ℝ) →
      ((r.m1l : ℚ) : ℝ) ≤ (u - Chebyshev.psi u) / Real.sqrt u ∧
        (u - Chebyshev.psi u) / Real.sqrt u ≤ ((r.m1h : ℚ) : ℝ)) :
    ((r'.iLo : ℚ) : ℝ) ≤
      ∫ u in (100 : ℝ)..((xVal r'.a r'.m : ℚ) : ℝ), (u - Chebyshev.psi u) / (u * Real.log u ^ 2) ∧
      ∫ u in (100 : ℝ)..((xVal r'.a r'.m : ℚ) : ℝ),
        (u - Chebyshev.psi u) / (u * Real.log u ^ 2) ≤ ((r'.iHi : ℚ) : ℝ) := by
  have ⟨hgLo, _⟩ := G3_bounds_of_checkRow hcr
  have ⟨_, hg'Hi⟩ := G3_bounds_of_checkRow hcr'
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hcr
  obtain ⟨⟨⟨⟨⟨⟨hm1lQ, hm1hQ⟩, hm⟩, _⟩, _⟩, _⟩, _⟩ := hcr
  have hm1l : ((r.m1l : ℚ) : ℝ) ≤ 0 := by exact_mod_cast hm1lQ
  have hm1h : (0 : ℝ) ≤ ((r.m1h : ℚ) : ℝ) := by exact_mod_cast hm1hQ
  simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq] at hstep
  obtain ⟨⟨⟨⟨hxleQ, hx2Q⟩, _⟩, hiLoQ⟩, hiHiQ⟩ := hstep
  set x0 : ℝ := ((xVal r.a r.m : ℚ) : ℝ)
  set x1 : ℝ := ((xVal r'.a r'.m : ℚ) : ℝ)
  have hx0_e16 : Real.exp 16 ≤ x0 := xVal_ge_exp16 hm
  have hx0_ge100 : (100 : ℝ) ≤ x0 := by
    have h100_e16 : (100 : ℝ) ≤ Real.exp 16 :=
      (by norm_num : (100 : ℝ) ≤ (2.7182818283 : ℝ) ^ (16 : ℕ)).trans (by simpa using exp_ge_pow_nat 16)
    exact h100_e16.trans hx0_e16
  have hx0_le_x1 : x0 ≤ x1 := by dsimp [x0, x1]; exact_mod_cast hxleQ
  have hx1_le_2x0 : x1 ≤ 2 * x0 := by dsimp [x0, x1]; exact_mod_cast hx2Q
  have hsplit : ∫ u in (100 : ℝ)..x1, (u - Chebyshev.psi u) / (u * Real.log u ^ 2) =
      (∫ u in (100 : ℝ)..x0, (u - Chebyshev.psi u) / (u * Real.log u ^ 2)) +
        ∫ u in x0..x1, (u - Chebyshev.psi u) / (u * Real.log u ^ 2) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sub_psi_div (by norm_num) hx0_ge100)
      (intervalIntegrable_sub_psi_div (by linarith) hx0_le_x1)).symm
  have ⟨hseg_lo, hseg_hi⟩ := row_integral_bounds hx0_e16 hx0_le_x1 hm1l hm1h
    (fun u hu1 hu2 => ht1 u hu1 (hu2.trans hx1_le_2x0))
  have hdG : G3 x1 - G3 x0 ≤ ((r'.gHi : ℚ) : ℝ) - ((r.gLo : ℚ) : ℝ) := by linarith
  have hiLoR : ((r'.iLo : ℚ) : ℝ) ≤
      ((r.iLo : ℚ) : ℝ) + ((r.m1l : ℚ) : ℝ) * (((r'.gHi : ℚ) : ℝ) - ((r.gLo : ℚ) : ℝ)) := by
    exact_mod_cast hiLoQ
  have hiHiR : ((r.iHi : ℚ) : ℝ) + ((r.m1h : ℚ) : ℝ) * (((r'.gHi : ℚ) : ℝ) - ((r.gLo : ℚ) : ℝ)) ≤
      ((r'.iHi : ℚ) : ℝ) := by
    exact_mod_cast hiHiQ
  rw [hsplit]
  constructor
  · have := mul_le_mul_of_nonpos_left hdG hm1l
    linarith
  · have := mul_le_mul_of_nonneg_left hdG hm1h
    linarith

private lemma chain_sound :
    ∀ (L : List RowCert),
      L.all checkRow = true →
      checkChain L = true →
      (∀ r ∈ L, ∀ u : ℝ, ((xVal r.a r.m : ℚ) : ℝ) ≤ u → u ≤ 2 * ((xVal r.a r.m : ℚ) : ℝ) →
        ((r.m1l : ℚ) : ℝ) ≤ (u - Chebyshev.psi u) / Real.sqrt u ∧
          (u - Chebyshev.psi u) / Real.sqrt u ≤ ((r.m1h : ℚ) : ℝ)) →
      (∀ r, L.head? = some r →
        ((r.iLo : ℚ) : ℝ) ≤
          ∫ u in (100 : ℝ)..((xVal r.a r.m : ℚ) : ℝ),
            (u - Chebyshev.psi u) / (u * Real.log u ^ 2) ∧
        ∫ u in (100 : ℝ)..((xVal r.a r.m : ℚ) : ℝ),
            (u - Chebyshev.psi u) / (u * Real.log u ^ 2) ≤ ((r.iHi : ℚ) : ℝ)) →
      ∀ r ∈ L, ∀ t : ℝ, ((xVal r.a r.m : ℚ) : ℝ) ≤ t → t ≤ 2 * ((xVal r.a r.m : ℚ) : ℝ) →
        ((r.m2l : ℚ) : ℝ) ≤ (li t - riemannPrimeCounting t) * Real.log t / Real.sqrt t ∧
          (li t - riemannPrimeCounting t) * Real.log t / Real.sqrt t ≤ ((r.m2h : ℚ) : ℝ)
  | [], _, _, _, _, r, hr => by simp at hr
  | [r0], hall, _, ht1, hhead, r, hr => by
    simp only [List.mem_singleton] at hr
    subst hr
    simp only [List.all_cons, List.all_nil, Bool.and_true] at hall
    have ⟨hIlo, hIhi⟩ := hhead r rfl
    exact row_table2_bounds hall hIlo hIhi (ht1 r (by simp))
  | r0 :: r1 :: rest, hall, hch, ht1, hhead, r, hr => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨hcr0, hcr1, hcrest⟩ := hall
    simp only [checkChain, Bool.and_eq_true] at hch
    obtain ⟨hstep, hch'⟩ := hch
    have ⟨hIlo0, hIhi0⟩ := hhead r0 rfl
    have ht1_0 := ht1 r0 (by simp)
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact row_table2_bounds hcr0 hIlo0 hIhi0 ht1_0
    · have ⟨hIlo1, hIhi1⟩ := step_integral_bounds hcr0 hcr1 hstep hIlo0 hIhi0 ht1_0
      exact chain_sound (r1 :: rest)
        (by simp [hcr1, hcrest])
        hch'
        (fun s hs => ht1 s (List.mem_cons_of_mem r0 hs))
        (fun s hs => by simp at hs; subst hs; exact ⟨hIlo1, hIhi1⟩)
        r hr'

/-! ### Exact correspondence between `certs` and `Buthe.v1.table_1` / `Buthe.v1.table_2` -/

private lemma certs_map_table1 :
    certs.map (fun r => (((xVal r.a r.m : ℚ) : ℝ), ((r.m1l : ℚ) : ℝ), ((r.m1h : ℚ) : ℝ))) =
      Buthe.v1.table_1 := by
  simp only [certs, Buthe.v1.table_1, List.map_cons, List.map_nil, xVal]
  repeat
    (apply congrArg₂ List.cons
     · exact Prod.ext (by norm_num) (Prod.ext (by norm_num) (by norm_num)))
  rfl

private lemma certs_map_table2 :
    certs.map (fun r => (((xVal r.a r.m : ℚ) : ℝ), ((r.m2l : ℚ) : ℝ), ((r.m2h : ℚ) : ℝ))) =
      Buthe.v1.table_2 := by
  simp only [certs, Buthe.v1.table_2, List.map_cons, List.map_nil, xVal]
  repeat
    (apply congrArg₂ List.cons
     · exact Prod.ext (by norm_num) (Prod.ext (by norm_num) (by norm_num)))
  rfl

/-! ### Main challenge theorem -/

theorem main_proof
    (heq62 : ButheNumerics.v1.eq_6_2)
    (htable1 : Buthe.v1.table_1_interval_bounds) :
    ButheTable2.v1.table_2_interval_bounds := by
  have ht1_certs : ∀ r ∈ certs, ∀ u : ℝ,
      ((xVal r.a r.m : ℚ) : ℝ) ≤ u → u ≤ 2 * ((xVal r.a r.m : ℚ) : ℝ) →
      ((r.m1l : ℚ) : ℝ) ≤ (u - Chebyshev.psi u) / Real.sqrt u ∧
        (u - Chebyshev.psi u) / Real.sqrt u ≤ ((r.m1h : ℚ) : ℝ) := by
    intro r hr u hu1 hu2
    have hmem : (((xVal r.a r.m : ℚ) : ℝ), ((r.m1l : ℚ) : ℝ), ((r.m1h : ℚ) : ℝ)) ∈
        Buthe.v1.table_1 := by
      rw [← certs_map_table1]
      exact List.mem_map_of_mem hr
    exact htable1 _ hmem u hu1 hu2
  have hhead : ∀ r, certs.head? = some r →
      ((r.iLo : ℚ) : ℝ) ≤
        ∫ u in (100 : ℝ)..((xVal r.a r.m : ℚ) : ℝ),
          (u - Chebyshev.psi u) / (u * Real.log u ^ 2) ∧
      ∫ u in (100 : ℝ)..((xVal r.a r.m : ℚ) : ℝ),
          (u - Chebyshev.psi u) / (u * Real.log u ^ 2) ≤ ((r.iHi : ℚ) : ℝ) := by
    intro r hr
    have hinit : checkInit r = true := by
      simp only [certs, List.head?_cons, Option.some.injEq] at hr
      subst hr
      norm_num [checkInit]
    have hcr0 : checkRow r = true := by
      have hmem : r ∈ certs := List.mem_of_head? hr
      exact List.all_eq_true.mp certs_all_rows r hmem
    have ⟨_, hg0Hi⟩ := G3_bounds_of_checkRow hcr0
    simp only [checkInit, Bool.and_eq_true, decide_eq_true_eq] at hinit
    obtain ⟨⟨⟨ha0, hm5⟩, hiLoQ⟩, hiHiQ⟩ := hinit
    have hx0_eq : ((xVal r.a r.m : ℚ) : ℝ) = (10 : ℝ) ^ (10 : ℕ) := by
      rw [ha0, hm5, xVal_cast]; norm_num
    rw [hx0_eq] at hg0Hi ⊢
    have h100_le : (100 : ℝ) ≤ (10 : ℝ) ^ (10 : ℕ) := by norm_num
    have hint_main := intervalIntegrable_sub_psi_div (by norm_num) h100_le
    have hint_base := (contOn_inv_sqrt_log_sq (by norm_num) h100_le).intervalIntegrable (μ := volume)
    have hJ_ub : ∫ u in (100 : ℝ)..((10 : ℝ) ^ (10 : ℕ)), 1 / (Real.sqrt u * Real.log u ^ 2) ≤
        G3 ((10 : ℝ) ^ (10 : ℕ)) := integral_100_le_G3 exp16_le_ten_pow_ten
    have hJ_ub' : ∫ u in (100 : ℝ)..((10 : ℝ) ^ (10 : ℕ)), 1 / (Real.sqrt u * Real.log u ^ 2) ≤
        ((r.gHi : ℚ) : ℝ) := hJ_ub.trans hg0Hi
    have hrewrite : ∀ u ∈ Icc (100 : ℝ) ((10 : ℝ) ^ (10 : ℕ)),
        (u - Chebyshev.psi u) / (u * Real.log u ^ 2) =
          ((u - Chebyshev.psi u) / Real.sqrt u) * (1 / (Real.sqrt u * Real.log u ^ 2)) := by
      intro u hu
      have hu_pos : 0 < u := by linarith [hu.1]
      have hsq_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
      have hlog_pos : 0 < Real.log u := Real.log_pos (by linarith [hu.1])
      have hsq2 : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu_pos.le
      field_simp [hu_pos.ne', hsq_pos.ne', hlog_pos.ne']
      rw [hsq2]; ring
    have hiLoR : ((r.iLo : ℚ) : ℝ) ≤ (-0.8 : ℝ) * ((r.gHi : ℚ) : ℝ) := by
      have : ((r.iLo : ℚ) : ℝ) ≤ ((-80 / 100 : ℚ) : ℝ) * ((r.gHi : ℚ) : ℝ) := by
        exact_mod_cast hiLoQ
      norm_num at this; linarith
    have hiHiR : (0.81 : ℝ) * ((r.gHi : ℚ) : ℝ) ≤ ((r.iHi : ℚ) : ℝ) := by
      have : ((81 / 100 : ℚ) : ℝ) * ((r.gHi : ℚ) : ℝ) ≤ ((r.iHi : ℚ) : ℝ) := by
        exact_mod_cast hiHiQ
      norm_num at this; linarith
    constructor
    · have h1 : (-0.8 : ℝ) *
          ∫ u in (100 : ℝ)..((10 : ℝ) ^ (10 : ℕ)), 1 / (Real.sqrt u * Real.log u ^ 2) ≤
          ∫ u in (100 : ℝ)..((10 : ℝ) ^ (10 : ℕ)),
            (u - Chebyshev.psi u) / (u * Real.log u ^ 2) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on h100_le (hint_base.const_mul (-0.8)) hint_main
          fun u hu => ?_
        rw [hrewrite u hu]
        have hu5 : u ≤ 5 * (10 : ℝ) ^ (10 : ℕ) := by linarith [hu.2]
        exact mul_le_mul_of_nonneg_right (heq62 u hu.1 hu5).1 (by positivity)
      have h2 := mul_le_mul_of_nonpos_left hJ_ub' (by norm_num : (-0.8 : ℝ) ≤ 0)
      linarith
    · have h1 : ∫ u in (100 : ℝ)..((10 : ℝ) ^ (10 : ℕ)),
            (u - Chebyshev.psi u) / (u * Real.log u ^ 2) ≤
          (0.81 : ℝ) *
          ∫ u in (100 : ℝ)..((10 : ℝ) ^ (10 : ℕ)), 1 / (Real.sqrt u * Real.log u ^ 2) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on h100_le hint_main (hint_base.const_mul 0.81)
          fun u hu => ?_
        rw [hrewrite u hu]
        have hu5 : u ≤ 5 * (10 : ℝ) ^ (10 : ℕ) := by linarith [hu.2]
        exact mul_le_mul_of_nonneg_right (heq62 u hu.1 hu5).2 (by positivity)
      have h2 := mul_le_mul_of_nonneg_left hJ_ub' (by norm_num : (0 : ℝ) ≤ 0.81)
      linarith
  have hmain := chain_sound certs certs_all_rows certs_chain ht1_certs hhead
  intro p hp t ht1 ht2
  rw [← certs_map_table2] at hp
  rcases List.mem_map.mp hp with ⟨r, hr, rfl⟩
  exact hmain r hr t ht1 ht2

end ButheTable2Sol

theorem ButheTable2.v1.challenge_table_2_interval_bounds
    (buthenumerics_v1_eq_6_2 : ButheNumerics.v1.eq_6_2)
    (buthe_v1_table_1_interval_bounds : Buthe.v1.table_1_interval_bounds) :
    ButheTable2.v1.table_2_interval_bounds :=
  ButheTable2Sol.main_proof buthenumerics_v1_eq_6_2 buthe_v1_table_1_interval_bounds
