/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.BKLNW.v1.Conclusions
import IEANTN.Nodes.Buthe2016.v1.Conclusions
import IEANTN.Nodes.Hiary2016.v1.Conclusions
import IEANTN.Nodes.JohnstonYang.v1.Conclusions
import IEANTN.Nodes.MT.v1.Conclusions
import IEANTN.Nodes.PlattTrudgian.v1.Conclusions
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Johnston and Yang, Corollary 1.2

Adapted from `JohnstonYang.v3/Solution.lean` and `JohnstonYang.v2/JYLargeTheta.lean`.
For `log x ≤ 36` the first row suffices, using `0 ≤ θ x ≤ ψ x`. Above that threshold,
BKLNW at `b = 7` gives `ψ x - θ x ≤ 22 √x`, absorbed by the extra `0.01` in every row.
The RH and Büthe hypotheses in the challenge are not needed.
-/

namespace JClass

open IEANTN Real

private lemma exp_le_pow (n : ℕ) : exp n ≤ (2.7182818286 : ℝ) ^ n := by
  rw [← exp_one_pow]
  exact pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le n

/-- One piece of the small range: `a ≤ L^1.515` and `0.8274 s ≤ n`. -/
private lemma piece {L s a : ℝ} (n : ℕ) (ha0 : 0 ≤ a) (ha : a ≤ L ^ (1.515 : ℝ))
    (hs : 0.8274 * s ≤ n) (hnum : 1 ≤ 9.40 * a / (2.7182818286 : ℝ) ^ n) :
    1 ≤ 9.40 * L ^ (1.515 : ℝ) * exp (-0.8274 * s) := by
  have he : (1 : ℝ) / (2.7182818286 : ℝ) ^ n ≤ exp (-0.8274 * s) := by
    calc (1 : ℝ) / (2.7182818286 : ℝ) ^ n ≤ 1 / exp n :=
          one_div_le_one_div_of_le (exp_pos _) (exp_le_pow n)
      _ = exp (-(n : ℝ)) := by rw [exp_neg, one_div]
      _ ≤ exp (-0.8274 * s) := exp_le_exp.mpr (by linarith)
  have hL : 0 ≤ L ^ (1.515 : ℝ) := ha0.trans ha
  calc (1 : ℝ) ≤ 9.40 * a / (2.7182818286 : ℝ) ^ n := hnum
    _ = 9.40 * a * (1 / (2.7182818286 : ℝ) ^ n) := by ring
    _ ≤ 9.40 * L ^ (1.515 : ℝ) * exp (-0.8274 * s) := by gcongr

/-- The first row's factor is at least `1 / 9.40` on `[log 2, 36]`. -/
private lemma small_factor {L : ℝ} (h1 : log 2 ≤ L) (h2 : L ≤ 36) :
    1 ≤ 9.40 * L ^ (1.515 : ℝ) * exp (-0.8274 * L ^ ((1 : ℝ) / 2)) := by
  have hl2 := log_two_gt_d9
  have hL0 : 0 < L := by linarith
  set s := L ^ ((1 : ℝ) / 2) with hs_def
  have hs0 : 0 ≤ s := rpow_nonneg hL0.le _
  have hs2 : s ^ 2 = L := by rw [hs_def, ← sqrt_eq_rpow, sq_sqrt hL0.le]
  have hself : 1 ≤ L → L ≤ L ^ (1.515 : ℝ) := fun h ↦ by
    simpa using rpow_le_rpow_of_exponent_le h (show (1 : ℝ) ≤ 1.515 by norm_num)
  rcases le_or_gt L 1 with hA | hA
  · have hsq : L ^ 2 ≤ L ^ (1.515 : ℝ) := by
      have := rpow_le_rpow_of_exponent_ge hL0 hA (show (1.515 : ℝ) ≤ 2 by norm_num)
      simpa using this
    have hsqL : (0.6931471803 : ℝ) ^ 2 ≤ L ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (hl2.le.trans h1) 2
    exact piece 1 (by norm_num) (hsqL.trans hsq) (by push_cast; nlinarith) (by norm_num)
  rcases le_or_gt L 4 with hB | hB
  · exact piece 2 (by norm_num) (hA.le.trans (hself hA.le)) (by push_cast; nlinarith)
      (by norm_num)
  rcases le_or_gt L 9 with hC | hC
  · exact piece 3 (by norm_num) (hB.le.trans (hself (by linarith))) (by push_cast; nlinarith)
      (by norm_num)
  rcases le_or_gt L 16 with hD | hD
  · exact piece 4 (by norm_num) (hC.le.trans (hself (by linarith))) (by push_cast; nlinarith)
      (by norm_num)
  · exact piece 5 (by norm_num) (hD.le.trans (hself (by linarith))) (by push_cast; nlinarith)
      (by norm_num)

/-- `x − θ(x)` and `θ(x) − x` from a bound on `ψ(x) − x` and on `ψ(x) − θ(x)`. -/
private lemma abs_theta_sub_le (x d : ℝ) (hd : Chebyshev.psi x - Chebyshev.theta x ≤ d) :
    |Chebyshev.theta x - x| ≤ |Chebyshev.psi x - x| + d := by
  have := Chebyshev.theta_le_psi x
  rw [abs_le]
  constructor <;> linarith [le_abs_self (Chebyshev.psi x - x), neg_abs_le (Chebyshev.psi x - x)]

/-- `L ≤ 36`, first row. -/
private lemma small_case {x : ℝ} (hx : 2 ≤ x) (hL : log x ≤ 36)
    (hψ : Eψ x ≤ admissibleBound 9.39 1.515 0.8274 1 x) :
    Eθ x ≤ admissibleBound (9.39 + 0.01) 1.515 0.8274 1 x := by
  have hx0 : 0 < x := by linarith
  have hlog : log 2 ≤ log x := log_le_log (by norm_num) hx
  unfold admissibleBound at hψ ⊢
  simp only [div_one] at hψ ⊢
  set g := log x ^ (1.515 : ℝ) * exp (-0.8274 * log x ^ ((1 : ℝ) / 2)) with hg
  have hg0 : 0 ≤ g := by
    have : 0 ≤ log x := (log_pos (by norm_num : (1 : ℝ) < 2)).le.trans hlog
    positivity
  have hF : 1 ≤ 9.40 * g := by rw [hg, ← mul_assoc]; exact small_factor hlog hL
  have hψ' : |Chebyshev.psi x - x| ≤ x * (9.39 * g) := by
    unfold Eψ at hψ; rw [div_le_iff₀ hx0] at hψ
    exact hψ.trans_eq (by rw [hg]; ring)
  unfold Eθ
  rw [div_le_iff₀ hx0]
  have := Chebyshev.theta_le_psi x
  have := Chebyshev.theta_nonneg x
  rw [abs_le]
  constructor <;> nlinarith [le_abs_self (Chebyshev.psi x - x)]

private lemma f_le {y : ℝ} (hy : 1 ≤ y) (hn : ⌊log y / log 2⌋₊ ≤ 11) :
    BKLNW.v1.f y ≤ 9 := by
  let n := ⌊log y / log 2⌋₊
  have hc : (Finset.Icc 3 n).card ≤ 9 := by
    change n ≤ 11 at hn
    rw [Nat.card_Icc]
    omega
  calc
    BKLNW.v1.f y ≤ ∑ _k ∈ Finset.Icc 3 n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' : (3 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      exact rpow_le_one_of_one_le_of_nonpos hy
        (sub_nonpos.mpr (one_div_le_one_div_of_le (by norm_num) hk'))
    _ ≤ 9 := by simpa using (show ((Finset.Icc 3 n).card : ℝ) ≤ 9 by exact_mod_cast hc)

private lemma a₂_seven_le : BKLNW.v1.a₂ 7 ≤ 20 := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hn : ⌊7 / log 2⌋₊ < 11 := by
    rw [Nat.floor_lt (by positivity), div_lt_iff₀ h₂]
    push_cast
    linarith [log_two_gt_d9]
  unfold BKLNW.v1.a₂
  refine le_trans (mul_le_mul_of_nonneg_left (max_le ?_ ?_ : _ ≤ (9 : ℝ))
    (by norm_num)) (by norm_num)
  · apply f_le (one_le_exp_iff.mpr (by norm_num))
    rw [log_exp]
    exact hn.le
  · apply f_le (one_le_pow₀ (by norm_num))
    rw [log_pow, mul_div_cancel_right₀ _ h₂.ne', Nat.floor_natCast]
    exact hn

private lemma gap_le (hb : BKLNW.v1.corollary_5_1) {x : ℝ} (hx : exp 36 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 22 * √x := by
  have hx₁ : 1 ≤ x := (one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 36)).trans hx
  have h₁₀ : 1 ≤ log 10 := (le_log_iff_exp_le (by norm_num)).mpr (by linarith [exp_one_lt_three])
  have h := hb 7 le_rfl (by linarith) x ((exp_le_exp.mpr (by norm_num)).trans hx)
  calc
    Chebyshev.psi x - Chebyshev.theta x ≤
        2 * x ^ ((1 : ℝ) / 2) + 20 * x ^ ((1 : ℝ) / 2) := by
      refine h.le.trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) ?_)
      exact mul_le_mul a₂_seven_le (rpow_le_rpow_of_exponent_le hx₁ (by norm_num))
        (by positivity) (by norm_num)
    _ = 22 * √x := by rw [sqrt_eq_rpow]; ring

/-- `L ≥ 36`, any row with `B ≥ 0` and `C ≤ 1.1`. -/
private lemma large_case {A B C x : ℝ} (hB : 0 ≤ B) (hC : C ≤ 1.1) (hx : exp 36 ≤ x)
    (hb : BKLNW.v1.corollary_5_1) (hψ : Eψ x ≤ admissibleBound A B C 1 x) :
    Eθ x ≤ admissibleBound (A + 0.01) B C 1 x := by
  have hx0 : 0 < x := (exp_pos 36).trans_le hx
  have hL : 36 ≤ log x := by rwa [le_log_iff_exp_le hx0]
  unfold admissibleBound at hψ ⊢
  simp only [div_one] at hψ ⊢
  set L := log x with hL_def
  set s := L ^ ((1 : ℝ) / 2) with hs_def
  have hs0 : 0 ≤ s := rpow_nonneg (by linarith) _
  have hs2 : s ^ 2 = L := by rw [hs_def, ← sqrt_eq_rpow, sq_sqrt (by linarith)]
  have hs6 : 6 ≤ s := by nlinarith
  have hLB : 1 ≤ L ^ B := one_le_rpow (by linarith) hB
  -- `√x = exp (L / 2)`
  have hsqrt : √x = exp (L / 2) := by rw [exp_half, hL_def, exp_log hx0]
  have he11 : (2200 : ℝ) ≤ exp (L / 2 - 1.1 * s) := by
    calc
      (2200 : ℝ) ≤ 2.5 ^ (11 : ℕ) := by norm_num
      _ ≤ exp 1 ^ (11 : ℕ) := by gcongr; linarith [exp_one_gt_d9]
      _ ≤ exp (L / 2 - 1.1 * s) := by
        rw [← exp_nat_mul, exp_le_exp]
        push_cast
        nlinarith
  -- the `ψ − θ` term
  have hd : (Chebyshev.psi x - Chebyshev.theta x) / x ≤ 0.01 * (L ^ B * exp (-C * s)) := by
    have h1 := gap_le hb hx
    rw [hsqrt] at h1
    have hxe : x = exp (L / 2) * exp (L / 2) := by
      rw [← exp_add, add_halves, hL_def, exp_log hx0]
    have hCs : exp (-1.1 * s) ≤ exp (-C * s) := exp_le_exp.mpr (by nlinarith)
    have hsplit : exp (-1.1 * s) = exp (L / 2 - 1.1 * s) * exp (-(L / 2)) := by
      rw [← exp_add]; ring_nf
    have hinv : exp (L / 2) * exp (-(L / 2)) = 1 := by rw [← exp_add]; simp
    rw [div_le_iff₀ hx0]
    have hE := exp_pos (L / 2)
    have hE' := exp_pos (-(L / 2))
    calc Chebyshev.psi x - Chebyshev.theta x ≤ 22 * exp (L / 2) := h1
      _ = 0.01 * (2200 * exp (-(L / 2))) * x := by
          rw [hxe]; linear_combination (-22 * exp (L / 2)) * hinv
      _ ≤ 0.01 * (exp (L / 2 - 1.1 * s) * exp (-(L / 2))) * x := by gcongr
      _ = 0.01 * exp (-1.1 * s) * x := by rw [hsplit]
      _ ≤ 0.01 * (1 * exp (-C * s)) * x := by gcongr; simpa using hCs
      _ ≤ 0.01 * (L ^ B * exp (-C * s)) * x := by gcongr
  have habs := abs_theta_sub_le x _ le_rfl
  unfold Eθ
  unfold Eψ at hψ
  calc |Chebyshev.theta x - x| / x
      ≤ (|Chebyshev.psi x - x| + (Chebyshev.psi x - Chebyshev.theta x)) / x := by gcongr
    _ = |Chebyshev.psi x - x| / x + (Chebyshev.psi x - Chebyshev.theta x) / x := add_div _ _ _
    _ ≤ A * L ^ B * exp (-C * s) + 0.01 * (L ^ B * exp (-C * s)) := add_le_add hψ hd
    _ = (A + 0.01) * L ^ B * exp (-C * s) := by ring

/-- What the rows of Table 1 have in common. -/
private lemma row_bounds {X A B C ε : ℝ} (h : (X, A, B, C, ε) ∈ JohnstonYang.v1.table1) :
    0 ≤ B ∧ C ≤ 1.1 := by
  simp only [JohnstonYang.v1.table1, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
    or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    (obtain ⟨-, -, rfl, rfl, -⟩ := h; norm_num)

/-- Only the first row starts below `e^36`. -/
private lemma row_small {X A B C ε : ℝ} (h : (X, A, B, C, ε) ∈ JohnstonYang.v1.table1)
    (hX : X ≤ 36) : X = log 2 ∧ A = 9.39 ∧ B = 1.515 ∧ C = 0.8274 := by
  simp only [JohnstonYang.v1.table1, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
    or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  all_goals (obtain ⟨rfl, -⟩ := h; norm_num at hX)

theorem cor12 (hp : JohnstonYang.v1.theorem_1_1_table_classical)
    (_hr : PlattTrudgian.v1.rh_up_to_exact) (_ht : Buthe2016.v1.theorem_2_theta)
    (hb : BKLNW.v1.corollary_5_1) : JohnstonYang.v1.corollary_1_2 := by
  intro X A B C ε hmem x hx
  have hψ := hp X A B C ε hmem x hx
  rcases le_or_gt (exp 36) x with hbig | hsmall
  · obtain ⟨hB, hC⟩ := row_bounds hmem
    exact large_case hB hC hbig hb hψ
  · have hX : X ≤ 36 := by
      have := hx.trans hsmall.le
      rwa [exp_le_exp] at this
    obtain ⟨rfl, rfl, rfl, rfl⟩ := row_small hmem hX
    have hx2 : 2 ≤ x := by rwa [exp_log (by norm_num)] at hx
    have hL : log x ≤ 36 := by
      rw [← exp_le_exp, exp_log (by linarith)]; exact hsmall.le
    exact small_case hx2 hL hψ

end JClass
