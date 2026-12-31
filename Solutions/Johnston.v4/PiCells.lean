/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import SmallRange
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The upper bound on li minus the prime count for 2657 to 5000

Use Joshua Pinckard's `SmallRange` certificate at 3000, integrating backwards
by the midpoint bound. On each unit interval we charge the entire increase
in li before counting the next prime. All bounds are scaled by `SCALE`.
-/

namespace Johnston.v4

open IEANTN Real ButheNumericsRiemannPi.v1.Dev

private lemma li_start : li 2657 ≤ (399700000000 : ℝ) / SCALE := by
  have hu := (st3000_valid rfl).2.2.2.1
  norm_num [st3000, SCALE] at hu
  have hm : log (((2657 : ℝ) + 3000) / 2) ≤ 7.96 := by
    have hc : (logRat 5657 2).2 ≤ 7960000000 := by decide +kernel
    have h := (logRat_spec (a := 5657) (b := 2) (by decide) (by decide) (by decide)).2
    push_cast at h
    rw [show (2657 : ℝ) + 3000 = 5657 by norm_num]
    refine h.trans ?_
    have : ((logRat 5657 2).2 : ℝ) ≤ 7960000000 := by exact_mod_cast hc
    norm_num [SCALE]
    linarith
  have h := midpoint_le_integral (by norm_num) (by norm_num) hm
  rw [← li_sub_li (by norm_num) (by norm_num)] at h
  norm_num [SCALE]
  linarith

private def primeStep (n : ℕ) : ℕ :=
  if (if n % 2 = 0 then 2 else minFacLoop n 3 34) = n then 1 else 0

private lemma count_step {n : ℕ} (hn : 1 ≤ n) (hu : n + 1 ≤ 5000) :
    Nat.primeCounting (n + 1) = Nat.primeCounting n + primeStep (n + 1) := by
  let m := n + 1
  let p := if m % 2 = 0 then 2 else minFacLoop m 3 34
  have hp : p.Prime ∧ p ∣ m := by
    dsimp only [p]
    split
    · exact ⟨Nat.prime_two, Nat.dvd_of_mod_eq_zero (by assumption)⟩
    · refine minFacLoop_spec 34 m 3 (by omega) (by omega) le_rfl rfl (by omega) ?_
      intro k hk hk'
      have : k = 2 := by omega
      subst k
      omega
  have he : p = m ↔ m.Prime :=
    ⟨fun e ↦ e ▸ hp.1, fun h ↦ (Nat.prime_dvd_prime_iff_eq hp.1 h).mp hp.2⟩
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ]
  change _ = _ + if p = m then 1 else 0
  simp only [he, m]

private def tally (n p : ℕ) : ℕ → ℕ
  | 0 => p
  | k + 1 => forceNat (n + 1) fun m ↦
    forceNat (p + primeStep m) fun q ↦ tally m q k

private lemma tally_spec (k n : ℕ) (hn : 1 ≤ n) (hu : n + k ≤ 5000) :
    tally n (Nat.primeCounting n) k = Nat.primeCounting (n + k) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [tally, forceNat_eq, ← count_step hn (by omega)]
    rw [ih (n + 1) (by omega) (by omega), show n + 1 + k = n + (k + 1) by omega]

set_option maxRecDepth 6000 in
private lemma count_start : Nat.primeCounting 2657 = 384 := by
  rw [← tally_spec 2656 1 le_rfl (by decide)]
  change tally 1 0 2656 = 384
  decide +kernel

private def walk (n p u l : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => forceNat (u + ceilDiv (SCALE * SCALE) l) fun v ↦
    ((v - p * SCALE) * 8 * 31416) ^ 2 < n * l ^ 2 * 10000 ^ 2 &&
    forceNat (n + 1) fun m ↦
    forceNat (p + primeStep m) fun q ↦
    forceNat (l + logStepLo n) fun r ↦ walk m q v r k

set_option maxRecDepth 6000 in
private lemma walk_check : walk 2657 384 399700000000 (logRat 2657 1).1 2344 = true := by
  decide +kernel

private lemma li_next {n l u : ℕ} (hn : 2 ≤ n) (hl : 0 < l)
    (hlog : (l : ℝ) / SCALE ≤ log n) (hu : li n ≤ (u : ℝ) / SCALE) :
    li ((n + 1 : ℕ) : ℝ) ≤ ((u + ceilDiv (SCALE * SCALE) l : ℕ) : ℝ) / SCALE := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) < n := by linarith
  have hs := SCALE_pos
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hi := real_le_ceilDiv (SCALE * SCALE) l hl
  rw [Nat.cast_mul] at hi
  rw [Nat.cast_add u, add_div, Nat.cast_add n, Nat.cast_one]
  apply sub_le_iff_le_add'.mp
  apply le_trans (sub_le_sub_left hu _)
  rw [li_sub_li hn' (by linarith)]
  calc
    _ ≤ ∫ _t in (n : ℝ)..(n : ℝ) + 1, 1 / ((l : ℝ) / SCALE) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (intervalIntegrable_inv_log hn1 (by linarith)) intervalIntegrable_const fun t ht ↦ ?_
      exact one_div_le_one_div_of_le (by positivity)
        (hlog.trans (log_le_log (by positivity) ht.1))
    _ = ((SCALE : ℝ) * SCALE / l) / SCALE := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_right hi hs.le

private lemma cell_bound {n p v l : ℕ} {x : ℝ} (hn : 2 ≤ n) (hx : (n : ℝ) ≤ x)
    (hlog : (l : ℝ) / SCALE ≤ log n)
    (ht : ((v - p * SCALE) * 8 * 31416) ^ 2 < n * l ^ 2 * 10000 ^ 2) :
    (v : ℝ) / SCALE - p < √x * log x / (8 * π) := by
  let d := v - p * SCALE
  have hs := SCALE_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd : (v : ℝ) ≤ d + (p : ℝ) * SCALE := by
    exact_mod_cast (Nat.sub_le_iff_le_add.mp le_rfl : v ≤ d + p * SCALE)
  have ht' : ((d : ℝ) * 8 * 31416) ^ 2 < (n : ℝ) * (l : ℝ) ^ 2 * 10000 ^ 2 := by
    exact_mod_cast ht
  have hb : (d : ℝ) * 8 * 31416 < √(n : ℝ) * l * 10000 := by
    by_contra! he
    apply ht'.not_ge
    have hh := pow_le_pow_left₀ (by positivity) he 2
    rw [mul_pow (√(n : ℝ) * l), mul_pow (√(n : ℝ)), sq_sqrt hn'.le] at hh
    exact hh
  calc
    _ ≤ (d : ℝ) / SCALE := by rw [sub_le_iff_le_add, div_le_iff₀ hs, add_mul,
        div_mul_cancel₀ _ hs.ne']; exact hd
    _ < √(n : ℝ) * ((l : ℝ) / SCALE) / (8 * 3.1416) := by
      field_simp
      linarith
    _ ≤ _ := by
      have hxlog := hlog.trans (log_le_log hn' hx)
      have hp := pi_lt_d4.le
      have hpos : 0 ≤ log x := le_trans (by positivity) hxlog
      gcongr

private lemma walk_sound {x : ℝ} (hu : x ≤ 5000) {k n p u l : ℕ}
    (hw : walk n p u l k = true) (hn : 2 ≤ n) (hp : Nat.primeCounting n = p)
    (hi : li n ≤ (u : ℝ) / SCALE) (hl : 0 < l) (hlog : (l : ℝ) / SCALE ≤ log n)
    (hx : (n : ℝ) ≤ x) (hx' : x < ((n + k : ℕ) : ℝ)) :
    li x - primeCounting x < √x * log x / (8 * π) := by
  induction k generalizing n p u l with
  | zero => simp at hx'; linarith
  | succ k ih =>
    simp only [walk, forceNat_eq, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨ht, hw⟩ := hw
    have hnext := li_next hn hl hlog hi
    by_cases h : x < (n : ℝ) + 1
    · have hf := (Nat.floor_eq_iff' (by omega : n ≠ 0)).mpr ⟨hx, h⟩
      have hx2 : 2 ≤ x := le_trans (by exact_mod_cast hn) hx
      have hub : x ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; exact h.le
      rw [primeCounting, hf, hp]
      exact lt_of_le_of_lt (sub_le_sub_right ((li_mono hx2 hub).trans hnext) _)
        (cell_bound hn hx hlog ht)
    · have hm : ((n + 1 : ℕ) : ℝ) ≤ x := by push_cast; linarith
      refine ih hw (by omega) ?_ hnext (by omega) ?_ hm ?_
      · rw [count_step (by omega) (by exact_mod_cast hm.trans hu), hp]
      · rw [Nat.cast_add, add_div]
        linarith [(logStep_spec (show 1 ≤ n by omega)).1]
      · push_cast at hx' ⊢; linarith

lemma pi_cells {x : ℝ} (hl : 2657 ≤ x) (hu : x ≤ 5000) :
    li x - primeCounting x < √x * log x / (8 * π) := by
  refine walk_sound hu walk_check (by decide) count_start ?_ (by decide +kernel) ?_ ?_ ?_
  · simpa only [Nat.cast_ofNat] using li_start
  · simpa only [Nat.cast_one, div_one] using
      (logRat_spec (a := 2657) (b := 1) (by decide) (by decide) (by decide)).1
  · norm_num; exact hl
  · norm_num; linarith

end Johnston.v4
