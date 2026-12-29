/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard, Teddy Tennant
-/
import JYDefs
import JYLog
import JYLi

/-! # The small range for π

The constant in `small_pi` is **0.058**, not 0.055: just below 97 the
ratio `(li x - primeCounting x) / x` exceeds 0.056. To save the gap between
successive integers, bound `li x - 0.058 * x` by its value at the right
endpoint, not `li x` alone.
-/

namespace JY

open Real IEANTN

namespace SmallPi

/- Trial division from Teddy Tennant's `Solutions/JohnstonYangCounterexamples.v1/Primes.lean`. -/
/-- Trial division by `d, d + 1, …` for at most `k` steps, stopping once `d * d > n`. -/
def noDivisorFrom (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, d => n < d * d || (n % d != 0 && noDivisorFrom n k (d + 1))

theorem noDivisorFrom_iff (n k d : ℕ) :
    noDivisorFrom n k d = true ↔ ∀ m, d ≤ m → m < d + k → m * m ≤ n → ¬m ∣ n := by
  induction k generalizing d with
  | zero => simp only [noDivisorFrom, true_iff]; intro m h1 h2; omega
  | succ k ih =>
    simp only [noDivisorFrom, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
      bne_iff_ne, ne_eq, ih]
    constructor
    · rintro (h | ⟨hd, h⟩) m hm1 hm2 hm3
      · exact absurd (Nat.mul_le_mul hm1 hm1) (by omega)
      · rcases hm1.eq_or_lt with rfl | hm1
        · exact fun hdvd ↦ hd (Nat.mod_eq_zero_of_dvd hdvd)
        · exact h m hm1 (by omega) hm3
    · intro h
      by_cases hn : n < d * d
      · exact Or.inl hn
      · exact Or.inr ⟨fun h0 ↦ h d le_rfl (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h0),
          fun m hm1 hm2 ↦ h m (by omega) (by omega)⟩

/-- A primality test the kernel can run quickly. -/
def isPrime (n : ℕ) : Bool := 2 ≤ n && noDivisorFrom n n 2

theorem isPrime_iff (n : ℕ) : isPrime n = true ↔ n.Prime := by
  rw [isPrime, Bool.and_eq_true, decide_eq_true_eq, noDivisorFrom_iff, Nat.prime_def_le_sqrt]
  refine and_congr_right fun _ ↦ forall_congr' fun m ↦ ?_
  constructor
  · exact fun h hm hsq ↦ h hm (by nlinarith [Nat.le_sqrt.mp hsq]) (Nat.le_sqrt.mp hsq)
  · exact fun h hm _ hsq ↦ h hm (Nat.le_sqrt.mpr hsq)

/-- Count primes in `(a, a + k]`, starting with the count at `a`. -/
def scan (k a p : ℕ) : ℕ :=
  match k with
  | 0 => p
  | n+1 => forceNat (a+1) fun b ↦
    forceNat (p + if isPrime b then 1 else 0) fun q ↦ scan n b q

lemma scan_spec (k a : ℕ) :
    scan k a (Nat.primeCounting a) = Nat.primeCounting (a + k) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    have hs : Nat.primeCounting a + (if isPrime (a + 1) then 1 else 0) =
        Nat.primeCounting (a + 1) := by
      unfold Nat.primeCounting Nat.primeCounting'
      rw [Nat.count_succ _ (a + 1)]
      simp only [isPrime_iff]
    simp only [scan, forceNat_eq, hs, ih, show a + 1 + k = a + (k + 1) by omega]

/- The upper step and its soundness proof are from Joshua Pinckard's
`Solutions/ButheNumericsPi.v1/Sieve.lean` with an increased fixed-point scale. -/
def LI_SCALE : ℕ := 100000

/-- Upper bound on `LI_SCALE * (li b - li a)` from convex trapezoid quadrature. -/
def liStepHi (a b : ℕ) : ℕ :=
  forceNat (logLoNat a) fun la ↦
  forceNat (logLoNat b) fun lb ↦
  forceNat (2 * la * lb) fun den ↦
  ((b - a) * LI_SCALE * LOG_SCALE * (la + lb) + den - 1) / den

private lemma liStepHi_sound {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 100000)
    (hla : 0 < logLoNat a) (hlb : 0 < logLoNat b) :
    IEANTN.li (b : ℝ) - IEANTN.li (a : ℝ) ≤ ((liStepHi a b : ℕ) : ℝ) / (LI_SCALE : ℝ) := by
  have ha_r : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hab_r : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have htrap := li_sub_li_le_trapezoid ha_r hab_r
  have hlogA := (log_bounds_of_pos (by omega : 1 ≤ a) (by omega)).1
  have hlogB := (log_bounds_of_pos (by omega : 1 ≤ b) (by omega)).1
  have hS : (0 : ℝ) < (LOG_SCALE : ℝ) := by norm_num [LOG_SCALE]
  have hLI : (0 : ℝ) < (LI_SCALE : ℝ) := by norm_num [LI_SCALE]
  have hla_r : (0 : ℝ) < (logLoNat a : ℝ) := Nat.cast_pos.mpr hla
  have hlb_r : (0 : ℝ) < (logLoNat b : ℝ) := Nat.cast_pos.mpr hlb
  have hinvA : 1 / Real.log (a : ℝ) ≤ (LOG_SCALE : ℝ) / (logLoNat a : ℝ) := by
    have hpos : (0 : ℝ) < (logLoNat a : ℝ) / (LOG_SCALE : ℝ) := div_pos hla_r hS
    calc 1 / Real.log (a : ℝ) ≤ 1 / ((logLoNat a : ℝ) / (LOG_SCALE : ℝ)) :=
          one_div_le_one_div_of_le hpos hlogA
      _ = (LOG_SCALE : ℝ) / (logLoNat a : ℝ) := by field_simp [hla_r.ne', hS.ne']
  have hinvB : 1 / Real.log (b : ℝ) ≤ (LOG_SCALE : ℝ) / (logLoNat b : ℝ) := by
    have hpos : (0 : ℝ) < (logLoNat b : ℝ) / (LOG_SCALE : ℝ) := div_pos hlb_r hS
    calc 1 / Real.log (b : ℝ) ≤ 1 / ((logLoNat b : ℝ) / (LOG_SCALE : ℝ)) :=
          one_div_le_one_div_of_le hpos hlogB
      _ = (LOG_SCALE : ℝ) / (logLoNat b : ℝ) := by field_simp [hlb_r.ne', hS.ne']
  have hba_nn : (0 : ℝ) ≤ ((b : ℝ) - (a : ℝ)) / 2 := by linarith
  have hstep1 : ((b : ℝ) - (a : ℝ)) / 2 * (1 / Real.log (a : ℝ) + 1 / Real.log (b : ℝ)) ≤
      ((b : ℝ) - (a : ℝ)) / 2 * ((LOG_SCALE : ℝ) / (logLoNat a : ℝ) + (LOG_SCALE : ℝ) / (logLoNat b : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hba_nn
  have hden_pos : 0 < 2 * logLoNat a * logLoNat b :=
    Nat.mul_pos (Nat.mul_pos (by decide) hla) hlb
  have hceil := real_div_le_nat_ceil
    ((b - a) * LI_SCALE * LOG_SCALE * (logLoNat a + logLoNat b))
    (2 * logLoNat a * logLoNat b) hden_pos
  have hba_cast : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub hab
  have halg : ((b : ℝ) - (a : ℝ)) / 2 *
      ((LOG_SCALE : ℝ) / (logLoNat a : ℝ) + (LOG_SCALE : ℝ) / (logLoNat b : ℝ)) =
      ((((b - a) * LI_SCALE * LOG_SCALE * (logLoNat a + logLoNat b) : ℕ) : ℝ) /
        ((2 * logLoNat a * logLoNat b : ℕ) : ℝ)) / (LI_SCALE : ℝ) := by
    push_cast [hba_cast]
    field_simp [hla_r.ne', hlb_r.ne', hLI.ne']
    ring
  have hdiv : ((((b - a) * LI_SCALE * LOG_SCALE * (logLoNat a + logLoNat b) : ℕ) : ℝ) /
        ((2 * logLoNat a * logLoNat b : ℕ) : ℝ)) / (LI_SCALE : ℝ) ≤
      ((liStepHi a b : ℕ) : ℝ) / (LI_SCALE : ℝ) :=
    div_le_div_of_nonneg_right (by simpa [liStepHi, forceNat_eq] using hceil) hLI.le
  linarith

/-- Right endpoint lower sum, rounded down to the same scale. -/
def liStepLo (a b : ℕ) : ℕ := (b - a) * LI_SCALE * LOG_SCALE / logHiNat b

/-- Use unit steps until the last tight interval is passed, then a geometric mesh. -/
def step (a : ℕ) : ℕ := if a < 102 then 1 else a / 20

/-- Verify both inequalities on the mesh. Above 71, compare `li - 0.058 * id`
at the next node with the current prime count, and the next prime count with
`li + 0.058 * id` at the current node. -/
def check : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, a, _, _, _ => Nat.ble 2658 a
  | n+1, a, p, lo, hi =>
    forceNat (a + step a) fun b ↦
    forceNat (scan (step a) a p) fun q ↦
    forceNat (hi + liStepHi a b) fun v ↦
    (Nat.ble b 3000 && Nat.ble 1 (logLoNat a) && Nat.ble 1 (logLoNat b) &&
      (Nat.ble b 71 || (Nat.ble v (p * LI_SCALE + 5800 * b) &&
        Nat.ble (q * LI_SCALE) (lo + 5800 * a)))) &&
      forceNat (lo + liStepLo a b) fun u ↦ check n b q u v

private theorem verified : check 168 3 2 0 225500 = true := by decide +kernel

private lemma liStepLo_sound {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 3000) :
    (liStepLo a b : ℝ) / LI_SCALE ≤ li b - li a := by
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hlog : 0 < log (b : ℝ) := log_pos (by linarith)
  have hlog' := (log_bounds_of_pos (by omega : 1 ≤ b) (by omega)).2
  have hS : (0 : ℝ) < LOG_SCALE := by norm_num [LOG_SCALE]
  have hL : (0 : ℝ) < LI_SCALE := by norm_num [LI_SCALE]
  have hhi := (div_pos_iff_of_pos_right hS).mp (hlog.trans_le hlog')
  refine le_trans ?_ (li_sub_li_ge ha' hab')
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hlog hlog')
    (sub_nonneg.mpr hab'))
  refine le_trans (div_le_div_of_nonneg_right
    (nat_div_le_real_div _ _ (Nat.cast_pos.mp hhi)) hL.le) ?_
  push_cast [Nat.cast_sub hab]
  apply le_of_eq
  field_simp

private lemma li_slope {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) (hy : y ≤ 3000) :
    li x - 0.058 * x ≤ li y - 0.058 * y := by
  have hl : log y ≤ 12 := by
    have h := log_le_log (by linarith : 0 < y) (by linarith : y ≤ (2 : ℝ)^12)
    rw [log_pow] at h
    norm_num at h
    linarith [log_two_lt_d9]
  have h : 0.058 ≤ 1 / log y := by
    rw [le_div_iff₀ (log_pos (by linarith))]; linarith
  linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hxy), li_sub_li_ge hx hxy]

private lemma interval_bound {x : ℝ} {a b lo hi : ℕ}
    (ha : 2 ≤ a) (hax : (a : ℝ) ≤ x) (hxb : x ≤ b) (hb : b ≤ 3000)
    (hlo : (lo : ℝ) / LI_SCALE ≤ li a) (hhi : li b ≤ (hi : ℝ) / LI_SCALE)
    (hc : hi ≤ Nat.primeCounting a * LI_SCALE + 5800 * b)
    (hd : Nat.primeCounting b * LI_SCALE ≤ lo + 5800 * a) :
    |primeCounting x - li x| ≤ 0.058 * x := by
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (b : ℝ) ≤ 3000 := by exact_mod_cast hb
  have hp : (Nat.primeCounting a : ℝ) ≤ primeCounting x := by
    unfold primeCounting
    exact_mod_cast Nat.monotone_primeCounting (Nat.le_floor hax)
  have hq : primeCounting x ≤ (Nat.primeCounting b : ℝ) := by
    unfold primeCounting
    exact_mod_cast Nat.monotone_primeCounting (Nat.floor_le_of_le hxb)
  have hc' : (hi : ℝ) ≤ Nat.primeCounting a * (100000 : ℝ) + 5800 * b := by
    unfold LI_SCALE at hc; exact_mod_cast hc
  have hd' : Nat.primeCounting b * (100000 : ℝ) ≤ (lo : ℝ) + 5800 * a := by
    unfold LI_SCALE at hd; exact_mod_cast hd
  norm_num [LI_SCALE] at hlo hhi
  rw [abs_le]
  constructor
  · linarith only [li_slope (ha'.trans hax) hxb hb', hp, hhi, hc']
  · linarith only [li_mono ha' hax, hq, hlo, hd', hax]

private lemma sound {x : ℝ} (hx : 71 ≤ x) (hmax : x ≤ 2657) (n : ℕ) {a lo hi : ℕ}
    (ha : 2 ≤ a) (hax : (a : ℝ) ≤ x) (hlo : (lo : ℝ) / LI_SCALE ≤ li a)
    (hhi : li a ≤ (hi : ℝ) / LI_SCALE)
    (hc : check n a (Nat.primeCounting a) lo hi = true) :
    |primeCounting x - li x| ≤ 0.058 * x := by
  induction n generalizing a lo hi with
  | zero =>
    have h : (2658 : ℝ) ≤ a := by exact_mod_cast Nat.ble_eq.mp hc
    linarith
  | succ n ih =>
    simp only [check, forceNat_eq, scan_spec, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hc
    set b := a + step a
    obtain ⟨⟨⟨⟨hb, hla⟩, hlb⟩, ht⟩, hr⟩ := hc
    have hab : a ≤ b := Nat.le_add_right _ _
    have hu := liStepHi_sound ha hab (by omega) hla hlb
    have hv : li b ≤ ((hi + liStepHi a b : ℕ) : ℝ) / LI_SCALE := by
      rw [Nat.cast_add hi, add_div]; linarith
    rcases le_or_gt (b : ℝ) x with hbx | hxb
    · refine ih (ha.trans hab) hbx ?_ hv hr
      rw [Nat.cast_add, add_div]
      linarith [liStepLo_sound ha hab hb]
    · rcases ht with ht | ⟨ht₁, ht₂⟩
      · have : (b : ℝ) ≤ 71 := by exact_mod_cast ht
        linarith
      · exact interval_bound ha hax hxb.le hb hlo hv ht₁ ht₂

end SmallPi

/-- The prime-counting estimate on the initial interval, by direct quadrature. -/
theorem small_pi {x : ℝ} (h : 71 ≤ x) (hx : x ≤ 2657) :
    |IEANTN.primeCounting x - IEANTN.li x| ≤ 0.058 * x := by
  refine SmallPi.sound h hx 168 (a := 3) (lo := 0) (hi := 225500) (by decide) ?_ ?_ ?_ ?_
  · norm_num; linarith
  · simpa using li_three_nonneg
  · norm_num [SmallPi.LI_SCALE]; linarith [li_three_le]
  · rw [show Nat.primeCounting 3 = 2 by decide]
    exact SmallPi.verified

end JY
