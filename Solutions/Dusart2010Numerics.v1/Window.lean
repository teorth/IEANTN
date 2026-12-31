/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
import Sieve

/-!
# Window sums for `θ` and the check at prime endpoints

A window holds `W = f n` consecutive odd numbers `a + 2 i`. By concavity, `W log (a + 2 i)` is at
least `(W - i) log a + i log (a + 2 W)`, so the primes of the window contribute at least a
combination of their number and of the sum of their indices `i`. Both are read off the sieve bits
of one residue class mod `f` by a single reduction mod `(2 ^ f - 1) ^ 2`, since
`2 ^ (f q) ≡ 1 + q (2 ^ f - 1)`.
-/

set_option maxHeartbeats 1000000

namespace ThetaEndpoints.ThetaSieve

open Finset

/-- Evaluate `n` once, then continue with its value. -/
def seq {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

lemma seq_eq {α : Type} (n : ℕ) (k : ℕ → α) : seq n k = k n := by cases n <;> rfl

/-- Sum over the `f` residue classes of the bits of `y`. -/
def wsum (W f g uu u A D y : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | j + 1, acc =>
    seq (((y >>> j) &&& g) % uu) fun r =>
      seq (acc + (r % u) * (W * A + j * D) + (r / u) * (f * D)) fun acc' =>
        wsum W f g uu u A D y j acc'

lemma land_geom {f : ℕ} (hf : 0 < f) (n j y : ℕ) :
    (y >>> j) &&& geom f n = encF f n (fun q => (y.testBit (j + f * q)).toNat) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, geom_eq_encF hf,
    encF_testBit hf _ _ (fun _ => Nat.one_lt_two_pow (by omega)),
    encF_testBit hf _ _ (fun _ => lt_of_le_of_lt (Bool.toNat_le _) (Nat.one_lt_two_pow (by omega))),
    Nat.testBit_shiftRight]
  by_cases h0 : i % f = 0
  · have hi : f * (i / f) = i := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0)
    rw [h0, hi]
    cases y.testBit (j + i) <;> simp
  · have h1 : Nat.testBit 1 (i % f) = false := by
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero.not.mpr h0 |> Bool.eq_false_iff.mpr]
    have h2 : ((y.testBit (j + f * (i / f))).toNat).testBit (i % f) = false := by
      cases y.testBit (j + f * (i / f)) <;> simp [h1]
    rw [h1, h2]; simp

lemma encF_mod (f u : ℕ) (hu : 2 ^ f = u + 1) : ∀ (n : ℕ) (c : ℕ → ℕ),
    encF f n c ≡ (∑ q ∈ range n, c q) + u * (∑ q ∈ range n, q * c q) [MOD u * u] := by
  intro n
  induction n with
  | zero => intro c; simp [encF, Nat.ModEq]
  | succ n ih =>
    intro c
    have h := ih (fun j => c (j + 1))
    rw [encF, hu, Finset.sum_range_succ', Finset.sum_range_succ']
    have hs : ∑ q ∈ range n, (q + 1) * c (q + 1) =
        (∑ q ∈ range n, q * c (q + 1)) + ∑ q ∈ range n, c (q + 1) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun q _ => by ring
    rw [hs]
    have h2 := (h.mul_left (u + 1)).add_left (c 0)
    refine h2.trans ?_
    set P := ∑ q ∈ range n, c (q + 1)
    set M := ∑ q ∈ range n, q * c (q + 1)
    have e : c 0 + (u + 1) * (P + u * M) = (P + c 0 + u * (M + P + 0 * c 0)) + u * u * M := by ring
    rw [e]
    simp [Nat.ModEq]

lemma residue {n u N P M : ℕ} (hn : 1 ≤ n) (hg : n + u * (n * n) < u * u)
    (h : N ≡ P + u * M [MOD u * u]) (hP : P ≤ n) (hM : M ≤ n * n) :
    N % (u * u) % u = P ∧ N % (u * u) / u = M := by
  have hu : n < u := by
    by_contra hc
    push Not at hc
    have : u * u ≤ u * (n * n) := Nat.mul_le_mul_left u (by nlinarith)
    omega
  have hlt : P + u * M < u * u := by
    have := Nat.mul_le_mul_left u hM; omega
  have hN : N % (u * u) = P + u * M := by rw [h, Nat.mod_eq_of_lt hlt]
  rw [hN]
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]

lemma wsum_eq {f n u : ℕ} (hf : 0 < f) (hn : 1 ≤ n) (hu : 2 ^ f = u + 1)
    (hg : n + u * (n * n) < u * u) (W A D y : ℕ) : ∀ (J acc : ℕ),
    wsum W f (geom f n) (u * u) u A D y J acc = acc +
      ∑ j ∈ range J, ∑ q ∈ range n, (y.testBit (j + f * q)).toNat * (W * A + (j + f * q) * D) := by
  intro J
  induction J with
  | zero => intro acc; simp [wsum]
  | succ J ih =>
    intro acc
    rw [wsum, seq_eq, seq_eq, ih, land_geom hf]
    set c : ℕ → ℕ := fun q => (y.testBit (J + f * q)).toNat with hc
    have hc1 : ∀ q, c q ≤ 1 := fun q => Bool.toNat_le _
    have hP : ∑ q ∈ range n, c q ≤ n := by
      simpa using Finset.sum_le_card_nsmul (range n) c 1 fun q _ => hc1 q
    have hM : ∑ q ∈ range n, q * c q ≤ n * n := by
      have := Finset.sum_le_card_nsmul (range n) (fun q => q * c q) n fun q hq => by
        have := Finset.mem_range.1 hq; have := hc1 q; nlinarith
      simpa using this
    obtain ⟨h1, h2⟩ := residue hn hg (encF_mod f u hu n c) hP hM
    rw [h1, h2, Finset.sum_range_succ]
    have e : ∑ q ∈ range n, c q * (W * A + (J + f * q) * D) =
        (∑ q ∈ range n, c q) * (W * A + J * D) + (∑ q ∈ range n, q * c q) * (f * D) := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [e]; ring

lemma sum_classes (f : ℕ) (F : ℕ → ℕ) : ∀ n, ∑ i ∈ range (f * n), F i =
    ∑ j ∈ range f, ∑ q ∈ range n, F (j + f * q) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_range_succ, Nat.add_comm (f * n) j]

/-- The chord of `log` over `[a, a + 2W]` lies below `log`. -/
lemma chord {a W i : ℕ} (ha : 1 ≤ a) (hi : i < W) {A D : ℕ} (hA : (A : ℝ) ≤ Q * Real.log a)
    (hB : ((A + D : ℕ) : ℝ) ≤ Q * Real.log (a + 2 * W : ℕ)) :
    ((W * A + i * D : ℕ) : ℝ) ≤ W * (Q * Real.log (a + 2 * i : ℕ)) := by
  have hW : (0 : ℝ) < W := by exact_mod_cast (by omega : 0 < W)
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hiW : (i : ℝ) ≤ W := by exact_mod_cast hi.le
  have hi0 : (0 : ℝ) ≤ i := by positivity
  have hb0 : (0 : ℝ) < ((a + 2 * W : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a + 2 * W)
  have hcc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 ha0) (Set.mem_Ioi.2 hb0)
    (div_nonneg (by linarith) hW.le : (0 : ℝ) ≤ (W - i : ℝ) / W)
    (div_nonneg hi0 hW.le : (0 : ℝ) ≤ (i : ℝ) / W) (by field_simp; ring)
  simp only [smul_eq_mul] at hcc
  have he : (W - i : ℝ) / W * a + (i : ℝ) / W * ((a + 2 * W : ℕ) : ℝ) = ((a + 2 * i : ℕ) : ℝ) := by
    push_cast; field_simp; ring
  rw [he] at hcc
  have hQ := Q_pos
  have h1 : (W - i : ℝ) * Real.log a + i * Real.log (a + 2 * W : ℕ) ≤ W * Real.log (a + 2 * i : ℕ) := by
    have := mul_le_mul_of_nonneg_left hcc hW.le
    calc _ = (W : ℝ) * ((W - i : ℝ) / W * Real.log a + (i : ℝ) / W * Real.log (a + 2 * W : ℕ)) := by
            field_simp
      _ ≤ _ := this
  push_cast at hB ⊢
  push_cast at h1
  nlinarith [mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ W - i),
    mul_le_mul_of_nonneg_left hB hi0, mul_le_mul_of_nonneg_left h1 hQ.le]

/-- Bit `i` of `x` says whether `a + 2i` is prime, below `E`. -/
def Good (E a x : ℕ) : Prop := ∀ i, a + 2 * i < E → (x.testBit i = true ↔ (a + 2 * i).Prime)

/-- What is known at `a`: the survivor bits, a lower bound for `θ(a - 1)` and one for `log a`. -/
def Inv (E a x lo A : ℕ) : Prop :=
  a % 2 = 1 ∧ 3 ≤ a ∧ Good E a x ∧ (lo : ℝ) ≤ Q * th (a - 1) ∧ (A : ℝ) ≤ Q * Real.log a

/-- `20 (b - 2 - lo/Q) (H/Q)² ≤ a`, cleared of denominators. -/
def endOK (a b lo H : Nat) : Bool := 20 * ((b - 2) * Q - lo) * H ^ 2 ≤ a * Q ^ 3

/-- `k` windows of `W = f n` odd numbers each. -/
def blk (chk : Bool) (E W f n g u H : Nat) :
    Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat × Nat)
  | 0, a, x, lo, A => some (a, x, lo, A)
  | k + 1, a, x, lo, A =>
    seq (a + 2 * W) fun b =>
      if (b ≤ E) && (!chk || endOK a b lo H) then
        seq (LLo b) fun B => seq (B - A) fun D => seq (x % 2 ^ W) fun y =>
          seq (lo + wsum W f g (u * u) u A D y f 0 / W) fun lo' => seq (A + D) fun A' =>
            seq (x >>> W) fun x' => blk chk E W f n g u H k b x' lo' A'
      else none

lemma window_sound {E a x lo A f n u : ℕ} (hf : 0 < f) (hn : 1 ≤ n) (hu : 2 ^ f = u + 1)
    (hg : n + u * (n * n) < u * u) (hb : a + 2 * (f * n) ≤ E) (h : Inv E a x lo A) :
    Inv E (a + 2 * (f * n)) (x >>> (f * n))
      (lo + wsum (f * n) f (geom f n) (u * u) u A (LLo (a + 2 * (f * n)) - A) (x % 2 ^ (f * n)) f 0 / (f * n))
      (A + (LLo (a + 2 * (f * n)) - A)) := by
  obtain ⟨hodd, h3, hG, hlo, hA⟩ := h
  set W := f * n with hW
  have hWpos : 0 < W := Nat.mul_pos hf hn
  set D := LLo (a + 2 * W) - A with hD
  have hB : ((A + D : ℕ) : ℝ) ≤ Q * Real.log (a + 2 * W : ℕ) := by
    rcases le_total A (LLo (a + 2 * W)) with hle | hle
    · rw [hD, Nat.add_sub_cancel' hle]; exact LLo_le (by omega)
    · rw [hD, Nat.sub_eq_zero_of_le hle, add_zero]
      refine hA.trans (mul_le_mul_of_nonneg_left ?_ Q_pos.le)
      exact Real.log_le_log (by exact_mod_cast (by omega : 0 < a)) (by exact_mod_cast (by omega))
  refine ⟨by omega, by omega, ?_, ?_, hB⟩
  · intro i hi
    rw [Nat.testBit_shiftRight, hG (W + i) (by omega)]
    rw [show a + 2 * (W + i) = a + 2 * W + 2 * i by ring]
  · set T := wsum W f (geom f n) (u * u) u A D (x % 2 ^ W) f 0 with hT
    have hTe : T = ∑ i ∈ range W, (if (a + 2 * i).Prime then 1 else 0) * (W * A + i * D) := by
      rw [hT, wsum_eq hf hn hu hg, zero_add, ← sum_classes f
        (fun i => ((x % 2 ^ W).testBit i).toNat * (W * A + i * D)) n, ← hW]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiW := Finset.mem_range.1 hi
      rw [Nat.testBit_mod_two_pow]
      simp only [hiW, decide_true, Bool.true_and]
      have := hG i (by omega)
      by_cases hp : (a + 2 * i).Prime
      · rw [this.2 hp]; simp [hp]
      · rw [Bool.eq_false_iff.2 (fun h => hp (this.1 h))]; simp [hp]
    have hWR : (0 : ℝ) < W := by exact_mod_cast hWpos
    have hTR : (T : ℝ) ≤ W * (Q * oblock a W) := by
      rw [hTe, oblock, Finset.mul_sum, Finset.mul_sum]
      push_cast
      refine Finset.sum_le_sum fun i hi => ?_
      have hc := chord (a := a) (by omega) (Finset.mem_range.1 hi) hA hB
      split_ifs
      · push_cast at hc ⊢; linarith
      · simp
    have hdiv : ((T / W : ℕ) : ℝ) ≤ Q * oblock a W := by
      refine Nat.cast_div_le.trans ?_
      rw [div_le_iff₀ hWR]; linarith
    rw [th_block h3 hodd W]
    push_cast; linarith

lemma end_sound {a b lo H h p : ℕ} (hH : Q * Real.log h ≤ (H : ℝ)) (hbh : b ≤ h) (ha : 3 ≤ a)
    (hodd : a % 2 = 1) (hbodd : b % 2 = 1) (hlo : (lo : ℝ) ≤ Q * th (a - 1)) (hok : endOK a b lo H = true)
    (hp : p.Prime) (hap : a ≤ p) (hpb : p < b) :
    (p : ℝ) - Chebyshev.theta (↑(p - 1 : ℕ)) ≤ 0.05 * p / Real.log p ^ 2 := by
  have hp2 : p ≤ b - 2 := by
    have := hp.eq_one_or_self_of_dvd 2
    by_contra hc
    have : 2 ∣ p := by omega
    omega
  have hQ := Q_pos
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
  have hl : 0 < Real.log p := Real.log_pos (by linarith)
  have hlH : Q * Real.log p ≤ H := le_trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by linarith) (by exact_mod_cast (by omega))) hQ.le) hH
  have hth : th (a - 1) ≤ Chebyshev.theta (↑(p - 1 : ℕ)) :=
    Chebyshev.theta_mono (by exact_mod_cast (by omega : a - 1 ≤ p - 1))
  rw [le_div_iff₀ (by positivity)]
  set d : ℝ := p - Chebyshev.theta (↑(p - 1 : ℕ)) with hd
  rcases le_or_gt d 0 with h0 | h0
  · nlinarith [mul_nonneg (neg_nonneg.2 h0) (sq_nonneg (Real.log p))]
  have hdle : Q * d ≤ (((b - 2) * Q - lo : ℕ) : ℝ) := by
    have h1 : (((b - 2) * Q : ℕ) : ℝ) - lo ≤ (((b - 2) * Q - lo : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add]; exact_mod_cast (by omega : (b - 2) * Q ≤ (b - 2) * Q - lo + lo)
    have h2 : (p : ℝ) * Q ≤ (((b - 2) * Q : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_right Q hp2
    nlinarith
  have hok' : 20 * (((b - 2) * Q - lo : ℕ) : ℝ) * (H : ℝ) ^ 2 ≤ a * (Q : ℝ) ^ 3 := by
    unfold endOK at hok; exact_mod_cast (by simpa using hok)
  have hsq : (Q * Real.log p) ^ 2 ≤ (H : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hlH 2
  have hmul : (Q * d) * (Q * Real.log p) ^ 2 ≤ (((b - 2) * Q - lo : ℕ) : ℝ) * (H : ℝ) ^ 2 :=
    mul_le_mul hdle hsq (by positivity) (by positivity)
  have hap' : (a : ℝ) ≤ p := by exact_mod_cast hap
  have h3 : (Q : ℝ) ^ 3 * (20 * (d * Real.log p ^ 2)) ≤ (Q : ℝ) ^ 3 * p := by
    calc (Q : ℝ) ^ 3 * (20 * (d * Real.log p ^ 2)) = 20 * ((Q * d) * (Q * Real.log p) ^ 2) := by ring
      _ ≤ a * (Q : ℝ) ^ 3 := by linarith
      _ ≤ (Q : ℝ) ^ 3 * p := by nlinarith [pow_pos hQ 3]
  have h4 := le_of_mul_le_mul_left h3 (pow_pos hQ 3)
  linarith

/-- The claim at the primes of `[a, b)`. -/
def Ends (a b : ℕ) : Prop := ∀ p : ℕ, p.Prime → a ≤ p → p < b →
  (p : ℝ) - Chebyshev.theta (↑(p - 1 : ℕ)) ≤ 0.05 * p / Real.log p ^ 2

lemma Ends.trans {a b c : ℕ} (h1 : Ends a b) (h2 : Ends b c) : Ends a c := fun p hp ha hc =>
  (lt_or_ge p b).elim (h1 p hp ha) fun h => h2 p hp h hc

theorem blk_sound {chk : Bool} {E f n u H h : ℕ} (hf : 0 < f) (hn : 1 ≤ n) (hu : 2 ^ f = u + 1)
    (hg : n + u * (n * n) < u * u) (hH : Q * Real.log h ≤ (H : ℝ)) (hE : E ≤ h) :
    ∀ (k a x lo A a' x' lo' A' : ℕ),
      blk chk E (f * n) f n (geom f n) u H k a x lo A = some (a', x', lo', A') →
      Inv E a x lo A → Inv E a' x' lo' A' ∧ a ≤ a' ∧ (chk = true → Ends a a') := by
  intro k
  induction k with
  | zero =>
    intro a x lo A a' x' lo' A' hb hI
    simp only [blk, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hb
    exact ⟨hI, le_rfl, fun _ p _ h1 h2 => by omega⟩
  | succ k ih =>
    intro a x lo A a' x' lo' A' hb hI
    simp only [blk, seq_eq] at hb
    split_ifs at hb with hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hc
    have hstep := window_sound hf hn hu hg hc.1 hI
    obtain ⟨h1, h2, h3⟩ := ih _ _ _ _ _ _ _ _ hb hstep
    refine ⟨h1, by omega, fun hk => Ends.trans ?_ (h3 hk)⟩
    intro p hp hap hpb
    have hok : endOK a (a + 2 * (f * n)) lo H = true := by
      rcases hc.2 with h | h
      · rw [hk] at h; exact absurd h (by simp)
      · exact h
    exact end_sound hH (hc.1.trans hE) hI.2.1 hI.1 hstep.1 hI.2.2.2.1 hok hp hap hpb

/-- Run blocks `(f, n, k)`: `k` windows of `f n` odd numbers. -/
def runB (chk : Bool) (E H : Nat) : List (Nat × Nat × Nat) → Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | [], a, _, lo, _ => some (a, lo)
  | (f, n, k) :: bs, a, x, lo, A =>
    seq (geom f n) fun g => seq (2 ^ f - 1) fun u => seq (f * n) fun W =>
      if 0 < f && 1 ≤ n && n + u * (n * n) < u * u then
        match blk chk E W f n g u H k a x lo A with
        | some (a', x', lo', A') => runB chk E H bs a' x' lo' A'
        | none => none
      else none

theorem runB_sound {chk : Bool} {E H h : ℕ} (hH : Q * Real.log h ≤ (H : ℝ)) (hE : E ≤ h) :
    ∀ (bs : List (ℕ × ℕ × ℕ)) (a x lo A a' lo' : ℕ), runB chk E H bs a x lo A = some (a', lo') →
      Inv E a x lo A → (a' % 2 = 1 ∧ 3 ≤ a' ∧ (lo' : ℝ) ≤ Q * th (a' - 1)) ∧ (chk = true → Ends a a') := by
  intro bs
  induction bs with
  | nil =>
    intro a x lo A a' lo' hr hI
    simp only [runB, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨⟨hI.1, hI.2.1, hI.2.2.2.1⟩, fun _ p _ h1 h2 => by omega⟩
  | cons b bs ih =>
    obtain ⟨f, n, k⟩ := b
    intro a x lo A a' lo' hr hI
    simp only [runB, seq_eq] at hr
    split_ifs at hr with hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hf, hn⟩, hg⟩ := hc
    split at hr
    · next a1 x1 lo1 A1 hblk =>
      have hu : 2 ^ f = (2 ^ f - 1) + 1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
      obtain ⟨h1, h2, h3⟩ := blk_sound hf hn hu hg hH hE _ _ _ _ _ _ _ _ _ hblk hI
      obtain ⟨h4, h5⟩ := ih _ _ _ _ _ _ hr h1
      exact ⟨h4, fun hk => (h3 hk).trans (h5 hk)⟩
    · exact absurd hr (by simp)

/-- One sieve segment `[L, E)`, `E = L + 2W`: from `lo ≤ Q θ(L - 1)` to `lo' ≤ Q θ(E - 1)`. -/
def segB (chk : Bool) (L W lo : Nat) (bs : List (Nat × Nat × Nat)) (E lo' : Nat) : Bool :=
  segRange 3 L W && E == L + 2 * W &&
    seq (survivors L W) fun x => seq (LLo L) fun A => seq (LHi E) fun H =>
      match runB chk E H bs L x lo A with
      | some (a, l) => a == E && Nat.ble lo' l
      | none => false

/-- What is carried from one segment to the next. -/
def At (L lo : ℕ) : Prop := (lo : ℝ) ≤ Q * th (L - 1)

theorem segB_sound {chk : Bool} {L W lo E lo' : ℕ} {bs : List (ℕ × ℕ × ℕ)}
    (h : segB chk L W lo bs E lo' = true) (hI : At L lo) : At E lo' ∧ (chk = true → Ends L E) := by
  simp only [segB, seq_eq, Bool.and_eq_true, segRange, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hL, h3⟩, hB⟩, hE⟩, hr⟩ := h
  subst hE
  split at hr
  · next a l hrun =>
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hr
    obtain ⟨rfl, hl⟩ := hr
    have hinv : Inv (L + 2 * W) L (survivors L W) lo (LLo L) :=
      ⟨hL, h3, fun i hi => survivors_prime hL h3 hB (by omega), hI, LLo_le (by omega)⟩
    obtain ⟨⟨_, _, h6⟩, h7⟩ := runB_sound (le_LHi (n := L + 2 * W) (by omega)) le_rfl _ _ _ _ _ _ _ hrun hinv
    exact ⟨le_trans (by exact_mod_cast hl) h6, h7⟩
  · exact absurd hr (by simp)

/-- The first segment, `[3, 3 + 2W)`, by the logarithms of products of primes. -/
def startB (W lo' : Nat) : Bool :=
  match baseSeg (LLo 2) (LHi 2) 3 W with
  | some (l, _) => Nat.ble lo' l
  | none => false

theorem startB_sound {W lo' : ℕ} (h : startB W lo' = true) : At (3 + 2 * W) lo' := by
  unfold startB baseSeg at h
  split at h
  · next l r hr =>
    split_ifs at hr with hs
    simp only [segRange, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
    have hB := hs.2
    have := accSeg_sound (L := 3) (by norm_num) (by norm_num) hB (W / 64 + 1) (LLo 2) (LHi 2) 0 W l r (by omega) (by omega)
      (by simpa using hr) (by simpa using Inv_three)
    exact le_trans (by exact_mod_cast Nat.le_of_ble_eq_true h) this.1
  · exact absurd h (by simp)

end ThetaEndpoints.ThetaSieve
