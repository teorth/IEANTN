/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenzhuo Zhao
-/
import Patel.Basic
import Patel.ChengGraham2
import Patel.EulerMaclaurin

/-!
# Range 2 bound for `‖ζ(1 + it)‖` (`t ≥ 47`)

Core Range 2 tail bound (`Patel.zeta_direct_lemma2_tail_bound`), splitting `(N₁, N₂ - 1]` into
`B_m` blocks and `G_m` gaps bounded via `cheng_graham_lemma_2_proved`, plus shared
head/Euler-Maclaurin arithmetic helpers for `Patel.ZetaRange2`.
-/

namespace Patel

open Complex Real Patel2020.v1
open scoped BigOperators

/-! ### Partitioning `Finset.Icc (N₁ + 1) (N₂ - 1)` and applying Lemma 2 -/

private lemma sum_Icc_int_split {M : Type*} [AddCommMonoid M] (f : ℤ → M) {a c b : ℤ}
    (hac : a ≤ c) (hcb : c ≤ b) :
    ∑ n ∈ Finset.Icc (a + 1) b, f n =
      (∑ n ∈ Finset.Icc (a + 1) c, f n) + ∑ n ∈ Finset.Icc (c + 1) b, f n := by
  have h_union : Finset.Icc (a + 1) b = Finset.Icc (a + 1) c ∪ Finset.Icc (c + 1) b := by
    ext n; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have h_disj : Disjoint (Finset.Icc (a + 1) c) (Finset.Icc (c + 1) b) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  rw [h_union, Finset.sum_union h_disj]

private lemma sum_Icc_nat_split_eq {M : Type*} [AddCommMonoid M] (f : ℕ → M) {a b : ℕ}
    (hab : a ≤ b) :
    ∑ n ∈ Finset.Icc 1 b, f n =
      (∑ n ∈ Finset.Icc 1 a, f n) + ∑ n ∈ Finset.Icc (a + 1) b, f n := by
  have h_union : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Icc (a + 1) b := by
    ext n; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have h_disj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) b) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  rw [h_union, Finset.sum_union h_disj]

private lemma sum_Icc_one_nat_real (M : ℕ) :
    2 * ∑ m ∈ Finset.Icc 1 M, (m : ℝ) = (M : ℝ) * ((M : ℝ) + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h_split : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have h_not : M + 1 ∉ Finset.Icc 1 M := by simp only [Finset.mem_Icc]; omega
    rw [h_split, Finset.sum_insert h_not, mul_add, ih]
    push_cast; ring

private lemma zeta_sum_partition {M : ℕ} (hM : 1 ≤ M) (a b : ℕ → ℝ) (z : ℤ → ℂ)
    (hab : ∀ m ∈ Finset.Icc 1 M, a m ≤ b m)
    (hba : ∀ m ∈ Finset.Icc 1 (M - 1), b (m + 1) ≤ a m) :
    ∑ n ∈ Finset.Icc (⌊a M⌋ + 1) ⌊b 1⌋, z n =
      (∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc (⌊a m⌋ + 1) ⌊b m⌋, z n) +
      ∑ m ∈ Finset.Icc 1 (M - 1), ∑ n ∈ Finset.Icc (⌊b (m + 1)⌋ + 1) ⌊a m⌋, z n := by
  suffices h : ∀ k : ℕ, 1 ≤ k → k ≤ M →
      ∑ n ∈ Finset.Icc (⌊a k⌋ + 1) ⌊b 1⌋, z n =
        (∑ m ∈ Finset.Icc 1 k, ∑ n ∈ Finset.Icc (⌊a m⌋ + 1) ⌊b m⌋, z n) +
        ∑ m ∈ Finset.Icc 1 (k - 1), ∑ n ∈ Finset.Icc (⌊b (m + 1)⌋ + 1) ⌊a m⌋, z n from
    h M hM le_rfl
  intro k hk hkM
  have h_chain_all : ∀ j : ℕ, 1 ≤ j → j ≤ M → ⌊a j⌋ ≤ ⌊b 1⌋ := by
    intro j hj hjM
    induction j, hj using Nat.le_induction with
    | base => exact Int.floor_mono (hab 1 (Finset.mem_Icc.2 ⟨le_rfl, hM⟩))
    | succ m hm ih_m =>
      have h1 : ⌊a (m + 1)⌋ ≤ ⌊b (m + 1)⌋ :=
        Int.floor_mono (hab (m + 1) (Finset.mem_Icc.2 ⟨by omega, hjM⟩))
      have h2 : ⌊b (m + 1)⌋ ≤ ⌊a m⌋ :=
        Int.floor_mono (hba m (Finset.mem_Icc.2 ⟨hm, by omega⟩))
      exact h1.trans (h2.trans (ih_m (by omega)))
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hkM' : k ≤ M := by omega
    have hsplit1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot1 : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
    have hk_sub : k + 1 - 1 = k := by omega
    have hsplit2 : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot2 : k ∉ Finset.Icc 1 (k - 1) := by simp only [Finset.mem_Icc]; omega
    have h_abk1 : ⌊a (k + 1)⌋ ≤ ⌊b (k + 1)⌋ :=
      Int.floor_mono (hab (k + 1) (Finset.mem_Icc.2 ⟨by omega, hkM⟩))
    have h_bak : ⌊b (k + 1)⌋ ≤ ⌊a k⌋ :=
      Int.floor_mono (hba k (Finset.mem_Icc.2 ⟨hk, by omega⟩))
    have h_chain : ⌊a k⌋ ≤ ⌊b 1⌋ := h_chain_all k hk hkM'
    rw [sum_Icc_int_split z h_abk1 (h_bak.trans h_chain),
      sum_Icc_int_split z h_bak h_chain, ih hkM']
    have h1 : ∑ m ∈ Finset.Icc 1 (k + 1), ∑ n ∈ Finset.Icc (⌊a m⌋ + 1) ⌊b m⌋, z n =
        (∑ n ∈ Finset.Icc (⌊a (k + 1)⌋ + 1) ⌊b (k + 1)⌋, z n) +
        ∑ m ∈ Finset.Icc 1 k, ∑ n ∈ Finset.Icc (⌊a m⌋ + 1) ⌊b m⌋, z n := by
      rw [hsplit1, Finset.sum_insert hnot1]
    have h2 : ∑ m ∈ Finset.Icc 1 (k + 1 - 1), ∑ n ∈ Finset.Icc (⌊b (m + 1)⌋ + 1) ⌊a m⌋, z n =
        (∑ n ∈ Finset.Icc (⌊b (k + 1)⌋ + 1) ⌊a k⌋, z n) +
        ∑ m ∈ Finset.Icc 1 (k - 1), ∑ n ∈ Finset.Icc (⌊b (m + 1)⌋ + 1) ⌊a m⌋, z n := by
      rw [hk_sub, hsplit2, Finset.sum_insert hnot2]
    rw [h1, h2]
    ring

private lemma zeta_cheng_graham_2_gap_bound {t a b η : ℝ} {k : ℤ}
    (ht : 0 < t) (ha : 0 < a) (hη : 0 < η)
    (hgap : ∀ x ∈ Set.Ioc a b,
      (k : ℝ) + η ≤ t / (2 * π * x) ∧ t / (2 * π * x) ≤ (k : ℝ) + 1 - η) :
    ‖∑ n ∈ Finset.Icc (⌊a⌋ + 1) ⌊b⌋, (n : ℂ) ^ (-(1 + t * I))‖ ≤ (2 / (π * η)) / a := by
  let g : ℝ → ℝ := fun x => (t / (2 * π)) * Real.log x
  let z : ℤ → ℂ := fun n => Complex.exp (2 * π * I * (-g (n : ℝ)))
  have hsum_eq : ∑ n ∈ Finset.Icc (⌊a⌋ + 1) ⌊b⌋, (n : ℂ) ^ (-(1 + t * I)) =
      ∑ n ∈ Finset.Icc (⌊a⌋ + 1) ⌊b⌋, z n / (n : ℂ) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    have hn_gt : (0 : ℝ) < (n : ℝ) := ha.trans (by
      have : (⌊a⌋ + 1 : ℤ) ≤ n := hn.1
      have hlt : a < ((⌊a⌋ + 1 : ℤ) : ℝ) := by push_cast; exact Int.lt_floor_add_one a
      exact hlt.trans_le (by exact_mod_cast this))
    have hn_pos : 0 < n.toNat := by
      have : (0 : ℤ) < n := by exact_mod_cast hn_gt
      omega
    have hn_cast : (n : ℂ) = ((n.toNat : ℕ) : ℂ) := by
      have : n = (n.toNat : ℤ) := by
        have : (0 : ℤ) ≤ n := by exact_mod_cast hn_gt.le
        omega
      exact_mod_cast this
    have hn_rcast : (n : ℝ) = ((n.toNat : ℕ) : ℝ) := by exact_mod_cast hn_cast
    dsimp only [z, g]
    rw [hn_cast, ← cexp_neg_mul_log_eq_cpow hn_pos t]
    congr 2; rw [hn_rcast]; push_cast; ring
  rw [hsum_eq]
  have hB : 0 ≤ 2 / (π * η) := by positivity
  refine abel_summation_Icc_floor_bound ha hB ?_
  intro c hc
  rw [Finset.mem_Icc] at hc
  have hcb : (c : ℝ) ≤ b := (by exact_mod_cast hc.2 : (c : ℝ) ≤ (⌊b⌋ : ℝ)).trans (Int.floor_le b)
  have hsub : Set.Ioc a (c : ℝ) ⊆ Set.Ioc a b := fun x hx => ⟨hx.1, hx.2.trans hcb⟩
  have hg_cont : ContDiffOn ℝ 1 g (Set.Ioc a (c : ℝ)) := by
    refine contDiffOn_const.mul (Real.contDiffOn_log.mono ?_)
    intro x hx; exact (ha.trans hx.1).ne'
  have h_deriv : ∀ x ∈ Set.Ioc a (c : ℝ),
      derivWithin g (Set.Ioc a (c : ℝ)) x = t / (2 * π * x) := by
    intro x hx
    have hx_pos : 0 < x := ha.trans hx.1
    have hd : HasDerivAt g ((t / (2 * π)) * x⁻¹) x :=
      (Real.hasDerivAt_log hx_pos.ne').const_mul (t / (2 * π))
    have h_eq : (t / (2 * π)) * x⁻¹ = t / (2 * π * x) := by ring
    rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioc a (c : ℝ) x hx), h_eq]
  have hg_anti : AntitoneOn (derivWithin g (Set.Ioc a (c : ℝ))) (Set.Ioc a (c : ℝ)) := by
    intro x hx y hy hxy
    rw [h_deriv x hx, h_deriv y hy]
    have hx_pos : 0 < x := ha.trans hx.1
    exact div_le_div_of_nonneg_left ht.le (by positivity) (by nlinarith [Real.pi_pos])
  have hg_dist : ∀ x ∈ Set.Ioc a (c : ℝ),
      (η⁻¹)⁻¹ ≤ distToInteger (derivWithin g (Set.Ioc a (c : ℝ)) x) := by
    intro x hx
    rw [h_deriv x hx, inv_inv]
    have hmem := hgap x (hsub hx)
    exact distToInteger_ge_of_mem_Icc hmem.1 hmem.2 hη.le
  have hcg2 := cheng_graham_lemma_2_proved g a (c : ℝ) η⁻¹ (inv_pos.2 hη) hg_cont
    (Or.inr hg_anti) hg_dist
  rw [Int.floor_intCast] at hcg2
  have hneg := norm_sum_exp_neg (Finset.Icc (⌊a⌋ + 1) c) (fun n => g (n : ℝ))
  change ‖∑ n ∈ Finset.Icc (⌊a⌋ + 1) c, z n‖ ≤ 2 / (π * η)
  dsimp only [z]
  rw [hneg]
  calc ‖∑ n ∈ Finset.Icc (⌊a⌋ + 1) c, Complex.exp (2 * π * I * g (n : ℝ))‖
      ≤ (2 / π) * η⁻¹ := hcg2
    _ = 2 / (π * η) := by ring

/-! ### Core Range 2 tail bound -/

/-- Explicit tail bound on `‖ζ(1 + it) - ∑_{n=1}^{N₁} n^{-1-it}‖` via Lemma 2 and `B3`. -/
theorem zeta_direct_lemma2_tail_bound {t α η₀ : ℝ} {M : ℕ}
    (ht : 0 < t) (hM : 1 ≤ M) (hα : 0 < α) (hη₀ : 0 < η₀)
    (hδM : α / Real.sqrt t * (M : ℝ) < 1 / 2) (hδη : α / Real.sqrt t ≤ η₀)
    (hN₁ : 2 ≤ ⌊t / (2 * π * (M : ℝ) * (1 + α / Real.sqrt t))⌋₊)
    (hN₁₂ : ⌊t / (2 * π * (M : ℝ) * (1 + α / Real.sqrt t))⌋₊ + 1 < ⌊t / (2 * π * η₀)⌋₊)
    (hb1 : t / (2 * π * (1 - α / Real.sqrt t)) ≤ ((⌊t / (2 * π * η₀)⌋₊ - 1 : ℕ) : ℝ)) :
    let δ := α / Real.sqrt t
    let N₁ := ⌊t / (2 * π * (M : ℝ) * (1 + δ))⌋₊
    let N₂ := ⌊t / (2 * π * η₀)⌋₊
    ‖riemannZeta (1 + t * I) - ∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-(1 + t * I))‖ ≤
      (M : ℝ) * (2 * δ / (1 - δ ^ 2)) + π * (1 + δ) * (M : ℝ) * ((M : ℝ) + 1) / t +
      (4 * (1 - δ) / (δ * t)) * ((M : ℝ) + ∑ m ∈ Finset.Icc 1 (M - 1), ((m : ℝ)⁻¹)) +
      1 / (2 * (N₂ : ℝ)) + 1 / t + Real.sqrt (1 + t ^ 2) / (12 * (N₂ : ℝ) ^ 2) +
      Real.sqrt (1 + t ^ 2) * Real.sqrt (4 + t ^ 2) * Real.sqrt (9 + t ^ 2) /
        (360 * (N₂ : ℝ) ^ 3) := by
  intro δ N₁ N₂
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hδ_pos : 0 < δ := div_pos hα (Real.sqrt_pos.2 ht)
  have hδ_lt_half : δ < 1 / 2 := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    nlinarith
  have hδ_lt_one : δ < 1 := by linarith
  have hN₁' : 2 ≤ N₁ := hN₁
  have hN₁₂' : N₁ + 1 < N₂ := hN₁₂
  have hN₂_pos : 1 ≤ N₂ := by omega
  have hN₁_lt_N₂m1 : N₁ ≤ N₂ - 1 := by omega
  let a : ℕ → ℝ := fun m => t / (2 * π * (m : ℝ) * (1 + δ))
  let b : ℕ → ℝ := fun m => t / (2 * π * (m : ℝ) * (1 - δ))
  have h1δ_pos : 0 < 1 - δ := by linarith
  have ha_pos : ∀ m : ℕ, 1 ≤ m → 0 < a m := fun m hm => by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    dsimp [a]; positivity
  have hb_pos : ∀ m : ℕ, 1 ≤ m → 0 < b m := fun m hm => by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    dsimp [b]; positivity
  have hab : ∀ m ∈ Finset.Icc 1 M, a m ≤ b m := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    dsimp [a, b]
    refine div_le_div_of_nonneg_left ht.le (by positivity) ?_
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hba : ∀ m ∈ Finset.Icc 1 (M - 1), b (m + 1) ≤ a m := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have h2m1 : (2 * (m : ℝ) + 1) * δ ≤ 1 := by
      have hm_le : (m : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ M)
      nlinarith
    dsimp [a, b]
    refine div_le_div_of_nonneg_left ht.le (by positivity) ?_
    have hmul : (m : ℝ) * (1 + δ) ≤ ((m + 1 : ℕ) : ℝ) * (1 - δ) := by
      push_cast; nlinarith
    nlinarith [Real.pi_pos]
  have hb1_le : b 1 ≤ ((N₂ - 1 : ℕ) : ℝ) := by
    simpa [b] using hb1
  have h_b1_floor : ⌊b 1⌋ ≤ ((N₂ - 1 : ℕ) : ℤ) := by
    rw [← Int.floor_natCast (R := ℝ) (N₂ - 1)]
    exact Int.floor_mono hb1_le
  have h_aM_floor : (N₁ : ℤ) = ⌊a M⌋ := by
    change ((⌊a M⌋₊ : ℕ) : ℤ) = ⌊a M⌋
    exact Int.natCast_floor_eq_floor (ha_pos M hM).le
  have h_aM_le_b1 : ⌊a M⌋ ≤ ⌊b 1⌋ := by
    clear hb1_le h_b1_floor
    have h1 : ∀ k : ℕ, 1 ≤ k → k ≤ M → a k ≤ b 1 := by
      intro k hk hkM
      induction k, hk using Nat.le_induction with
      | base => exact hab 1 (Finset.mem_Icc.2 ⟨le_rfl, hM⟩)
      | succ m hm ih_m =>
        exact (hab (m + 1) (Finset.mem_Icc.2 ⟨by omega, hkM⟩)).trans
          ((hba m (Finset.mem_Icc.2 ⟨hm, by omega⟩)).trans (ih_m (by omega)))
    exact Int.floor_mono (h1 M hM le_rfl)
  let fz : ℤ → ℂ := fun n => (n : ℂ) ^ (-(1 + t * I))
  have h_tail_sum :
      ∑ n ∈ Finset.Icc (N₁ + 1) (N₂ - 1), (n : ℂ) ^ (-(1 + t * I)) =
        (∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc (⌊a m⌋ + 1) ⌊b m⌋, fz n) +
        (∑ m ∈ Finset.Icc 1 (M - 1), ∑ n ∈ Finset.Icc (⌊b (m + 1)⌋ + 1) ⌊a m⌋, fz n) +
        ∑ n ∈ Finset.Icc (⌊b 1⌋ + 1) ((N₂ - 1 : ℕ) : ℤ), fz n := by
    have h_int : ∑ n ∈ Finset.Icc (N₁ + 1) (N₂ - 1), (n : ℂ) ^ (-(1 + t * I)) =
        ∑ n ∈ Finset.Icc ((N₁ + 1 : ℕ) : ℤ) ((N₂ - 1 : ℕ) : ℤ), fz n := by
      simpa [fz] using (sum_Icc_int_eq_nat (N₁ + 1) (N₂ - 1) fz).symm
    have h_cast : ((N₁ + 1 : ℕ) : ℤ) = ⌊a M⌋ + 1 := by
      push_cast; rw [h_aM_floor]
    rw [h_int, h_cast, sum_Icc_int_split fz h_aM_le_b1 h_b1_floor,
      zeta_sum_partition hM a b fz hab hba]
  have h_B_sum :
      ‖∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc (⌊a m⌋ + 1) ⌊b m⌋, fz n‖ ≤
        (M : ℝ) * (2 * δ / (1 - δ ^ 2)) + π * (1 + δ) * (M : ℝ) * ((M : ℝ) + 1) / t := by
    refine (norm_sum_le _ _).trans ?_
    have h_each : ∀ m ∈ Finset.Icc 1 M,
        ‖∑ n ∈ Finset.Icc (⌊a m⌋ + 1) ⌊b m⌋, fz n‖ ≤
          2 * π * (1 + δ) * (m : ℝ) / t + 2 * δ / (1 - δ ^ 2) := by
      intro m hm
      have hm_mem : m ∈ Finset.Icc 1 M := hm
      rw [Finset.mem_Icc] at hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have h_triv : ‖∑ n ∈ Finset.Icc (⌊a m⌋ + 1) ⌊b m⌋, fz n‖ ≤
          ∑ n ∈ Finset.Icc (⌊a m⌋ + 1) ⌊b m⌋, ((n : ℝ)⁻¹) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
        rw [Finset.mem_Icc] at hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := (ha_pos m hm.1).trans (by
          have hlt : a m < ((⌊a m⌋ + 1 : ℤ) : ℝ) := by
            push_cast; exact Int.lt_floor_add_one (a m)
          exact hlt.trans_le (by exact_mod_cast hn.1))
        dsimp only [fz]
        rw [← Complex.ofReal_intCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        simp [Real.rpow_neg_one]
      have h_harm := sum_inv_Icc_floor_le (ha_pos m hm.1) (hab m hm_mem)
      have h_ainv : (a m)⁻¹ = 2 * π * (1 + δ) * (m : ℝ) / t := by
        dsimp [a]; field_simp [ht.ne', hm_pos.ne', Real.pi_ne_zero]
      have h_div : b m / a m = (1 + δ) / (1 - δ) := by
        dsimp [a, b]
        have h1d : 1 - δ ≠ 0 := by linarith
        field_simp [ht.ne', hm_pos.ne', Real.pi_ne_zero]
      have h_log := log_div_le_two_mul_div hδ_pos.le hδ_lt_one
      rw [h_ainv, h_div] at h_harm
      linarith
    refine (Finset.sum_le_sum h_each).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      show M + 1 - 1 = M by omega, nsmul_eq_mul]
    have h_id : ∑ m ∈ Finset.Icc 1 M, (m : ℝ) = (M : ℝ) * ((M : ℝ) + 1) / 2 := by
      linarith [sum_Icc_one_nat_real M]
    have h_mul : ∑ m ∈ Finset.Icc 1 M, 2 * π * (1 + δ) * (m : ℝ) / t =
        (2 * π * (1 + δ) / t) * ∑ m ∈ Finset.Icc 1 M, (m : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    rw [h_mul, h_id]
    ring
  have h_Gm_sum :
      ‖∑ m ∈ Finset.Icc 1 (M - 1), ∑ n ∈ Finset.Icc (⌊b (m + 1)⌋ + 1) ⌊a m⌋, fz n‖ ≤
        (4 * (1 - δ) / (δ * t)) *
          (((M - 1 : ℕ) : ℝ) + ∑ m ∈ Finset.Icc 1 (M - 1), ((m : ℝ)⁻¹)) := by
    refine (norm_sum_le _ _).trans ?_
    have h_each : ∀ m ∈ Finset.Icc 1 (M - 1),
        ‖∑ n ∈ Finset.Icc (⌊b (m + 1)⌋ + 1) ⌊a m⌋, fz n‖ ≤
          (4 * (1 - δ) / (δ * t)) * (1 + (m : ℝ)⁻¹) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hη_pos : 0 < δ * (m : ℝ) := mul_pos hδ_pos hm_pos
      have hgap : ∀ x ∈ Set.Ioc (b (m + 1)) (a m),
          ((m : ℤ) : ℝ) + δ * (m : ℝ) ≤ t / (2 * π * x) ∧
          t / (2 * π * x) ≤ ((m : ℤ) : ℝ) + 1 - δ * (m : ℝ) := by
        intro x hx
        have hx_pos : 0 < x := (hb_pos (m + 1) (by omega)).trans hx.1
        refine ⟨?_, ?_⟩
        · have hxa : t / (2 * π * a m) ≤ t / (2 * π * x) :=
            div_le_div_of_nonneg_left ht.le (by positivity)
              (mul_le_mul_of_nonneg_left hx.2 (by positivity))
          have ha_val : t / (2 * π * a m) = (m : ℝ) + δ * (m : ℝ) := by
            dsimp [a]; field_simp [ht.ne', Real.pi_ne_zero, hm_pos.ne']
          push_cast; linarith
        · have hxb : t / (2 * π * x) ≤ t / (2 * π * b (m + 1)) :=
            div_le_div_of_nonneg_left ht.le (by positivity)
              (mul_le_mul_of_nonneg_left hx.1.le (by positivity))
          have hb_val : t / (2 * π * b (m + 1)) = ((m : ℝ) + 1) * (1 - δ) := by
            dsimp [b]; push_cast
            have h1d : 1 - δ ≠ 0 := by linarith
            field_simp [ht.ne', Real.pi_ne_zero]
          push_cast; linarith [mul_pos hδ_pos (one_pos : (0 : ℝ) < 1)]
      have hbd := zeta_cheng_graham_2_gap_bound ht (hb_pos (m + 1) (by omega)) hη_pos hgap
      refine hbd.trans_eq ?_
      dsimp [b]
      have h1d : 1 - δ ≠ 0 := by linarith
      push_cast; field_simp [ht.ne', Real.pi_ne_zero, hδ_pos.ne', hm_pos.ne']; ring
    refine (Finset.sum_le_sum h_each).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      show M - 1 + 1 - 1 = M - 1 by omega, nsmul_eq_mul, mul_one]
  have h_G0_sum :
      ‖∑ n ∈ Finset.Icc (⌊b 1⌋ + 1) ((N₂ - 1 : ℕ) : ℤ), fz n‖ ≤ 4 * (1 - δ) / (δ * t) := by
    have hgap : ∀ x ∈ Set.Ioc (b 1) ((N₂ - 1 : ℕ) : ℝ),
        ((0 : ℤ) : ℝ) + δ ≤ t / (2 * π * x) ∧ t / (2 * π * x) ≤ ((0 : ℤ) : ℝ) + 1 - δ := by
      intro x hx
      have hx_pos : 0 < x := (hb_pos 1 le_rfl).trans hx.1
      have hN₂_lt : (N₂ : ℝ) ≤ t / (2 * π * η₀) := Nat.floor_le (by positivity)
      have hx_lt : x < t / (2 * π * η₀) := by
        have h1 : ((N₂ - 1 : ℕ) : ℝ) = (N₂ : ℝ) - 1 := by
          rw [Nat.cast_sub hN₂_pos, Nat.cast_one]
        linarith [hx.2]
      refine ⟨?_, ?_⟩
      · have hη_le : η₀ ≤ t / (2 * π * x) := by
          rw [le_div_iff₀ (by positivity)]
          have hmul : 2 * π * η₀ * x ≤ 2 * π * η₀ * (t / (2 * π * η₀)) :=
            mul_le_mul_of_nonneg_left hx_lt.le (by positivity)
          have heq : 2 * π * η₀ * (t / (2 * π * η₀)) = t := by
            field_simp [Real.pi_ne_zero, hη₀.ne']
          linarith
        push_cast; linarith
      · have hxb : t / (2 * π * x) ≤ t / (2 * π * b 1) :=
          div_le_div_of_nonneg_left ht.le (by positivity)
            (mul_le_mul_of_nonneg_left hx.1.le (by positivity))
        have hb_val : t / (2 * π * b 1) = 1 - δ := by
          dsimp [b]; push_cast
          have h1d : 1 - δ ≠ 0 := by linarith
          field_simp [ht.ne', Real.pi_ne_zero]
        push_cast; linarith
    have hbd := zeta_cheng_graham_2_gap_bound ht (hb_pos 1 le_rfl) hδ_pos hgap
    rw [Int.floor_natCast] at hbd
    refine hbd.trans_eq ?_
    dsimp [b]
    have h1d : 1 - δ ≠ 0 := by linarith
    push_cast; field_simp [ht.ne', Real.pi_ne_zero, hδ_pos.ne']; ring
  have h_M1_cast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
    rw [Nat.cast_sub hM, Nat.cast_one]; ring
  have hcrude := norm_riemannZeta_le_B3_crude hN₂_pos ht
  have hdiff_eq :
      riemannZeta (1 + t * I) - ∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-(1 + t * I)) =
        (riemannZeta (1 + t * I) - ∑ n ∈ Finset.Icc 1 (N₂ - 1), (n : ℂ) ^ (-(1 + t * I))) +
        ∑ n ∈ Finset.Icc (N₁ + 1) (N₂ - 1), (n : ℂ) ^ (-(1 + t * I)) := by
    rw [sum_Icc_nat_split_eq (fun n => (n : ℂ) ^ (-(1 + t * I))) hN₁_lt_N₂m1]
    abel
  have h_tri1 := norm_add_le
    (riemannZeta (1 + t * I) - ∑ n ∈ Finset.Icc 1 (N₂ - 1), (n : ℂ) ^ (-(1 + t * I)))
    (∑ n ∈ Finset.Icc (N₁ + 1) (N₂ - 1), (n : ℂ) ^ (-(1 + t * I)))
  have h_tri2 :
      ‖∑ n ∈ Finset.Icc (N₁ + 1) (N₂ - 1), (n : ℂ) ^ (-(1 + t * I))‖ ≤
        ‖∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc (⌊a m⌋ + 1) ⌊b m⌋, fz n‖ +
        ‖∑ m ∈ Finset.Icc 1 (M - 1), ∑ n ∈ Finset.Icc (⌊b (m + 1)⌋ + 1) ⌊a m⌋, fz n‖ +
        ‖∑ n ∈ Finset.Icc (⌊b 1⌋ + 1) ((N₂ - 1 : ℕ) : ℤ), fz n‖ := by
    rw [h_tail_sum]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have h_G_comb :
      (4 * (1 - δ) / (δ * t)) *
          (((M - 1 : ℕ) : ℝ) + ∑ m ∈ Finset.Icc 1 (M - 1), ((m : ℝ)⁻¹)) +
        4 * (1 - δ) / (δ * t) =
      (4 * (1 - δ) / (δ * t)) *
          ((M : ℝ) + ∑ m ∈ Finset.Icc 1 (M - 1), ((m : ℝ)⁻¹)) := by
    rw [← h_M1_cast]; ring
  rw [← hdiff_eq] at h_tri1
  linarith only [hcrude, h_tri1, h_tri2, h_B_sum, h_Gm_sum, h_G0_sum, h_G_comb]

/-! ### Common sqrt / harmonic bounds for `t ≥ 81` (`s ≥ 9`) -/

lemma harmonic_head_bound {N₁ : ℕ} (hN₁ : 1 ≤ N₁) {t M_real d_lo s : ℝ}
    (hs : s = Real.sqrt t) (hN₁_le : (N₁ : ℝ) ≤ t / (2 * π * M_real * (1 + d_lo)))
    (hM_pos : 0 < M_real) (hd_nonneg : 0 ≤ d_lo) (hs_pos : 0 < s) :
    ‖∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-(1 + t * I))‖ ≤
      Real.log t / 2 + 1 + Real.log (s / (3 * π * M_real * (1 + d_lo))) +
        π * M_real * (1 + d_lo) / t := by
  have ht_pos : 0 < t := by
    by_contra hle
    rw [not_lt] at hle
    have h0 : Real.sqrt t = 0 := Real.sqrt_eq_zero_of_nonpos hle
    linarith
  have ht_eq : t = s ^ 2 := by rw [hs, Real.sq_sqrt ht_pos.le]
  have hlog_t_s : Real.log t / 2 = Real.log s := by
    rw [ht_eq, Real.log_pow]; push_cast; ring
  have h_sum_le : ‖∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-(1 + t * I))‖ ≤
      ∑ n ∈ Finset.Icc 1 N₁, ((n : ℝ)⁻¹) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    rw [Finset.mem_Icc] at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
    simp [Real.rpow_neg_one]
  have h_harm := harmonic_le_log_add_half hN₁
  have harg_pos : 0 < (N₁ : ℝ) + 1 / 2 := by positivity
  have h_upper : (N₁ : ℝ) + 1 / 2 ≤
      (t / (2 * π * M_real * (1 + d_lo))) * (1 + π * M_real * (1 + d_lo) / t) := by
    have heq : (t / (2 * π * M_real * (1 + d_lo))) * (1 + π * M_real * (1 + d_lo) / t) =
        t / (2 * π * M_real * (1 + d_lo)) + 1 / 2 := by
      have hden : 2 * π * M_real * (1 + d_lo) ≠ 0 := by positivity
      field_simp [ht_pos.ne']
    linarith
  have hlog1 : Real.log ((N₁ : ℝ) + 1 / 2) - Real.log (3 / 2) ≤
      Real.log ((t / (3 * π * M_real * (1 + d_lo))) * (1 + π * M_real * (1 + d_lo) / t)) := by
    have hdiv : Real.log ((N₁ : ℝ) + 1 / 2) - Real.log (3 / 2) =
        Real.log (((N₁ : ℝ) + 1 / 2) * (2 / 3)) := by
      rw [show ((N₁ : ℝ) + 1 / 2) * (2 / 3) = ((N₁ : ℝ) + 1 / 2) / (3 / 2) by ring,
        Real.log_div harg_pos.ne' (by norm_num)]
    rw [hdiv]
    refine Real.log_le_log (by positivity) ?_
    have heq : (t / (3 * π * M_real * (1 + d_lo))) * (1 + π * M_real * (1 + d_lo) / t) =
        (t / (2 * π * M_real * (1 + d_lo))) * (1 + π * M_real * (1 + d_lo) / t) * (2 / 3) := by
      have hden : 1 + d_lo ≠ 0 := by linarith
      field_simp [Real.pi_ne_zero, hM_pos.ne', hden, ht_pos.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_right h_upper (by norm_num)
  have hlog2 : Real.log ((t / (3 * π * M_real * (1 + d_lo))) * (1 + π * M_real * (1 + d_lo) / t)) =
      Real.log (s / (3 * π * M_real * (1 + d_lo))) + Real.log s +
        Real.log (1 + π * M_real * (1 + d_lo) / t) := by
    rw [Real.log_mul (by positivity) (by positivity), ht_eq,
      show s ^ 2 / (3 * π * M_real * (1 + d_lo)) =
        (s / (3 * π * M_real * (1 + d_lo))) * s by ring,
      Real.log_mul (by positivity) hs_pos.ne']
  have hlog3 : Real.log (1 + π * M_real * (1 + d_lo) / t) ≤ π * M_real * (1 + d_lo) / t := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + π * M_real * (1 + d_lo) / t)
    linarith
  linarith

lemma B3_terms_le_of_c2 {t c2 : ℝ} {N₂ : ℕ} (ht : 81 ≤ t) (hc2 : 0 < c2)
    (hN₂ : c2 * t ≤ (N₂ : ℝ)) :
    1 / (2 * (N₂ : ℝ)) + 1 / t + Real.sqrt (1 + t ^ 2) / (12 * (N₂ : ℝ) ^ 2) +
      Real.sqrt (1 + t ^ 2) * Real.sqrt (4 + t ^ 2) * Real.sqrt (9 + t ^ 2) /
        (360 * (N₂ : ℝ) ^ 3) ≤
      (1 / (2 * c2) + 1 + 1.001 / (12 * c2 ^ 2)) / t + 1.001 ^ 3 / (360 * c2 ^ 3) := by
  have ht_pos : 0 < t := by linarith
  have hN₂_pos : 0 < (N₂ : ℝ) := lt_of_lt_of_le (mul_pos hc2 ht_pos) hN₂
  have hs1 : Real.sqrt (1 + t ^ 2) ≤ 1.001 * t := by
    rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩; nlinarith
  have hs2 : Real.sqrt (4 + t ^ 2) ≤ 1.001 * t := by
    rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩; nlinarith
  have hs3 : Real.sqrt (9 + t ^ 2) ≤ 1.001 * t := by
    rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩; nlinarith
  have hterm1 : 1 / (2 * (N₂ : ℝ)) ≤ (1 / (2 * c2)) / t := by
    calc 1 / (2 * (N₂ : ℝ)) ≤ 1 / (2 * (c2 * t)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      _ = (1 / (2 * c2)) / t := by ring
  have hterm3 : Real.sqrt (1 + t ^ 2) / (12 * (N₂ : ℝ) ^ 2) ≤ (1.001 / (12 * c2 ^ 2)) / t := by
    have h1 : Real.sqrt (1 + t ^ 2) / (12 * (N₂ : ℝ) ^ 2) ≤
        (1.001 * t) / (12 * (c2 * t) ^ 2) :=
      div_le_div₀ (by positivity) hs1 (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hN₂ 2) (by norm_num))
    refine h1.trans_eq ?_
    field_simp [ht_pos.ne', hc2.ne']
  have hterm4 : Real.sqrt (1 + t ^ 2) * Real.sqrt (4 + t ^ 2) * Real.sqrt (9 + t ^ 2) /
      (360 * (N₂ : ℝ) ^ 3) ≤ 1.001 ^ 3 / (360 * c2 ^ 3) := by
    have hprod : Real.sqrt (1 + t ^ 2) * Real.sqrt (4 + t ^ 2) * Real.sqrt (9 + t ^ 2) ≤
        (1.001 * t) * (1.001 * t) * (1.001 * t) := by
      refine mul_le_mul (mul_le_mul hs1 hs2 (by positivity) (by positivity)) hs3
        (by positivity) (by positivity)
    have h1 : Real.sqrt (1 + t ^ 2) * Real.sqrt (4 + t ^ 2) * Real.sqrt (9 + t ^ 2) /
        (360 * (N₂ : ℝ) ^ 3) ≤ ((1.001 * t) * (1.001 * t) * (1.001 * t)) / (360 * (c2 * t) ^ 3) :=
      div_le_div₀ (by positivity) hprod (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hN₂ 3) (by norm_num))
    refine h1.trans_eq ?_
    field_simp [ht_pos.ne', hc2.ne']
  have hadd : (1 / (2 * c2)) / t + 1 / t + (1.001 / (12 * c2 ^ 2)) / t =
      (1 / (2 * c2) + 1 + 1.001 / (12 * c2 ^ 2)) / t := by ring
  linarith only [hterm1, hterm3, hterm4, hadd]

end Patel
