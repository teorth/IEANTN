module

public import LeanLab.HelfgottMajor.PomeranceThm1_1122

/-!
Pomerance Theorem 1 for intervals of integers.
Source: Pomerance 2011, Integers 11A, Article 19, Theorem 1, page 3.
Translate by an integer multiple of the modulus and reuse the natural interval bound.

AI wrote this Lean code.
-/

@[expose] public section

open Real Finset
namespace LeanLab.HelfgottMajor.PomeranceInt682
set_option maxHeartbeats 600000 in
/-- The explicit Pomerance bound for every closed interval of integers. -/
theorem pomerance_theorem_1_int {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : 1 < q) (M N : ℤ) :
    ‖∑ m ∈ Icc M N, χ (m : ZMod q)‖ ≤
      if χ (-1) = 1 then
        2 / π ^ 2 * sqrt q * log q + 4 / π ^ 2 * sqrt q * log (log q) + 3 / 2 * sqrt q
      else
        1 / (2 * π) * sqrt q * log q + 1 / π * sqrt q * log (log q) + sqrt q := by
  let C : ℤ := (|M| + |N| + 1) * (q : ℤ)
  have hq1 : (1 : ℤ) ≤ q := by exact_mod_cast hq.le
  have hk0 : (0 : ℤ) ≤ |M| + |N| + 1 := by positivity
  have hC : |M| + |N| + 1 ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg hk0 (sub_nonneg.mpr hq1)]
  have hM : 0 ≤ M + C := by have := neg_abs_le M; have := abs_nonneg N; omega
  have hN : 0 ≤ N + C := by have := neg_abs_le N; have := abs_nonneg M; omega
  let A : ℕ := (M + C).toNat
  let B : ℕ := (N + C).toNat
  have hA : (A : ℤ) = M + C := by dsimp [A]; omega
  have hB : (B : ℤ) = N + C := by dsimp [B]; omega
  have hsum : (∑ m ∈ Icc M N, χ (m : ZMod q)) =
      ∑ n ∈ Icc A B, χ (n : ZMod q) := by
    refine Finset.sum_bij (fun m _ => (m + C).toNat) ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
      apply Finset.mem_Icc.mpr
      omega
    · intro a ha b hb hab
      obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha
      obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp hb
      omega
    · intro n hn
      obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
      refine ⟨(n : ℤ) - C, Finset.mem_Icc.mpr ?_, ?_⟩ <;> omega
    · intro m hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
      have hmC : 0 ≤ m + C := by omega
      have hcast : (((m + C).toNat : ℕ) : ℤ) = m + C := by omega
      have hz : (((m + C).toNat : ℕ) : ZMod q) = (m : ZMod q) := by
        calc
          _ = ((m + C : ℤ) : ZMod q) := by simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ZMod q)) hcast
          _ = (m : ZMod q) := by simp [C]
      exact congrArg χ hz.symm
  rw [hsum]
  exact LeanLab.HelfgottMajor.PomeranceThm1_1122.pomerance_theorem_1 χ hχ hq A B
end LeanLab.HelfgottMajor.PomeranceInt682
