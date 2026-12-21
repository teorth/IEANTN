module

public import Mathlib
public import LeanLab.HelfgottMajor.PVCases1122
public import LeanLab.HelfgottMajor.PVOddCot1122

/-!
Route burst S68, burst-20261122, tag odd-truncated.
Split of the LEAF `PVCases1122.odd_truncated`, Pomerance 2011 Theorem 1, odd case, in the form
of Frolenkov arXiv 1107.0381 displays 12 to 22.

The finite Polya identity, Frolenkov display 12 with display 13, written with
1/(e(h/q) - 1) = -1/2 - (i/2) cot(π h/q), pairs h with q - h for odd χ and gives the exact
interval sum as -(χ(N+1) - χ(M))/2 plus a cotangent sum over h ≤ (q-1)/2. Taking norms and
|τ(χ)| = √q gives the LEAF `odd_cot_bound`. The elementary bound cot x < 1/x on (0, π/2),
here `cot_le`, PROVED, turns it into `odd_full_bound`, PROVED from the LEAF, with the full
length H = (q-1)/2. Numerically, the remainder E(H) of `odd_truncated` at H = (q-1)/2 is at
least 1 for 7 ≤ q ≤ 14762 and below 1 from q = 14763 on, so the full length expansion closes
the LEAF for q ≤ 1000 with the PROVED arithmetic `remainder_ge_one`, and the genuine Pomerance
truncation with cancellation in the h sum is needed only for q > 1000, the LEAF
`odd_truncated_large`. The assembly `odd_truncated` has exactly the statement of
`PVCases1122.odd_truncated`.

AI wrote this Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor.PVOddTrunc1122

open Real Finset

/-- Frolenkov display 14 ingredient, the elementary bound cot x < 1/x for 0 < x < π/2, at
x = π h/q with 1 ≤ h and 2h < q. PROVED. -/
theorem cot_le {q h : ℕ} (hh : 1 ≤ h) (h2 : 2 * h < q) :
    Real.cot (π * h / q) ≤ q / (π * h) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have h2r : (2 : ℝ) * h < q := by exact_mod_cast h2
  have hx0 : 0 < π * h / q := by positivity
  have hx1 : π * h / q < π / 2 := by
    rw [div_lt_div_iff₀ hq (by norm_num)]
    nlinarith [pi_pos]
  have ht := Real.lt_tan hx0 hx1
  have htpos : 0 < tan (π * h / q) := lt_trans hx0 ht
  have hc : Real.cot (π * h / q) = 1 / tan (π * h / q) := by
    rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, one_div_div]
  rw [hc]
  calc 1 / tan (π * h / q) ≤ 1 / (π * h / q) := one_div_le_one_div_of_le hx0 ht.le
    _ = q / (π * h) := by rw [one_div_div]

/-! Private helpers for `odd_cot_bound`: the pairing h ↦ -h in the cotangent form of the Polya
identity, and the folding of the sum over `ZMod q` onto `1 ≤ h ≤ (q-1)/2`. -/

/-- `e(h/q)^n + e(-h/q)^n = 2 cos(2π h n/q)`. -/
private theorem std_pow_add_neg {q : ℕ} [NeZero q] (h : ZMod q) (n : ℕ) :
    ZMod.stdAddChar h ^ n + ZMod.stdAddChar (-h) ^ n =
      2 * ((Real.cos (2 * π * h.val * n / q) : ℝ) : ℂ) := by
  rw [AddChar.map_neg_eq_inv, inv_pow, ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  rw [← Complex.exp_nat_mul, ← Complex.exp_neg, Complex.ofReal_cos, Complex.two_cos]
  congr 2 <;> push_cast <;> ring

/-- `cot(π(q-h)/q) = -cot(π h/q)` for `h ≠ 0` in `ZMod q`. -/
private theorem cot_neg_val {q : ℕ} [NeZero q] {h : ZMod q} (hh : h ≠ 0) :
    Real.cot (π * (-h).val / q) = - Real.cot (π * h.val / q) := by
  have : NeZero h := ⟨hh⟩
  rw [ZMod.val_neg_of_ne_zero]
  have hle : h.val ≤ q := (ZMod.val_lt h).le
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  rw [Nat.cast_sub hle]
  rw [show π * ((q : ℝ) - h.val) / q = π - π * h.val / q by field_simp]
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub, neg_div]

/-- Frolenkov display 14 step, the pairing of `h` with `-h` for odd χ in the cotangent form of the
Polya identity: the two terms add to twice `χ⁻¹(h) cot(π h/q) (cos hβ - cos hα)`. -/
private theorem pair_term {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hq : q ≠ 1)
    (hm : χ⁻¹ (-1) = -1) (M N : ℕ) (h : ZMod q) :
    (χ⁻¹ h * (Real.cot (π * h.val / q) : ℂ) *
        (ZMod.stdAddChar h ^ (N + 1) - ZMod.stdAddChar h ^ M)) +
    (χ⁻¹ (-h) * (Real.cot (π * (-h).val / q) : ℂ) *
        (ZMod.stdAddChar (-h) ^ (N + 1) - ZMod.stdAddChar (-h) ^ M)) =
      2 * (χ⁻¹ h * (Real.cot (π * h.val / q) : ℂ) *
        (((Real.cos (2 * π * h.val * (N + 1 : ℕ) / q) : ℝ) : ℂ) -
          ((Real.cos (2 * π * h.val * M / q) : ℝ) : ℂ))) := by
  by_cases hh : h = 0
  · subst hh; simp [DirichletCharacter.map_zero' _ hq]
  · have e1 : χ⁻¹ (-h) = -χ⁻¹ h := by
      rw [show -h = (-1) * h by ring, map_mul, hm]; ring
    rw [e1, cot_neg_val hh, Complex.ofReal_neg]
    have a := std_pow_add_neg h (N + 1)
    have b := std_pow_add_neg h M
    linear_combination (χ⁻¹ h * (Real.cot (π * h.val / q) : ℂ)) * (a - b)

/-- The cotangent sum of the Polya identity for odd χ equals its cosine form. -/
private theorem sum_pair {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hq : q ≠ 1)
    (hm : χ⁻¹ (-1) = -1) (M N : ℕ) :
    ∑ h : ZMod q, χ⁻¹ h * (Real.cot (π * h.val / q) : ℂ) *
        (ZMod.stdAddChar h ^ (N + 1) - ZMod.stdAddChar h ^ M) =
      ∑ h : ZMod q, χ⁻¹ h * (Real.cot (π * h.val / q) : ℂ) *
        (((Real.cos (2 * π * h.val * (N + 1 : ℕ) / q) : ℝ) : ℂ) -
          ((Real.cos (2 * π * h.val * M / q) : ℝ) : ℂ)) := by
  set f : ZMod q → ℂ := fun h => χ⁻¹ h * (Real.cot (π * h.val / q) : ℂ) *
        (ZMod.stdAddChar h ^ (N + 1) - ZMod.stdAddChar h ^ M) with hf
  have hneg : ∑ h : ZMod q, f (-h) = ∑ h : ZMod q, f h := Equiv.sum_comp (Equiv.neg (ZMod q)) f
  have h2 : (2 : ℂ) * ∑ h : ZMod q, f h = 2 * ∑ h : ZMod q, χ⁻¹ h *
      (Real.cot (π * h.val / q) : ℂ) * (((Real.cos (2 * π * h.val * (N + 1 : ℕ) / q) : ℝ) : ℂ) -
          ((Real.cos (2 * π * h.val * M / q) : ℝ) : ℂ)) := by
    calc (2 : ℂ) * ∑ h : ZMod q, f h = ∑ h : ZMod q, f h + ∑ h : ZMod q, f (-h) := by
          rw [hneg]; ring
      _ = ∑ h : ZMod q, (f h + f (-h)) := Finset.sum_add_distrib.symm
      _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun h _ => pair_term χ hq hm M N h
  exact mul_left_cancel₀ two_ne_zero h2

/-- Norm bound of the cosine form, `|χ⁻¹| ≤ 1`. -/
private theorem norm_cos_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (M N : ℕ) :
    ‖∑ h : ZMod q, χ⁻¹ h * (Real.cot (π * h.val / q) : ℂ) *
        (((Real.cos (2 * π * h.val * (N + 1 : ℕ) / q) : ℝ) : ℂ) -
          ((Real.cos (2 * π * h.val * M / q) : ℝ) : ℂ))‖ ≤
      ∑ h : ZMod q, |Real.cot (π * h.val / q)| *
        |Real.cos (2 * π * h.val * (N + 1 : ℕ) / q) - Real.cos (2 * π * h.val * M / q)| := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
  rw [norm_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have := DirichletCharacter.norm_le_one χ⁻¹ h
  have h0 : 0 ≤ |Real.cot (π * h.val / q)| *
      |Real.cos (2 * π * h.val * (N + 1 : ℕ) / q) - Real.cos (2 * π * h.val * M / q)| := by
    positivity
  calc ‖χ⁻¹ h‖ * |Real.cot (π * h.val / q)| *
        |Real.cos (2 * π * h.val * (N + 1 : ℕ) / q) - Real.cos (2 * π * h.val * M / q)|
      = ‖χ⁻¹ h‖ * (|Real.cot (π * h.val / q)| *
        |Real.cos (2 * π * h.val * (N + 1 : ℕ) / q) - Real.cos (2 * π * h.val * M / q)|) := by ring
    _ ≤ 1 * (|Real.cot (π * h.val / q)| *
        |Real.cos (2 * π * h.val * (N + 1 : ℕ) / q) - Real.cos (2 * π * h.val * M / q)|) := by
        gcongr
    _ = _ := one_mul _

/-- The summand `|cot(π v/q)| |cos(2π v (N+1)/q) - cos(2π v M/q)|` is symmetric under
`v ↦ q - v`. -/
private theorem G_reflect {q : ℕ} (hq : 0 < q) (M N v : ℕ) (hv : v ≤ q) :
    |Real.cot (π * ((q - v : ℕ) : ℝ) / q)| *
        |Real.cos (2 * π * ((q - v : ℕ) : ℝ) * (N + 1 : ℕ) / q) -
          Real.cos (2 * π * ((q - v : ℕ) : ℝ) * M / q)| =
      |Real.cot (π * (v : ℝ) / q)| *
        |Real.cos (2 * π * (v : ℝ) * (N + 1 : ℕ) / q) - Real.cos (2 * π * (v : ℝ) * M / q)| := by
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [Nat.cast_sub hv]
  have e1 : π * ((q : ℝ) - v) / q = π - π * v / q := by field_simp
  have e2 : ∀ n : ℕ, 2 * π * ((q : ℝ) - v) * n / q = n * (2 * π) - 2 * π * v * n / q := by
    intro n; field_simp
  rw [e1, e2, e2, Real.cos_nat_mul_two_pi_sub, Real.cos_nat_mul_two_pi_sub,
    Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub, neg_div,
    abs_neg]

/-- A sum over `ZMod q` of a function of the least residue is the sum over `range q`. -/
private theorem sum_zmod_val {q : ℕ} [NeZero q] (G : ℕ → ℝ) :
    ∑ h : ZMod q, G h.val = ∑ v ∈ range q, G v := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by have := NeZero.ne q; omega⟩
  exact Fin.sum_univ_eq_sum_range G (k + 1)

/-- Folding a sum over `range q` of a function vanishing at 0 and at `q/2`, symmetric under
`v ↦ q - v`, onto `1 ≤ v ≤ (q-1)/2` with factor 2. -/
private theorem fold_range {q : ℕ} (hq7 : 7 ≤ q) (G : ℕ → ℝ) (h0 : G 0 = 0)
    (hrefl : ∀ v ≤ q, G (q - v) = G v) (hhalf : 2 ∣ q → G (q / 2) = 0) :
    ∑ v ∈ range q, G v = 2 * ∑ v ∈ Icc 1 ((q - 1) / 2), G v := by
  set K := (q - 1) / 2 with hK
  have hKq : K + 1 ≤ q := by omega
  rw [← Finset.sum_range_add_sum_Ico G hKq]
  have hA : ∑ v ∈ range (K + 1), G v = ∑ v ∈ Icc 1 K, G v := by
    rw [Finset.sum_range_succ', h0, add_zero]
    have : Icc 1 K = Ico 1 (K + 1) := by ext x; simp only [mem_Icc, mem_Ico]; omega
    rw [this, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr (by simp) fun v _ => by rw [add_comm]
  have hB : ∑ v ∈ Ico (K + 1) q, G v = ∑ v ∈ Icc 1 (q - K - 1), G v := by
    refine Finset.sum_nbij' (fun v => q - v) (fun w => q - w) ?_ ?_ ?_ ?_ ?_
    · intro a ha; simp only [mem_Ico, mem_Icc, coe_Ico, coe_Icc, Set.mem_Ico, Set.mem_Icc] at ha ⊢
      omega
    · intro a ha; simp only [mem_Ico, mem_Icc, coe_Ico, coe_Icc, Set.mem_Ico, Set.mem_Icc] at ha ⊢
      omega
    · intro a ha; simp only [mem_Ico, coe_Ico, Set.mem_Ico] at ha; omega
    · intro a ha; simp only [mem_Icc, coe_Icc, Set.mem_Icc] at ha; omega
    · intro a ha; simp only [mem_Ico, coe_Ico, Set.mem_Ico] at ha
      exact (hrefl a ha.2.le).symm
  rw [hA, hB]
  rcases Nat.even_or_odd q with ⟨r, hr⟩ | ⟨r, hr⟩
  · have e : q - K - 1 = K + 1 := by omega
    rw [e, Finset.sum_Icc_succ_top (by omega)]
    have : K + 1 = q / 2 := by omega
    rw [this, hhalf ⟨r, by omega⟩]
    ring
  · have e : q - K - 1 = K := by omega
    rw [e]; ring

/-- The fold of `cot_sum_fold`: pairing of `h` with `-h` and folding onto `1 ≤ h ≤ (q-1)/2`. -/
private theorem cot_sum_fold {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq7 : 7 ≤ q) (hodd : χ (-1) ≠ 1) (M N : ℕ) :
    ‖∑ h : ZMod q, χ⁻¹ h * (Real.cot (π * h.val / q) : ℂ) *
        (ZMod.stdAddChar h ^ (N + 1) - ZMod.stdAddChar h ^ M)‖ ≤
      2 * ∑ m ∈ Icc 1 ((q - 1) / 2),
        Real.cot (π * m / q) * |cos (m * (2 * π * M / q)) - cos (m * (2 * π * (N + 1) / q))| := by
  have hq0 : 0 < q := by omega
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
  have hm1 : χ (-1) = -1 := by
    have h1 : χ (-1) * χ (-1) = 1 := by rw [← map_mul]; simp
    have : (χ (-1) - 1) * (χ (-1) + 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hodd
    · linear_combination h
  have hm : χ⁻¹ (-1) = -1 := by
    rw [MulChar.inv_apply_eq_inv', hm1]; norm_num
  rw [sum_pair χ (by omega) hm M N]
  refine (norm_cos_sum χ M N).trans ?_
  set G : ℕ → ℝ := fun v => |Real.cot (π * (v : ℝ) / q)| *
    |Real.cos (2 * π * (v : ℝ) * (N + 1 : ℕ) / q) - Real.cos (2 * π * (v : ℝ) * M / q)| with hG
  have hsum := sum_zmod_val (q := q) G
  simp only [hG] at hsum
  rw [hsum]
  have h0 : G 0 = 0 := by
    simp only [hG, Nat.cast_zero, mul_zero, zero_div, Real.cot_eq_cos_div_sin, Real.sin_zero,
      div_zero, abs_zero, zero_mul]
  have hrefl : ∀ v ≤ q, G (q - v) = G v := fun v hv => G_reflect hq0 M N v hv
  have hhalf : 2 ∣ q → G (q / 2) = 0 := by
    intro h2
    have e : π * (((q / 2 : ℕ) : ℝ)) / q = π / 2 := by
      rw [Nat.cast_div h2 (by norm_num)]; push_cast; field_simp
    simp only [hG, e, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div, abs_zero, zero_mul]
  have hf := fold_range hq7 G h0 hrefl hhalf
  simp only [hG] at hf
  rw [hf]
  gcongr 2 * ?_
  refine le_of_eq (Finset.sum_congr rfl fun m hm => ?_)
  rw [mem_Icc] at hm
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm.1
  have h2 : (2 : ℝ) * m < q := by exact_mod_cast (show 2 * m < q by omega)
  have hx0 : 0 < π * m / q := by positivity
  have hx1 : π * m / q < π / 2 := by
    rw [div_lt_div_iff₀ hqr (by norm_num)]
    nlinarith [pi_pos]
  have hc : 0 ≤ Real.cot (π * m / q) := by
    rw [Real.cot_eq_cos_div_sin]
    exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, hx1.le⟩)
      (Real.sin_nonneg_of_nonneg_of_le_pi hx0.le (by linarith))
  rw [abs_of_nonneg hc, abs_sub_comm]
  congr 3 <;> push_cast <;> ring_nf


/-- The sum on the right of `odd_cot_bound` is nonnegative, `cot` being positive on `(0, π/2)`. -/
private theorem fold_nonneg {q : ℕ} [NeZero q] (M N : ℕ) :
    0 ≤ ∑ m ∈ Icc 1 ((q - 1) / 2),
      Real.cot (π * m / q) * |cos (m * (2 * π * M / q)) - cos (m * (2 * π * (N + 1) / q))| := by
  refine sum_nonneg fun m hm => mul_nonneg ?_ (abs_nonneg _)
  rw [mem_Icc] at hm
  have hq : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm.1
  have h2 : (2 : ℝ) * m < q := by exact_mod_cast (show 2 * m < q by omega)
  have hx0 : 0 < π * m / q := by positivity
  have hx1 : π * m / q < π / 2 := by
    rw [div_lt_div_iff₀ hq (by norm_num)]
    nlinarith [pi_pos]
  rw [Real.cot_eq_cos_div_sin]
  exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, hx1.le⟩)
    (Real.sin_nonneg_of_nonneg_of_le_pi hx0.le (by linarith))

/-- LEAF: Pomerance 2011 proof of Theorem 1 for odd χ, Frolenkov displays 12, 13 and 14 without
truncation: the finite Polya identity for the interval sum through the Gauss sum of χ⁻¹ and the
geometric inner sum, with 1/(e(h/q) - 1) = -1/2 - (i/2) cot(π h/q); the constant part gives
-(χ(N+1) - χ(M))/2 of norm at most 1, and for odd χ the terms h and q - h pair to
χ⁻¹(h) cot(π h/q) (cos hβ - cos hα), so with |τ(χ⁻¹)| = √q the interval sum is at most
1 + q^(-1/2) times the sum over 1 ≤ h ≤ (q-1)/2 of cot(π h/q) |cos hα - cos hβ|, at α = 2πM/q,
β = 2π(N+1)/q. Screened with Python for all odd primitive χ, q ≤ 79 and q = 97, 120, 151, 199,
M < q, N < 2q: no violation. Class MEDIUM. -/
theorem odd_cot_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq7 : 7 ≤ q) (hodd : χ (-1) ≠ 1) (M N : ℕ) :
    ‖∑ m ∈ Icc M N, χ (m : ZMod q)‖ ≤
      1 + 1 / sqrt q * ∑ m ∈ Icc 1 ((q - 1) / 2),
        Real.cot (π * m / q) * |cos (m * (2 * π * M / q)) - cos (m * (2 * π * (N + 1) / q))| := by
  set T := ∑ m ∈ Icc 1 ((q - 1) / 2),
    Real.cot (π * m / q) * |cos (m * (2 * π * M / q)) - cos (m * (2 * π * (N + 1) / q))| with hT
  have hT0 : 0 ≤ T := fold_nonneg M N
  have hsq : 0 < sqrt (q : ℝ) := sqrt_pos.mpr (by exact_mod_cast (show 0 < q by omega))
  by_cases hMN : M ≤ N + 1
  · have hid := LeanLab.HelfgottMajor.PVOddCot1122.polya_interval_cot hχ (by omega) hMN
    have hτ := LeanLab.HelfgottMajor.PV420Split1122.norm_gauss
      (LeanLab.HelfgottMajor.PVEvenPolya1122.isPrimitive_inv hχ)
    have hF := cot_sum_fold χ hq7 hodd M N
    set τ := gaussSum χ⁻¹ ZMod.stdAddChar
    set S := ∑ m ∈ Icc M N, χ (m : ZMod q)
    set F := ∑ h : ZMod q, χ⁻¹ h * (Real.cot (π * h.val / q) : ℂ) *
        (ZMod.stdAddChar h ^ (N + 1) - ZMod.stdAddChar h ^ M)
    have h1 : ‖χ ((N + 1 : ℕ) : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
    have h2 : ‖χ (M : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
    have hn : ‖τ * S‖ ≤ ‖τ‖ + 1 / 2 * ‖F‖ := by
      rw [hid]
      calc ‖-(1 / 2) * τ * (χ ((N + 1 : ℕ) : ZMod q) - χ (M : ZMod q)) - Complex.I / 2 * F‖
          ≤ ‖-(1 / 2) * τ * (χ ((N + 1 : ℕ) : ZMod q) - χ (M : ZMod q))‖ +
            ‖Complex.I / 2 * F‖ := norm_sub_le _ _
        _ ≤ 1 / 2 * ‖τ‖ * (‖χ ((N + 1 : ℕ) : ZMod q)‖ + ‖χ (M : ZMod q)‖) + 1 / 2 * ‖F‖ := by
          gcongr
          · rw [norm_mul, norm_mul, norm_neg]
            gcongr
            · simp
            · exact norm_sub_le _ _
          · rw [norm_mul, norm_div, Complex.norm_I]; simp
        _ ≤ ‖τ‖ + 1 / 2 * ‖F‖ := by nlinarith [norm_nonneg τ]
    rw [norm_mul, hτ] at hn
    have : sqrt q * ‖S‖ ≤ sqrt q * (1 + 1 / sqrt q * T) := by
      rw [mul_add, mul_one, ← mul_assoc, mul_one_div_cancel hsq.ne', one_mul]
      linarith
    exact le_of_mul_le_mul_left this hsq
  · have he : Icc M N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [he, sum_empty, norm_zero]
    have : 0 ≤ 1 / sqrt (q : ℝ) * T := mul_nonneg (by positivity) hT0
    linarith

/-- The full length expansion: `odd_cot_bound` with cot(π h/q) ≤ q/(π h) from `cot_le`, the
form of Frolenkov display 22 before truncation. PROVED from the LEAF `odd_cot_bound`. -/
theorem odd_full_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq7 : 7 ≤ q) (hodd : χ (-1) ≠ 1) (M N : ℕ) :
    ‖∑ m ∈ Icc M N, χ (m : ZMod q)‖ ≤
      1 + sqrt q / π * ∑ m ∈ Icc 1 ((q - 1) / 2),
        |cos (m * (2 * π * M / q)) - cos (m * (2 * π * (N + 1) / q))| / m := by
  refine (odd_cot_bound χ hχ hq7 hodd M N).trans ?_
  have hsq : 0 < sqrt (q : ℝ) := sqrt_pos.mpr (by exact_mod_cast (show 0 < q by omega))
  have hqq : (q : ℝ) = sqrt q * sqrt q := (mul_self_sqrt (Nat.cast_nonneg q)).symm
  gcongr 1 + ?_
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun m hm => ?_
  rw [mem_Icc] at hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm.1
  have h2 : 2 * m < q := by omega
  have hc := cot_le hm.1 h2
  set c := |cos (m * (2 * π * M / q)) - cos (m * (2 * π * (N + 1) / q))|
  have hc0 : 0 ≤ c := abs_nonneg _
  have hmpos : (0 : ℝ) < m := by linarith
  calc 1 / sqrt q * (Real.cot (π * m / q) * c) ≤ 1 / sqrt q * (q / (π * m) * c) := by
        gcongr
    _ = sqrt q / π * (c / m) := by
        have hs2 : sqrt (q : ℝ) ^ 2 = q := sq_sqrt (Nat.cast_nonneg q)
        field_simp
        first
          | (rw [hs2])
          | (rw [← hs2]; ring)
          | (nlinarith [hs2])
          | (simp [hs2])

/-- Final arithmetic of the full length case, the core estimate: with log H + log 2 at most
log q - 1/q, log log q at least log 2 + 1 - 2/log q, γ < 2/3 and π > 3.1415, numeric lower and
upper bounds on √q, log q and 3/H make the remainder of `PVCases1122.odd_truncated` at
H = (q-1)/2 at least 1. PROVED. -/
theorem remainder_core {q : ℕ} (hq7 : 7 ≤ q) (s0 U L0 t d : ℝ) (hs0 : 0 < s0) (hs0q : s0 ^ 2 ≤ q)
    (hU : log q ≤ U) (hL0 : L0 ≤ log q) (hL0p : 0 < L0)
    (ht : 3 / (((q - 1) / 2 : ℕ) : ℝ) ≤ t) (hd : d ≤ 1 / q)
    (hX : -U / 2 + (log 2 + 1 - 2 / L0) - 2 / 3 - t + d ≤ 0)
    (hfin : 1 ≤ s0 * (1 + (-U / 2 + (log 2 + 1 - 2 / L0) - 2 / 3 - t + d) / 3.1415)) :
    1 ≤ 1 / (2 * π) * sqrt q * log q + 1 / π * sqrt q * log (log q) + sqrt q -
      sqrt q / π * (log (((q - 1) / 2 : ℕ) : ℝ) + eulerMascheroniConstant + log 2 +
        3 / (((q - 1) / 2 : ℕ) : ℝ)) := by
  set H := (q - 1) / 2 with hHdef
  have hH3 : 3 ≤ H := by omega
  have h2H : 2 * H + 1 ≤ q := by omega
  have hHr : (3 : ℝ) ≤ H := by exact_mod_cast hH3
  have h2Hr : 2 * (H : ℝ) + 1 ≤ q := by exact_mod_cast h2H
  have hqr : (7 : ℝ) ≤ q := by exact_mod_cast hq7
  have hqpos : (0 : ℝ) < q := by linarith
  have hHpos : (0 : ℝ) < H := by linarith
  set L := log (q : ℝ) with hLdef
  have hLpos : 0 < L := lt_of_lt_of_le hL0p hL0
  -- log L ≥ log 2 + 1 - 2/L0
  have hlogL : log 2 + 1 - 2 / L0 ≤ log L := by
    have e : log L = log 2 + log (L / 2) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
    have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < L / 2 by positivity)
    have h2 : (L / 2)⁻¹ = 2 / L := by rw [inv_div]
    have h3 : 2 / L ≤ 2 / L0 := div_le_div_of_nonneg_left (by norm_num) hL0p hL0
    rw [e]; rw [h2] at h1; linarith
  -- D ≥ 1/q
  have hD : 1 / (q : ℝ) ≤ L - (log H + log 2) := by
    have e : log H + log 2 = log (2 * H) := by
      rw [Real.log_mul (by norm_num) hHpos.ne']; ring
    have e2 : L - log (2 * H) = log (q / (2 * H)) := by
      rw [Real.log_div hqpos.ne' (by positivity)]
    have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < (q : ℝ) / (2 * H) by positivity)
    have h2 : 1 / (q : ℝ) ≤ 1 - ((q : ℝ) / (2 * H))⁻¹ := by
      rw [inv_div, div_le_iff₀' hqpos] ; rw [mul_sub, mul_one, mul_div_assoc', mul_comm (q:ℝ) (2 * H),
        ← mul_div_assoc', div_self hqpos.ne', mul_one] ; linarith
    rw [e, e2]; linarith
  have hγ := Real.eulerMascheroniConstant_lt_two_thirds
  have hpi := Real.pi_gt_d4
  set Y := L / 2 + log L - log H - eulerMascheroniConstant - log 2 - 3 / H with hY
  set X := -U / 2 + (log 2 + 1 - 2 / L0) - 2 / 3 - t + d with hXdef
  have hYX : X ≤ Y := by rw [hY, hXdef]; linarith
  have hE : 1 / (2 * π) * sqrt q * L + 1 / π * sqrt q * log L + sqrt q -
      sqrt q / π * (log H + eulerMascheroniConstant + log 2 + 3 / H) = sqrt q * (1 + Y / π) := by
    rw [hY]; field_simp; ring
  rw [hE]
  have hdiv : X / 3.1415 ≤ Y / π := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    nlinarith
  have hs : s0 ≤ sqrt q := Real.le_sqrt_of_sq_le hs0q
  have hpos : 0 ≤ 1 + X / 3.1415 := by
    by_contra hc; have hc' := not_le.mp hc; nlinarith
  nlinarith


/-- The core estimate on a dyadic range 2^k < q ≤ 2^(k+1). PROVED. -/
theorem remainder_dyadic {q : ℕ} (hq7 : 7 ≤ q) (k : ℕ) (hk : 3 ≤ k) (hlo : 2 ^ k + 1 ≤ q) (hhi : q ≤ 2 ^ (k + 1))
    (s0 : ℝ) (hs0 : 0 < s0) (hs0q : s0 ^ 2 ≤ 2 ^ k + 1)
    (hX : -((k + 1) * 0.6932) / 2 + (log 2 + 1 - 2 / (k * 0.6931)) - 2 / 3 - 3 / 2 ^ (k - 1) +
      1 / 2 ^ (k + 1) ≤ 0)
    (hfin : 1 ≤ s0 * (1 + (-((k + 1) * 0.6932) / 2 + (log 2 + 1 - 2 / (k * 0.6931)) - 2 / 3 -
      3 / 2 ^ (k - 1) + 1 / 2 ^ (k + 1)) / 3.1415)) :
    1 ≤ 1 / (2 * π) * sqrt q * log q + 1 / π * sqrt q * log (log q) + sqrt q -
      sqrt q / π * (log (((q - 1) / 2 : ℕ) : ℝ) + eulerMascheroniConstant + log 2 +
        3 / (((q - 1) / 2 : ℕ) : ℝ)) := by
  have hl2 := Real.log_two_lt_d9
  have hl2' := Real.log_two_gt_d9
  have hkr : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hlor : ((2 ^ k + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast hlo
  have hhir : (q : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hhi
  push_cast at hlor hhir
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  refine remainder_core hq7 s0 ((k + 1) * 0.6932) (k * 0.6931) (3 / 2 ^ (k - 1)) (1 / 2 ^ (k + 1)) hs0
    (by linarith) ?_ ?_ (by positivity) ?_ ?_ hX hfin
  · calc log q ≤ log ((2 : ℝ) ^ (k + 1)) := Real.log_le_log (by linarith) hhir
      _ = (k + 1) * log 2 := by rw [Real.log_pow]; push_cast; ring
      _ ≤ (k + 1) * 0.6932 := by gcongr; linarith
  · calc (k : ℝ) * 0.6931 ≤ k * log 2 := by gcongr; linarith
      _ = log ((2 : ℝ) ^ k) := by rw [Real.log_pow]
      _ ≤ log q := Real.log_le_log hp (by linarith)
  · have hH : 2 ^ (k - 1) ≤ (q - 1) / 2 := by
      have : 2 ^ k = 2 * 2 ^ (k - 1) := by
        rw [← pow_succ']; congr 1; omega
      omega
    have hHr : ((2 ^ (k - 1) : ℕ) : ℝ) ≤ (((q - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hH
    push_cast at hHr
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hHr
  · have : (q : ℝ) ≤ 2 ^ (k + 1) := hhir
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) this

/-- The core estimate for q = 7, 8, the tightest case. PROVED. -/
theorem remainder_small {q : ℕ} (hq7 : 7 ≤ q) (hq8 : q ≤ 8) :
    1 ≤ 1 / (2 * π) * sqrt q * log q + 1 / π * sqrt q * log (log q) + sqrt q -
      sqrt q / π * (log (((q - 1) / 2 : ℕ) : ℝ) + eulerMascheroniConstant + log 2 +
        3 / (((q - 1) / 2 : ℕ) : ℝ)) := by
  have hl2 := Real.log_two_lt_d9
  have hl2' := Real.log_two_gt_d9
  have hqr : (7 : ℝ) ≤ q := by exact_mod_cast hq7
  have hqr' : (q : ℝ) ≤ 8 := by exact_mod_cast hq8
  have hH : (q - 1) / 2 = 3 := by omega
  refine remainder_core hq7 2.64 (3 * 0.6932) 1.93 1 (1 / 8) (by norm_num) (by nlinarith) ?_ ?_
    (by norm_num) ?_ ?_ ?_ ?_
  · calc log q ≤ log ((2 : ℝ) ^ 3) := Real.log_le_log (by linarith) (by norm_num; linarith)
      _ = 3 * log 2 := by rw [Real.log_pow]; norm_num
      _ ≤ 3 * 0.6932 := by linarith
  · have e : log (8 : ℝ) = 3 * log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 7 / 8 by norm_num)
    have e2 : log ((7 : ℝ) / 8) = log 7 - log 8 := Real.log_div (by norm_num) (by norm_num)
    have h3 : log (7 : ℝ) ≤ log q := Real.log_le_log (by norm_num) hqr
    norm_num at h1
    linarith
  · rw [hH]; norm_num
  · exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hqr'
  · norm_num; linarith
  · norm_num; nlinarith

/-- The final arithmetic of the full length case, the remainder of `PVCases1122.odd_truncated`
at H = (q-1)/2 is at least 1, which absorbs the constant part -(χ(N+1) - χ(M))/2 of Frolenkov
display 12. Numerically the remainder is at least 1 for 7 ≤ q ≤ 14762, about 1.11 at q = 7, and
first below 1 at q = 14763. PROVED, by dyadic ranges up to 1024. -/
theorem remainder_ge_one {q : ℕ} (hq7 : 7 ≤ q) (hq : q ≤ 1000) :
    1 ≤ 1 / (2 * π) * sqrt q * log q + 1 / π * sqrt q * log (log q) + sqrt q -
      sqrt q / π * (log (((q - 1) / 2 : ℕ) : ℝ) + eulerMascheroniConstant + log 2 +
        3 / (((q - 1) / 2 : ℕ) : ℝ)) := by
  have hl2 := Real.log_two_lt_d9
  have hl2' := Real.log_two_gt_d9
  rcases Nat.lt_or_ge q 9 with h | h
  · exact remainder_small hq7 (by omega)
  rcases Nat.lt_or_ge q 17 with h1 | h1
  · exact remainder_dyadic hq7 3 le_rfl (by norm_num; omega) (by norm_num; omega) 3 (by norm_num)
      (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  rcases Nat.lt_or_ge q 33 with h2 | h2
  · exact remainder_dyadic hq7 4 (by norm_num) (by norm_num; omega) (by norm_num; omega) 4 (by norm_num)
      (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  rcases Nat.lt_or_ge q 65 with h3 | h3
  · exact remainder_dyadic hq7 5 (by norm_num) (by norm_num; omega) (by norm_num; omega) 5.7 (by norm_num)
      (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  rcases Nat.lt_or_ge q 129 with h4 | h4
  · exact remainder_dyadic hq7 6 (by norm_num) (by norm_num; omega) (by norm_num; omega) 8 (by norm_num)
      (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  rcases Nat.lt_or_ge q 257 with h5 | h5
  · exact remainder_dyadic hq7 7 (by norm_num) (by norm_num; omega) (by norm_num; omega) 11.3 (by norm_num)
      (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  rcases Nat.lt_or_ge q 513 with h6 | h6
  · exact remainder_dyadic hq7 8 (by norm_num) (by norm_num; omega) (by norm_num; omega) 16 (by norm_num)
      (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  · exact remainder_dyadic hq7 9 (by norm_num) (by norm_num; omega) (by norm_num; omega) 22.6 (by norm_num)
      (by norm_num) (by norm_num; linarith) (by norm_num; linarith)

/-! ## Ported proof of the LEAF `odd_truncated_large`

The same development as `PVTailAbel1122` (Pomerance 2011 Lemma 4, displays 5 and 7) and
`PVOddLarge1122` (the bounds for C_n and D_n and the choice n = ⌊(4/π) √q log q⌋), carried into
this file so that the LEAF below rests only on `Mathlib`, `PVCases1122` and `PVOddCot1122`.
`PVOddLarge1122` states this same theorem but imports this file, so it cannot be used here; the
one change is that the auxiliary `F t = log (1 - cos t) - log (sin t)` of `PVTailAbel1122` is
written out as a term wherever it is used, no new definition being allowed in a proving unit.
The fold lemmas above (`pair_term`, `G_reflect`, `fold_range`, `sum_zmod_val`, `cot_le`) are
shared with `odd_cot_bound`. -/

open Real Finset
private lemma neg_val_tail {q : ℕ} [NeZero q] (H : ℕ) (h : ZMod q)
    (hh : ¬ (h.val ≤ H ∨ q - H ≤ h.val)) : (-h).val = q - h.val ∧ ¬ ((-h).val ≤ H ∨ q - H ≤ (-h).val) := by
  have hne : h ≠ 0 := by
    rintro rfl; simp at hh
  have hv : (-h).val = q - h.val := by
    rw [ZMod.neg_val, if_neg hne]
  have := ZMod.val_lt h
  refine ⟨hv, ?_⟩
  rw [hv]; omega

private theorem tail_cot_sum_zero_proof {q : ℕ} [NeZero q] (H : ℕ) :
    ∑ h ∈ univ.filter (fun h : ZMod q => ¬ (h.val ≤ H ∨ q - H ≤ h.val)),
      (cot (π * h.val / q) : ℂ) = 0 := by
  set S := univ.filter (fun h : ZMod q => ¬ (h.val ≤ H ∨ q - H ≤ h.val)) with hS
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have key : ∑ h ∈ S, (cot (π * h.val / q) : ℂ) = ∑ h ∈ S, (cot (π * (-h).val / q) : ℂ) := by
    refine (Finset.sum_equiv (Equiv.neg (ZMod q)) ?_ ?_).symm
    · intro i
      simp only [hS, mem_filter, mem_univ, true_and, Equiv.neg_apply]
      constructor
      · intro hi; exact (neg_val_tail H i hi).2
      · intro hi; have := (neg_val_tail H (-i) hi).2; rwa [neg_neg] at this
    · intro i _; simp
  have hodd : ∀ h ∈ S, (cot (π * (-h).val / q) : ℂ) = - (cot (π * h.val / q) : ℂ) := by
    intro h hh
    simp only [hS, mem_filter, mem_univ, true_and] at hh
    obtain ⟨hv, _⟩ := neg_val_tail H h hh
    have hle : h.val ≤ q := (ZMod.val_lt h).le
    rw [hv, Nat.cast_sub hle]
    have : π * ((q : ℝ) - h.val) / q = π - π * h.val / q := by field_simp
    rw [this, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, cos_pi_sub, sin_pi_sub]
    push_cast; ring
  rw [sum_congr rfl hodd, sum_neg_distrib] at key
  have : (2 : ℂ) * ∑ h ∈ S, (cot (π * h.val / q) : ℂ) = 0 := by linear_combination key
  simpa using this


private theorem abel_identity (w : ℂ) (d : ℕ → ℝ) (n : ℕ) :
    (w - 1) * ∑ k ∈ range (n + 1), (d k : ℂ) * w ^ k =
      (d n : ℂ) * w ^ (n + 1) - (d 0 : ℂ) +
        ∑ k ∈ range n, ((d k - d (k + 1) : ℝ) : ℂ) * w ^ (k + 1) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, sum_range_succ]
    push_cast; ring

private theorem abel_bound (w : ℂ) (hw : ‖w‖ = 1) (d : ℕ → ℝ) (n : ℕ)
    (hd : ∀ k < n, d (k + 1) ≤ d k) :
    ‖w - 1‖ * ‖∑ k ∈ range (n + 1), (d k : ℂ) * w ^ k‖ ≤
      |d n| + |d 0| + (d 0 - d n) := by
  rw [← norm_mul, abel_identity]
  have htel : ∑ k ∈ range n, (d k - d (k + 1)) = d 0 - d n := by
    rw [sum_range_sub' d n]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖(d n : ℂ) * w ^ (n + 1) - (d 0 : ℂ)‖ ≤ |d n| + |d 0| := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_pow, hw, one_pow, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  have h2 : ‖∑ k ∈ range n, ((d k - d (k + 1) : ℝ) : ℂ) * w ^ (k + 1)‖ ≤ d 0 - d n := by
    rw [← htel]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
    rw [norm_mul, norm_pow, hw, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hd k (mem_range.mp hk)])]
  linarith

private theorem cot_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < π) : cot y ≤ cot x := by
  rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin]
  have sx : 0 < sin x := sin_pos_of_pos_of_lt_pi hx (by linarith)
  have sy : 0 < sin y := sin_pos_of_pos_of_lt_pi (by linarith) hy
  rw [div_le_div_iff₀ sy sx]
  have : 0 ≤ sin (y - x) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [sin_sub] at this
  nlinarith



private theorem abel_tail_proof {q : ℕ} [NeZero q] (H : ℕ) (hHq : 2 * (H + 1) < q) (b : ZMod q) (hb : b ≠ 0) :
    ‖∑ h ∈ univ.filter (fun h : ZMod q => ¬ (h.val ≤ H ∨ q - H ≤ h.val)),
        (cot (π * h.val / q) : ℂ) * ZMod.stdAddChar (b * h)‖ ≤
      2 * cot (π * (H + 1) / q) / sin (π * b.val / q) := by
  set w : ℂ := ZMod.stdAddChar b with hwdef
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  set F : ℕ → ℂ := fun v => (cot (π * v / q) : ℂ) * w ^ v with hF
  have step1 : ∑ h ∈ univ.filter (fun h : ZMod q => ¬ (h.val ≤ H ∨ q - H ≤ h.val)),
        (cot (π * h.val / q) : ℂ) * ZMod.stdAddChar (b * h) = ∑ v ∈ Ico (H + 1) (q - H), F v := by
    refine sum_nbij (fun h : ZMod q => h.val) ?_ ?_ ?_ ?_
    · intro h hh
      simp only [mem_filter, mem_univ, true_and, not_or, not_le] at hh
      rw [mem_Ico]; omega
    · intro a _ c _ hac; exact ZMod.val_injective q hac
    · intro v hv
      rw [coe_Ico, Set.mem_Ico] at hv
      have hvq : v < q := by omega
      refine ⟨(v : ZMod q), ?_, ?_⟩
      · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, not_or, not_le,
          ZMod.val_cast_of_lt hvq]
        omega
      · simp only; rw [ZMod.val_cast_of_lt hvq]
    · intro h _
      simp only [hF, hwdef]
      congr 1
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
  set n := q - 2 * H - 2 with hn
  set d : ℕ → ℝ := fun k => cot (π * ((H + 1 + k : ℕ) : ℝ) / q) with hd
  have step2 : ∑ v ∈ Ico (H + 1) (q - H), F v =
      w ^ (H + 1) * ∑ k ∈ range (n + 1), (d k : ℂ) * w ^ k := by
    rw [sum_Ico_eq_sum_range, show q - H - (H + 1) = n + 1 by omega, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [hF, hd, pow_add]; ring
  have hw1 : ‖w‖ = 1 := by rw [hwdef, ZMod.stdAddChar_apply]; exact Circle.norm_coe _
  have hbpos : 0 < b.val := by
    rcases Nat.eq_zero_or_pos b.val with h | h
    · exact absurd ((ZMod.val_eq_zero b).mp h) hb
    · exact h
  have hbq : (b.val : ℝ) < q := by exact_mod_cast ZMod.val_lt b
  have hb0 : (0 : ℝ) < b.val := by exact_mod_cast hbpos
  have hs : 0 < sin (π * b.val / q) := by
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ hq0]; nlinarith [pi_pos]
  have hwm : ‖w - 1‖ = 2 * sin (π * b.val / q) := by
    rw [hwdef, ZMod.stdAddChar_apply, ZMod.toCircle_apply,
      show 2 * (π : ℂ) * Complex.I * (b.val : ℂ) / (q : ℂ) =
        Complex.I * ((2 * π * b.val / q : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
      show 2 * π * (b.val : ℝ) / q / 2 = π * b.val / q by ring, abs_of_pos (by positivity)]
  have hHq' : (2 * ((H : ℝ) + 1)) < q := by exact_mod_cast hHq
  have hd0 : d 0 = cot (π * (H + 1) / q) := by simp [hd]
  have hc : 0 < cot (π * (H + 1) / q) := by
    rw [cot_eq_cos_div_sin]
    have h1 : π * (H + 1) / q < π / 2 := by
      rw [div_lt_iff₀ hq0]; nlinarith [pi_pos]
    apply div_pos
    · exact cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, (by positivity : 0 < π * (H + 1) / q)], h1⟩
    · exact sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hdn : d n = - cot (π * (H + 1) / q) := by
    simp only [hd]
    rw [show H + 1 + n = q - (H + 1) by omega, Nat.cast_sub (by omega)]
    push_cast
    rw [show π * ((q : ℝ) - (H + 1)) / q = π - π * (H + 1) / q by field_simp,
      cot_eq_cos_div_sin, cot_eq_cos_div_sin, cos_pi_sub, sin_pi_sub, neg_div]
  have hmono : ∀ k < n, d (k + 1) ≤ d k := by
    intro k hk
    simp only [hd]
    have hk' : ((H + 1 + (k + 1) : ℕ) : ℝ) < q := by exact_mod_cast (show H + 1 + (k + 1) < q by omega)
    apply cot_anti (by positivity)
    · gcongr; omega
    · rw [div_lt_iff₀ hq0]; nlinarith [pi_pos]
  have hab := abel_bound w hw1 d n hmono
  rw [hdn, hd0, abs_neg, abs_of_pos hc, hwm] at hab
  rw [step1, step2, norm_mul, norm_pow, hw1, one_pow, one_mul, le_div_iff₀ hs]
  nlinarith


/-- `log (1 - cos t) - log (sin t)` has derivative `1 / sin t` on `(0, π)`: the
antiderivative of csc used in Pomerance 2011 Lemma 4, written out as a term rather than a new
definition. -/
private theorem hasDerivF_csc {t : ℝ} (h0 : 0 < t) (hπ : t < π) :
    HasDerivAt (fun y => log (1 - cos y) - log (sin y)) (1 / sin t) t := by
  have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi h0 hπ
  have hc : 0 < 1 - cos t := by nlinarith [sin_sq_add_cos_sq t, cos_le_one t]
  have h1 : HasDerivAt (fun y => log (1 - cos y)) (-(-sin t) / (1 - cos t)) t :=
    ((hasDerivAt_cos t).const_sub 1).log hc.ne'
  have h2 : HasDerivAt (fun y => log (sin y)) (cos t / sin t) t :=
    (hasDerivAt_sin t).log hs.ne'
  refine (h1.sub h2).congr_deriv ?_
  rw [neg_neg, div_sub_div _ _ hc.ne' hs.ne', div_eq_div_iff (mul_ne_zero hc.ne' hs.ne') hs.ne']
  linear_combination (sin t) * sin_sq_add_cos_sq t

private lemma key_ineq {A B S : ℝ} (hA : 0 < A) (hB : 0 < B) (hS : 0 < S) (h : A * B < S ^ 2) :
    0 < 1 / A + 1 / B - 2 / S := by
  have hk : 2 * A * B < (A + B) * S := by
    by_contra hc
    push Not at hc
    have h0 : 0 ≤ (A + B) * S := by positivity
    have hsq : ((A + B) * S) ^ 2 ≤ (2 * A * B) ^ 2 := pow_le_pow_left₀ h0 hc 2
    have h4 : 4 * A * B ≤ (A + B) ^ 2 := by nlinarith [sq_nonneg (A - B)]
    have h5 : 4 * A * B * S ^ 2 ≤ (A + B) ^ 2 * S ^ 2 :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    have hAB : 0 < A * B := mul_pos hA hB
    have : 4 * (A * B) * S ^ 2 ≤ 4 * (A * B) * (A * B) := by nlinarith
    have : S ^ 2 ≤ A * B := by
      have := le_of_mul_le_mul_left this (by positivity : (0:ℝ) < 4 * (A * B))
      exact this
    linarith
  have : 1 / A + 1 / B - 2 / S = ((A + B) * S - 2 * A * B) / (A * B * S) := by
    field_simp; ring
  rw [this]
  apply div_pos
  · linarith
  · positivity

private lemma csc_pointwise {x d : ℝ} (hd : 0 < d) (hdx : d < x) (hxd : x + d < π) :
    2 * d / sin x < (log (1 - cos (x + d)) - log (sin (x + d))) -
      (log (1 - cos (x - d)) - log (sin (x - d))) := by
  have hx0 : 0 < x := by linarith
  have hxπ : x < π := by linarith
  have hS : 0 < sin x := sin_pos_of_pos_of_lt_pi hx0 hxπ
  set g : ℝ → ℝ := fun s => (log (1 - cos (x + s)) - log (sin (x + s))) -
    (log (1 - cos (x - s)) - log (sin (x - s))) - 2 * s / sin x with hg
  have hder : ∀ s ∈ Set.Icc (0:ℝ) d,
      HasDerivAt g (1 / sin (x + s) + 1 / sin (x - s) - 2 / sin x) s := by
    intro s hs
    rw [Set.mem_Icc] at hs
    have h1 : HasDerivAt (fun s => log (1 - cos (x + s)) - log (sin (x + s)))
        (1 / sin (x + s)) s :=
      (hasDerivF_csc (by linarith) (by linarith)).comp_const_add x s
    have h2 : HasDerivAt (fun s => log (1 - cos (x - s)) - log (sin (x - s)))
        (-(1 / sin (x - s))) s :=
      (hasDerivF_csc (by linarith) (by linarith)).comp_const_sub x s
    have h3 : HasDerivAt (fun s : ℝ => 2 * s / sin x) (2 * 1 / sin x) s :=
      ((hasDerivAt_id s).const_mul 2).div_const (sin x)
    convert (h1.sub h2).sub h3 using 1 <;> try with_reducible_and_instances rfl
    ring
  have hmono : StrictMonoOn g (Set.Icc 0 d) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 d)
    · intro s hs; exact (hder s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hs' : s ∈ Set.Icc (0:ℝ) d := Set.Ioo_subset_Icc_self hs
      rw [(hder s hs').deriv]
      rw [Set.mem_Ioo] at hs
      have hA : 0 < sin (x + s) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hB : 0 < sin (x - s) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hss : 0 < sin s := sin_pos_of_pos_of_lt_pi hs.1 (by linarith)
      apply key_ineq hA hB hS
      rw [sin_add, sin_sub]
      nlinarith [sin_sq_add_cos_sq x, sin_sq_add_cos_sq s]
  have := hmono (Set.left_mem_Icc.2 hd.le) (Set.right_mem_Icc.2 hd.le) hd
  simp only [hg, add_zero, sub_zero, mul_zero, zero_div] at this
  linarith

private lemma telescope_Icc (H : ℝ → ℝ) (n : ℕ) :
    ∑ a ∈ Icc 1 n, (H a - H ((a:ℝ) - 1)) = H n - H 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    push_cast; ring

private theorem csc_sum_integral_proof {q : ℕ} (hq : 1 < q) :
    ∑ a ∈ Icc 1 (q - 1), 1 / sin (π * a / q) <
      2 * q / π * log ((1 + cos (π / (2 * q))) / sin (π / (2 * q))) := by
  have hq1 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  set d := π / (2 * q) with hd
  have hd0 : 0 < d := by positivity
  have hdpi : d < π := by
    rw [hd, div_lt_iff₀ (by positivity)]; nlinarith [pi_pos]
  have hdpi2 : d ≤ π / 4 := by
    rw [hd, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [pi_pos]
  set H : ℝ → ℝ := fun y => log (1 - cos (π * (2 * y + 1) / (2 * q))) -
    log (sin (π * (2 * y + 1) / (2 * q))) with hH
  have hterm : ∀ a ∈ Icc 1 (q - 1), 1 / sin (π * a / q) <
      (q / π) * (H a - H ((a:ℝ) - 1)) := by
    intro a ha
    rw [mem_Icc] at ha
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha.1
    have ha2 : (a : ℝ) ≤ q - 1 := by
      have : a + 1 ≤ q := by omega
      have : (a : ℝ) + 1 ≤ q := by exact_mod_cast this
      linarith
    have hx : d < π * a / q := by
      rw [hd, div_lt_div_iff₀ (by positivity) hq0]
      have := mul_pos pi_pos (by nlinarith : (0:ℝ) < 2 * a * q - q); nlinarith
    have hx2 : π * a / q + d < π := by
      rw [hd, div_add_div _ _ hq0.ne' (by positivity), div_lt_iff₀ (by positivity)]
      have := mul_pos pi_pos (by nlinarith : (0:ℝ) < q * (2 * q - 2 * a - 1)); nlinarith
    have hpw := csc_pointwise hd0 hx hx2
    have e1 : H a = log (1 - cos (π * a / q + d)) - log (sin (π * a / q + d)) := by
      have hae : π * (2 * (a:ℝ) + 1) / (2 * q) = π * a / q + d := by
        rw [hd]; field_simp; try ring
      simp only [hH, hae]
    have e2 : H ((a:ℝ) - 1) = log (1 - cos (π * a / q - d)) - log (sin (π * a / q - d)) := by
      have hae : π * (2 * ((a:ℝ) - 1) + 1) / (2 * q) = π * a / q - d := by
        rw [hd]; field_simp; try ring
      simp only [hH, hae]
    rw [e1, e2]
    have hS : 0 < sin (π * a / q) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
    have h2d : 2 * d = π / q := by rw [hd]; field_simp
    rw [h2d] at hpw
    have e3 : 1 / sin (π * a / q) = (q / π) * (π / q / sin (π * a / q)) := by
      field_simp
    rw [e3]; exact mul_lt_mul_of_pos_left hpw (by positivity)
  have hne : (Icc 1 (q - 1)).Nonempty := ⟨1, by rw [mem_Icc]; omega⟩
  refine (sum_lt_sum_of_nonempty hne hterm).trans_le (le_of_eq ?_)
  rw [← mul_sum, telescope_Icc H (q - 1)]
  have e1 : H ((q - 1 : ℕ) : ℝ) = log (1 - cos (π - d)) - log (sin (π - d)) := by
    have hae : π * (2 * ((q - 1 : ℕ) : ℝ) + 1) / (2 * q) = π - d := by
      rw [hd, Nat.cast_sub (by omega)]; push_cast; field_simp; try ring
    simp only [hH, hae]
  have e2 : H 0 = log (1 - cos d) - log (sin d) := by
    have hae : π * (2 * (0:ℝ) + 1) / (2 * q) = d := by rw [hd]; field_simp; try ring
    simp only [hH, hae]
  rw [e1, e2]
  simp only [cos_pi_sub, sin_pi_sub, sub_neg_eq_add]
  have hs : 0 < sin d := sin_pos_of_pos_of_lt_pi hd0 hdpi
  have hc : 0 < 1 - cos d := by nlinarith [sin_sq_add_cos_sq d, cos_le_one d]
  have hc2 : 0 < 1 + cos d := by nlinarith [sin_sq_add_cos_sq d, neg_one_le_cos d]
  have hl : log (1 - cos d) + log (1 + cos d) = 2 * log (sin d) := by
    rw [← log_mul hc.ne' hc2.ne', show (2:ℝ) * log (sin d) = log (sin d ^ 2) by
      rw [log_pow]; norm_num]
    congr 1; nlinarith [sin_sq_add_cos_sq d]
  rw [log_div hc2.ne' hs.ne']
  field_simp
  linarith



open Real Finset

/-- Pomerance display 7, used in the bound for B_n on page 8: for χ primitive mod q,
`χ⁻¹(h) τ(χ) = ∑_a χ(a) e(ah/q)`, so any twisted sum over a set S of residues is at most
q^(-1/2) times the sum over a of the untwisted exponential sums. PROVED. -/
private theorem dual_bound {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (S : Finset (ZMod q)) (w : ZMod q → ℂ) :
    ‖∑ h ∈ S, χ⁻¹ h * w h‖ ≤
      1 / sqrt q * ∑ a : ZMod q, ‖∑ h ∈ S, w h * ZMod.stdAddChar (a * h)‖ := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hs : 0 < sqrt (q : ℝ) := sqrt_pos.mpr hq0
  have hg := LeanLab.HelfgottMajor.PV420Split1122.norm_gauss hχ
  have key : (∑ h ∈ S, χ⁻¹ h * w h) * gaussSum χ ZMod.stdAddChar =
      ∑ a : ZMod q, χ a * ∑ h ∈ S, w h * ZMod.stdAddChar (a * h) := by
    rw [sum_mul]
    have : ∀ h ∈ S, χ⁻¹ h * w h * gaussSum χ ZMod.stdAddChar =
        ∑ a : ZMod q, w h * (χ a * ZMod.stdAddChar (a * h)) := by
      intro h _
      rw [mul_comm (χ⁻¹ h) (w h), mul_assoc, LeanLab.HelfgottMajor.PV420Split1122.gauss_twist hχ h,
        mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_comm h a]
    rw [sum_congr rfl this, sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun h _ => ?_
    ring
  have hn := congrArg norm key
  rw [norm_mul, hg] at hn
  have hle : ‖∑ a : ZMod q, χ a * ∑ h ∈ S, w h * ZMod.stdAddChar (a * h)‖ ≤
      ∑ a : ZMod q, ‖∑ h ∈ S, w h * ZMod.stdAddChar (a * h)‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
    rw [norm_mul]
    have := DirichletCharacter.norm_le_one χ a
    calc ‖χ a‖ * ‖∑ h ∈ S, w h * ZMod.stdAddChar (a * h)‖ ≤
        1 * ‖∑ h ∈ S, w h * ZMod.stdAddChar (a * h)‖ :=
          mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = _ := one_mul _
  rw [← hn] at hle
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hs]
  exact hle

/-- PROVED in S75, formerly LEAF: Pomerance 2011 Lemma 4 proof, the oddness R_n(2π - x) = -R_n(x), in cotangent form:
the tail H < h < q - H of the cotangent weights sums to 0, since h ↦ -h preserves the tail
and cot(π - y) = -cot y. Class EASY. -/
private theorem tail_cot_sum_zero {q : ℕ} [NeZero q] (H : ℕ) :
    ∑ h ∈ univ.filter (fun h : ZMod q => ¬ (h.val ≤ H ∨ q - H ≤ h.val)),
      (cot (π * h.val / q) : ℂ) = 0 := by
  apply tail_cot_sum_zero_proof <;> assumption

/-- PROVED in S75, formerly LEAF: Pomerance 2011 Lemma 4, first display of the proof, |R_n(x)| ≤ 1/((n+1) sin(x/2)),
in cotangent form: for b ≠ 0 and 2(H+1) < q, pairing h with q - h writes the tail as
2i ∑_{H<h<q/2} cot(πh/q) sin(2πbh/q); cot(πh/q) is positive and decreasing there and the partial
sums of sin(2πbh/q) are at most 1/sin(πb/q) in absolute value, so Abel summation gives the bound.
Class MEDIUM. -/
private theorem abel_tail {q : ℕ} [NeZero q] (H : ℕ) (hHq : 2 * (H + 1) < q) (b : ZMod q) (hb : b ≠ 0) :
    ‖∑ h ∈ univ.filter (fun h : ZMod q => ¬ (h.val ≤ H ∨ q - H ≤ h.val)),
        (cot (π * h.val / q) : ℂ) * ZMod.stdAddChar (b * h)‖ ≤
      2 * cot (π * (H + 1) / q) / sin (π * b.val / q) := by
  apply abel_tail_proof <;> assumption

/-- PROVED in S75, formerly LEAF: Pomerance 2011 Lemma 4 proof, page 5 and the first display of page 6: csc is
concave up on (0, π), so csc(πa/q) < (q/π) ∫ csc over [π(a-1/2)/q, π(a+1/2)/q], and the
integral over [π/(2q), π - π/(2q)] is 2 log((1 + cos(π/(2q)))/sin(π/(2q))). Class MEDIUM. -/
private theorem csc_sum_integral {q : ℕ} (hq : 1 < q) :
    ∑ a ∈ Icc 1 (q - 1), 1 / sin (π * a / q) <
      2 * q / π * log ((1 + cos (π / (2 * q))) / sin (π / (2 * q))) := by
  apply csc_sum_integral_proof <;> assumption

/-- Pomerance 2011 display 5: ∑_{a=1}^{q-1} 1/sin(πa/q) < (2q/π)(log q + log(4/π) + π²/(12q²)),
from `csc_sum_integral` with cos t < 1, sin t > t - t³/6 and log(1/(1-t)) < 2t for 0 < t < 1/2.
PROVED from the LEAF `csc_sum_integral`. -/
private theorem csc_sum {q : ℕ} (hq : 1 < q) :
    ∑ a ∈ Icc 1 (q - 1), 1 / sin (π * a / q) <
      2 * q / π * (log q + log (4 / π) + π ^ 2 / (12 * q ^ 2)) := by
  have h1 := csc_sum_integral hq
  have hq1 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  set t := π / (2 * q) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ π / 4 := by
    rw [ht, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [pi_pos]
  have hpi4 : π / 4 < 1 := by linarith [pi_lt_d2]
  have ht1' : t < 1 := lt_of_le_of_lt ht1 hpi4
  have hsin_lb : t - t ^ 3 / 6 < sin t := by
    exact Real.sin_gt_sub_cube ht0
  have hu : 0 < 1 - t ^ 2 / 6 := by nlinarith
  have hlow : 0 < t - t ^ 3 / 6 := by nlinarith
  have hsin0 : 0 < sin t := lt_trans hlow hsin_lb
  have hcos : cos t ≤ 1 := Real.cos_le_one t
  have hnum : 0 < 1 + cos t := by
    have := Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩ (x := t)
    linarith
  have hratio : (1 + cos t) / sin t < 2 / (t - t ^ 3 / 6) := by
    rw [div_lt_div_iff₀ hsin0 hlow]
    nlinarith
  have hlog1 : log ((1 + cos t) / sin t) < log (2 / (t - t ^ 3 / 6)) :=
    log_lt_log (div_pos hnum hsin0) hratio
  have hsplit : 2 / (t - t ^ 3 / 6) = (4 * q / π) * (1 / (1 - t ^ 2 / 6)) := by
    rw [ht]; field_simp; ring
  have hlog2 : log (2 / (t - t ^ 3 / 6)) = log q + log (4 / π) + log (1 / (1 - t ^ 2 / 6)) := by
    rw [hsplit, log_mul (by positivity) (by positivity),
      show 4 * (q : ℝ) / π = q * (4 / π) by ring, log_mul (by positivity) (by positivity)]
  have hs : t ^ 2 / 6 < 1 / 2 := by nlinarith
  have hs0 : 0 < t ^ 2 / 6 := by positivity
  have hlog3 : log (1 / (1 - t ^ 2 / 6)) < 2 * (t ^ 2 / 6) := by
    -- log(1/(1-s)) < log(1+2s) < 2s for 0 < s < 1/2
    have hpos : 0 < 1 - t ^ 2 / 6 := hu
    have hA : 1 / (1 - t ^ 2 / 6) < 1 + 2 * (t ^ 2 / 6) := by
      rw [div_lt_iff₀ hpos]; nlinarith
    have hB : log (1 / (1 - t ^ 2 / 6)) < log (1 + 2 * (t ^ 2 / 6)) :=
      log_lt_log (by positivity) hA
    have hC : log (1 + 2 * (t ^ 2 / 6)) < 2 * (t ^ 2 / 6) := by
      have := Real.log_lt_sub_one_of_pos (show 0 < 1 + 2 * (t ^ 2 / 6) by positivity)
        (by linarith)
      linarith
    linarith
  have hlast : 2 * (t ^ 2 / 6) = π ^ 2 / (12 * q ^ 2) := by rw [ht]; field_simp; ring
  have hc : 0 < 2 * (q : ℝ) / π := by positivity
  calc ∑ a ∈ Icc 1 (q - 1), 1 / sin (π * a / q) <
      2 * q / π * log ((1 + cos (π / (2 * q))) / sin (π / (2 * q))) := h1
    _ ≤ 2 * q / π * (log q + log (4 / π) + π ^ 2 / (12 * q ^ 2)) := by
      refine mul_le_mul_of_nonneg_left ?_ hc.le
      rw [← ht]
      linarith

/-- The sum over all b of the tail norms, Pomerance page 8, the step from Lemma 4 to the bound
for |B_n|: the b = 0 term vanishes by `tail_cot_sum_zero`, every other term is bounded by
`abel_tail`, and b ↦ b.val runs over 1, ..., q - 1. PROVED from the two LEAFs. -/
private theorem tail_V_sum {q : ℕ} [NeZero q] (H : ℕ) (hHq : 2 * (H + 1) < q) :
    ∑ b : ZMod q, ‖∑ h ∈ univ.filter (fun h : ZMod q => ¬ (h.val ≤ H ∨ q - H ≤ h.val)),
        (cot (π * h.val / q) : ℂ) * ZMod.stdAddChar (b * h)‖ ≤
      2 * cot (π * (H + 1) / q) * ∑ a ∈ Icc 1 (q - 1), 1 / sin (π * a / q) := by
  set V : ZMod q → ℝ := fun b => ‖∑ h ∈ univ.filter (fun h : ZMod q => ¬ (h.val ≤ H ∨ q - H ≤ h.val)),
        (cot (π * h.val / q) : ℂ) * ZMod.stdAddChar (b * h)‖ with hV
  have h0 : V 0 = 0 := by
    show ‖_‖ = 0
    simp only [zero_mul, AddChar.map_zero_eq_one, mul_one]
    rw [tail_cot_sum_zero H, norm_zero]
  have hsplit : ∑ b : ZMod q, V b = V 0 + ∑ b ∈ univ.erase (0 : ZMod q), V b := by
    rw [add_sum_erase _ _ (mem_univ _)]
  rw [hsplit, h0, zero_add, mul_sum]
  have hre : ∑ b ∈ univ.erase (0 : ZMod q), 2 * cot (π * (H + 1) / q) / sin (π * b.val / q) =
      ∑ a ∈ Icc 1 (q - 1), 2 * cot (π * (H + 1) / q) * (1 / sin (π * a / q)) := by
    refine sum_nbij (fun b : ZMod q => b.val) ?_ ?_ ?_ ?_
    · intro b hb
      rw [mem_erase] at hb
      have h1 := ZMod.val_lt b
      have h2 : b.val ≠ 0 := by rw [ZMod.val_ne_zero]; exact hb.1
      rw [mem_Icc]; omega
    · intro a _ b _ hab; exact ZMod.val_injective q hab
    · intro v hv
      rw [coe_Icc, Set.mem_Icc] at hv
      have hvq : v < q := by omega
      refine ⟨(v : ZMod q), ?_, ?_⟩
      · simp only [coe_erase, coe_univ, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
          true_and]
        intro h0
        have := congrArg ZMod.val h0
        rw [ZMod.val_cast_of_lt hvq, ZMod.val_zero] at this
        omega
      · simp only; rw [ZMod.val_cast_of_lt hvq]
    · intro b _; ring
  rw [← hre]
  refine sum_le_sum fun b hb => ?_
  exact abel_tail H hHq b (mem_erase.mp hb).1


/-- Frolenkov display 17, the elementary bound `0 < cot y` and `cot y ≤ 1/y` on `(0, π/2)`. -/
private theorem cot_pos_le_inv {y : ℝ} (h0 : 0 < y) (h1 : y < π / 2) : 0 < cot y ∧ cot y ≤ 1 / y := by
  have ht := tan_pos_of_pos_of_lt_pi_div_two h0 h1
  have hl := lt_tan h0 h1
  have hc : cot y = 1 / tan y := by
    rw [cot_eq_cos_div_sin, tan_eq_sin_div_cos, one_div_div]
  rw [hc]
  exact ⟨one_div_pos.mpr ht, one_div_le_one_div_of_le h0 hl.le⟩

/-- `|τ(χ⁻¹)| = √q` for primitive χ. -/
private theorem norm_gauss_inv {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ = sqrt q :=
  LeanLab.HelfgottMajor.PV420Split1122.norm_gauss
    (LeanLab.HelfgottMajor.PVEvenPolya1122.isPrimitive_inv hχ)



open Real Finset

private theorem stdAddChar_pow_mul {q : ℕ} [NeZero q] (h a : ZMod q) (n : ℕ) :
    ZMod.stdAddChar h ^ n * ZMod.stdAddChar (a * h) = ZMod.stdAddChar ((a + (n : ZMod q)) * h) := by
  rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul, nsmul_eq_mul, add_mul, add_comm]

private theorem odd_tail_dual_proof {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (H M N : ℕ) :
    ‖∑ h ∈ univ.filter (fun h : ZMod q => ¬ (h.val ≤ H ∨ q - H ≤ h.val)),
        χ⁻¹ h * (Real.cot (π * h.val / q) : ℂ) *
          (ZMod.stdAddChar h ^ (N + 1) - ZMod.stdAddChar h ^ M)‖ ≤
      2 / sqrt q * ∑ b : ZMod q, ‖∑ h ∈ univ.filter (fun h : ZMod q => ¬ (h.val ≤ H ∨ q - H ≤ h.val)),
        (cot (π * h.val / q) : ℂ) * ZMod.stdAddChar (b * h)‖ := by
  set S := univ.filter (fun h : ZMod q => ¬ (h.val ≤ H ∨ q - H ≤ h.val))
  set V : ZMod q → ℂ := fun b => ∑ h ∈ S, (cot (π * h.val / q) : ℂ) * ZMod.stdAddChar (b * h)
  have hd := dual_bound hχ S
    (fun h => (Real.cot (π * h.val / q) : ℂ) *
      (ZMod.stdAddChar h ^ (N + 1) - ZMod.stdAddChar h ^ M))
  have hL : ∑ h ∈ S, χ⁻¹ h * (Real.cot (π * h.val / q) : ℂ) *
          (ZMod.stdAddChar h ^ (N + 1) - ZMod.stdAddChar h ^ M) =
      ∑ h ∈ S, χ⁻¹ h * ((Real.cot (π * h.val / q) : ℂ) *
          (ZMod.stdAddChar h ^ (N + 1) - ZMod.stdAddChar h ^ M)) :=
    sum_congr rfl fun h _ => by ring
  have hI : ∀ a : ZMod q, ∑ h ∈ S, (Real.cot (π * h.val / q) : ℂ) *
      (ZMod.stdAddChar h ^ (N + 1) - ZMod.stdAddChar h ^ M) * ZMod.stdAddChar (a * h) =
      V (a + ((N + 1 : ℕ) : ZMod q)) - V (a + (M : ZMod q)) := by
    intro a
    simp only [V, ← sum_sub_distrib]
    refine sum_congr rfl fun h _ => ?_
    rw [← stdAddChar_pow_mul h a (N + 1), ← stdAddChar_pow_mul h a M]
    ring
  rw [hL] at ⊢
  refine hd.trans ?_
  simp_rw [hI]
  have hs : 0 ≤ 1 / sqrt (q : ℝ) := by positivity
  have hsh : ∀ c : ZMod q, ∑ a : ZMod q, ‖V (a + c)‖ = ∑ b : ZMod q, ‖V b‖ := fun c =>
    Equiv.sum_comp (Equiv.addRight c) (fun b => ‖V b‖)
  calc 1 / sqrt (q : ℝ) * ∑ a : ZMod q, ‖V (a + ((N + 1 : ℕ) : ZMod q)) - V (a + (M : ZMod q))‖
      ≤ 1 / sqrt (q : ℝ) * ∑ a : ZMod q, (‖V (a + ((N + 1 : ℕ) : ZMod q))‖ + ‖V (a + (M : ZMod q))‖) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => norm_sub_le _ _) hs
    _ = 2 / sqrt q * ∑ b : ZMod q, ‖V b‖ := by
        rw [sum_add_distrib, hsh, hsh]; ring



open Real Finset

private theorem odd_head_fold_proof {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq7 : 7 ≤ q) (hodd : χ (-1) ≠ 1) (H : ℕ) (hH : 1 ≤ H) (hHq : 2 * H < q) (M N : ℕ) :
    ‖∑ h ∈ univ.filter (fun h : ZMod q => h.val ≤ H ∨ q - H ≤ h.val),
        χ⁻¹ h * (Real.cot (π * h.val / q) : ℂ) *
          (ZMod.stdAddChar h ^ (N + 1) - ZMod.stdAddChar h ^ M)‖ ≤
      2 * ∑ m ∈ Icc 1 H,
        Real.cot (π * m / q) * |cos (m * (2 * π * M / q)) - cos (m * (2 * π * (N + 1) / q))| := by
  have hq0 : 0 < q := by omega
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
  have hm1 : χ (-1) = -1 := by
    have h1 : χ (-1) * χ (-1) = 1 := by rw [← map_mul]; simp
    have : (χ (-1) - 1) * (χ (-1) + 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hodd
    · linear_combination h
  have hm : χ⁻¹ (-1) = -1 := by
    rw [MulChar.inv_apply_eq_inv', hm1]; norm_num
  set P : ℕ → Prop := fun v => v ≤ H ∨ q - H ≤ v with hP
  -- the head set is closed under negation
  have hnegS : ∀ h : ZMod q, (P (-h).val ↔ P h.val) := by
    intro h
    by_cases hh : h = 0
    · subst hh; simp
    · have : NeZero h := ⟨hh⟩
      rw [ZMod.val_neg_of_ne_zero]
      have := ZMod.val_lt h
      simp only [hP]; omega
  set f : ZMod q → ℂ := fun h => χ⁻¹ h * (Real.cot (π * h.val / q) : ℂ) *
        (ZMod.stdAddChar h ^ (N + 1) - ZMod.stdAddChar h ^ M) with hf
  set g : ZMod q → ℂ := fun h => χ⁻¹ h * (Real.cot (π * h.val / q) : ℂ) *
        (((Real.cos (2 * π * h.val * (N + 1 : ℕ) / q) : ℝ) : ℂ) -
          ((Real.cos (2 * π * h.val * M / q) : ℝ) : ℂ)) with hg
  have hfg : ∑ h ∈ univ.filter (fun h : ZMod q => P h.val), f h =
      ∑ h ∈ univ.filter (fun h : ZMod q => P h.val), g h := by
    rw [Finset.sum_filter, Finset.sum_filter]
    have hneg : ∑ h : ZMod q, (if P (-h).val then f (-h) else 0) =
        ∑ h : ZMod q, (if P h.val then f h else 0) :=
      Equiv.sum_comp (Equiv.neg (ZMod q)) (fun h => if P h.val then f h else 0)
    have h2 : (2 : ℂ) * ∑ h : ZMod q, (if P h.val then f h else 0) =
        2 * ∑ h : ZMod q, (if P h.val then g h else 0) := by
      calc (2 : ℂ) * ∑ h : ZMod q, (if P h.val then f h else 0)
          = ∑ h : ZMod q, (if P h.val then f h else 0) +
              ∑ h : ZMod q, (if P (-h).val then f (-h) else 0) := by rw [hneg]; ring
        _ = ∑ h : ZMod q, ((if P h.val then f h else 0) + (if P (-h).val then f (-h) else 0)) :=
            Finset.sum_add_distrib.symm
        _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => ?_
          by_cases hp : P h.val
          · have hp' : P (-h).val := (hnegS h).mpr hp
            rw [if_pos hp, if_pos hp', if_pos hp]
            exact pair_term χ (by omega) hm M N h
          · have hp' : ¬ P (-h).val := fun h' => hp ((hnegS h).mp h')
            rw [if_neg hp, if_neg hp', if_neg hp]; simp
    exact mul_left_cancel₀ two_ne_zero h2
  show ‖∑ h ∈ univ.filter (fun h : ZMod q => P h.val), f h‖ ≤ _
  rw [hfg]
  set G : ℕ → ℝ := fun v => |Real.cot (π * (v : ℝ) / q)| *
    |Real.cos (2 * π * (v : ℝ) * (N + 1 : ℕ) / q) - Real.cos (2 * π * (v : ℝ) * M / q)| with hG
  set G' : ℕ → ℝ := fun v => if P v then G v else 0 with hG'
  have hnorm : ‖∑ h ∈ univ.filter (fun h : ZMod q => P h.val), g h‖ ≤
      ∑ h : ZMod q, G' h.val := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun h _ => ?_
    simp only [hG']
    split_ifs with hp
    · simp only [hg, hG]
      rw [norm_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      have := DirichletCharacter.norm_le_one χ⁻¹ h
      have h0 : 0 ≤ |Real.cot (π * h.val / q)| *
          |Real.cos (2 * π * h.val * (N + 1 : ℕ) / q) - Real.cos (2 * π * h.val * M / q)| := by
        positivity
      calc ‖χ⁻¹ h‖ * |Real.cot (π * h.val / q)| *
            |Real.cos (2 * π * h.val * (N + 1 : ℕ) / q) - Real.cos (2 * π * h.val * M / q)|
          = ‖χ⁻¹ h‖ * (|Real.cot (π * h.val / q)| *
            |Real.cos (2 * π * h.val * (N + 1 : ℕ) / q) - Real.cos (2 * π * h.val * M / q)|) := by
            ring
        _ ≤ 1 * (|Real.cot (π * h.val / q)| *
            |Real.cos (2 * π * h.val * (N + 1 : ℕ) / q) - Real.cos (2 * π * h.val * M / q)|) := by
            gcongr
        _ = _ := one_mul _
    · simp
  refine hnorm.trans ?_
  rw [sum_zmod_val (q := q) G']
  have h0 : G' 0 = 0 := by
    simp only [hG', hG, Nat.cast_zero, mul_zero, zero_div, Real.cot_eq_cos_div_sin, Real.sin_zero,
      div_zero, abs_zero, zero_mul, ite_self]
  have hrefl : ∀ v ≤ q, G' (q - v) = G' v := by
    intro v hv
    have hPv : P (q - v) ↔ P v := by simp only [hP]; omega
    simp only [hG']
    rw [if_congr hPv rfl rfl]
    split_ifs
    · exact G_reflect hq0 M N v hv
    · rfl
  have hhalf : 2 ∣ q → G' (q / 2) = 0 := by
    intro h2
    have e : π * (((q / 2 : ℕ) : ℝ)) / q = π / 2 := by
      rw [Nat.cast_div h2 (by norm_num)]; push_cast; field_simp
    simp only [hG', hG, e, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div, abs_zero,
      zero_mul, ite_self]
  rw [fold_range hq7 G' h0 hrefl hhalf]
  gcongr 2 * ?_
  have hsplit : ∑ v ∈ Icc 1 ((q - 1) / 2), G' v = ∑ v ∈ Icc 1 H, G v := by
    simp only [hG']
    rw [← Finset.sum_filter]
    congr 1
    ext v; simp only [mem_filter, mem_Icc, hP]; omega
  rw [hsplit]
  refine le_of_eq (Finset.sum_congr rfl fun m hm => ?_)
  rw [mem_Icc] at hm
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm.1
  have h2 : (2 : ℝ) * m < q := by exact_mod_cast (show 2 * m < q by omega)
  have hx0 : 0 < π * m / q := by positivity
  have hx1 : π * m / q < π / 2 := by
    rw [div_lt_div_iff₀ hqr (by norm_num)]
    nlinarith [pi_pos]
  have hc : 0 ≤ Real.cot (π * m / q) := by
    rw [Real.cot_eq_cos_div_sin]
    exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, hx1.le⟩)
      (Real.sin_nonneg_of_nonneg_of_le_pi hx0.le (by linarith))
  simp only [hG]
  rw [abs_of_nonneg hc, abs_sub_comm]
  congr 3 <;> push_cast <;> ring_nf




private lemma exp6_le : exp (6:ℝ) ≤ 1001 := by
  have : exp (6:ℝ) = exp 1 ^ 6 := by rw [← exp_nat_mul]; norm_num
  rw [this]
  have h := exp_one_lt_d9
  calc exp 1 ^ 6 ≤ (2.72:ℝ) ^ 6 := pow_le_pow_left₀ (exp_pos 1).le (by linarith) 6
    _ ≤ 1001 := by norm_num

private theorem odd_one {q : ℕ} (hq : 1000 < q) :
    1 ≤ ⌊4 / π * sqrt q * log q⌋₊ ∧ (235:ℝ) < ⌊4 / π * sqrt q * log q⌋₊ := by
  have hqR : (1001:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := by linarith
  have hss : sqrt (q:ℝ) * sqrt (q:ℝ) = q := mul_self_sqrt hq0.le
  have hs31 : 31 ≤ sqrt (q:ℝ) := by
    rw [show (31:ℝ) = sqrt 961 by rw [show (961:ℝ) = 31^2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt (by linarith)
  have hL6 : 6 ≤ log (q:ℝ) := by
    rw [le_log_iff_exp_le hq0]; linarith [exp6_le]
  set s := sqrt (q:ℝ) with hs
  set L := log (q:ℝ) with hLdef
  have hpi := pi_lt_d2
  have hc : (1.2698:ℝ) ≤ 4 / π := by rw [le_div_iff₀ pi_pos]; nlinarith
  set x := 4 / π * s * L with hx
  have hx0 : 0 ≤ x := by positivity
  have hxH : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have hsL : 186 ≤ s * L := by nlinarith
  have hx236 : 236 ≤ x := by rw [hx, mul_assoc]; nlinarith
  have hH : (235:ℝ) < ⌊x⌋₊ := by linarith
  refine ⟨?_, hH⟩
  have : (1:ℝ) ≤ ⌊x⌋₊ := by linarith
  exact_mod_cast this

private theorem odd_two {q : ℕ} (hq : 1000 < q) :
    2 * (⌊4 / π * sqrt q * log q⌋₊ + 1) < q := by
  have hqR : (1001:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := by linarith
  have hss : sqrt (q:ℝ) * sqrt (q:ℝ) = q := mul_self_sqrt hq0.le
  have hs31 : 31 ≤ sqrt (q:ℝ) := by
    rw [show (31:ℝ) = sqrt 961 by rw [show (961:ℝ) = 31^2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt (by linarith)
  have hLs : log (q:ℝ) = 2 * log (sqrt (q:ℝ)) := by rw [log_sqrt hq0.le]; ring
  set s := sqrt (q:ℝ) with hs
  set L := log (q:ℝ) with hLdef
  have hs0 : 0 < s := by linarith
  have hl2 := log_two_lt_d9
  have hlogs : log s ≤ s / 16 - 1 + 4 * log 2 := by
    have h := log_le_sub_one_of_pos (show 0 < s / 16 by positivity)
    rw [log_div hs0.ne' (by norm_num), show (16:ℝ) = 2 ^ 4 by norm_num, log_pow] at h
    push_cast at h; linarith
  have hpi := pi_gt_d2
  have hc : 4 / π ≤ 1.2739 := by rw [div_le_iff₀ pi_pos]; nlinarith
  have hL0 : 0 ≤ L := log_nonneg (by linarith)
  set x := 4 / π * s * L with hx
  have hHx : (⌊x⌋₊:ℝ) ≤ x := Nat.floor_le (by positivity)
  have hLb : L ≤ s / 8 + 3.5453 := by linarith
  have hsL : s * L ≤ s * (s / 8 + 3.5453) := mul_le_mul_of_nonneg_left hLb hs0.le
  have hxb : x ≤ 1.2739 * (s * (s / 8 + 3.5453)) := by
    rw [hx, mul_assoc]
    exact mul_le_mul hc hsL (by positivity) (by norm_num)
  have : (2:ℝ) * (⌊x⌋₊ + 1) < q := by nlinarith
  exact_mod_cast this

private theorem odd_main {q : ℕ} (hq : 1000 < q) :
      1 + 4 * q / (π ^ 2 * (⌊4 / π * sqrt q * log q⌋₊ + 1)) *
          (log q + log (4 / π) + π ^ 2 / (12 * q ^ 2)) ≤
        1 / (2 * π) * sqrt q * log q + 1 / π * sqrt q * log (log q) + sqrt q -
          sqrt q / π * (log ⌊4 / π * sqrt q * log q⌋₊ + eulerMascheroniConstant + log 2 +
            3 / ⌊4 / π * sqrt q * log q⌋₊) := by
  have hH235 := (odd_one hq).2
  have hqR : (1001:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := by linarith
  have hss : sqrt (q:ℝ) * sqrt (q:ℝ) = q := mul_self_sqrt hq0.le
  have hs31 : 31 ≤ sqrt (q:ℝ) := by
    rw [show (31:ℝ) = sqrt 961 by rw [show (961:ℝ) = 31^2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt (by linarith)
  have hL6 : 6 ≤ log (q:ℝ) := by
    rw [le_log_iff_exp_le hq0]; linarith [exp6_le]
  have hLs : log (q:ℝ) = 2 * log (sqrt (q:ℝ)) := by rw [log_sqrt hq0.le]; ring
  set s := sqrt (q:ℝ) with hs
  set L := log (q:ℝ) with hLdef
  have hs0 : 0 < s := by linarith
  set x := 4 / π * s * L with hx
  set H := ⌊x⌋₊ with hHdef
  have hx0 : 0 ≤ x := by positivity
  have hHx : (H:ℝ) ≤ x := Nat.floor_le hx0
  have hxH : x < H + 1 := Nat.lt_floor_add_one x
  have hl2 := log_two_lt_d9
  have hpi := pi_gt_d2
  have hγ := eulerMascheroniConstant_lt_two_thirds
  have hl4 : log (4 / π) ≤ 0.2739 := by
    have h := log_le_sub_one_of_pos (show 0 < 4 / π by positivity)
    have : 4 / π ≤ 4 / 3.14 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi.le
    linarith [show (4:ℝ) / 3.14 ≤ 1.2739 by norm_num]
  have hl4' : 0 ≤ log (4 / π) := log_nonneg (by rw [le_div_iff₀ pi_pos]; linarith [pi_lt_four])
  have htiny : π ^ 2 / (12 * (q:ℝ) ^ 2) ≤ 0.001 := by
    have hp16 : π ^ 2 ≤ 16 := by nlinarith [pi_lt_four, pi_pos]
    have hq2 : (6561:ℝ) ≤ (q:ℝ) ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]; linarith
  have htiny' : 0 ≤ π ^ 2 / (12 * (q:ℝ) ^ 2) := by positivity
  set Lq := L + log (4 / π) + π ^ 2 / (12 * (q:ℝ) ^ 2) with hLq
  set K := s / π with hK
  have hK0 : 0 < K := by positivity
  have hKs : K ≤ 0.3185 * s := by
    rw [hK, div_le_iff₀ pi_pos]; nlinarith
  have hA : 4 * (q:ℝ) / (π ^ 2 * (H + 1)) ≤ K / L := by
    have key : s * π * x < s * π * (H + 1) := mul_lt_mul_of_pos_left hxH (by positivity)
    have ex : s * π * x = 4 * q * L := by
      rw [hx, ← hss]; field_simp
    have eK : K * (π ^ 2 * (H + 1)) = s * π * (H + 1) := by
      rw [hK]; field_simp
    rw [div_le_div_iff₀ (by positivity) (by linarith), eK]; linarith
  have hLq0 : 0 ≤ Lq := by positivity
  have hALq : 4 * (q:ℝ) / (π ^ 2 * (H + 1)) * Lq ≤ K * 1.0459 := by
    calc _ ≤ K / L * Lq := mul_le_mul_of_nonneg_right hA hLq0
      _ = K * (Lq / L) := by ring
      _ ≤ K * 1.0459 := by
        apply mul_le_mul_of_nonneg_left _ hK0.le
        rw [div_le_iff₀ (by linarith)]; linarith
  have hlogH : log (H:ℝ) ≤ log (4 / π) + L / 2 + log L := by
    have h := log_le_log (by linarith) hHx
    rw [hx, log_mul (by positivity) (by linarith), log_mul (by positivity) hs0.ne'] at h
    linarith
  have h1 : K * log (H:ℝ) ≤ K * (log (4 / π) + L / 2 + log L) :=
    mul_le_mul_of_nonneg_left hlogH hK0.le
  have h1' : K * log (4 / π) ≤ K * 0.2739 := mul_le_mul_of_nonneg_left hl4 hK0.le
  have h2 : K * eulerMascheroniConstant ≤ K * (2 / 3) := mul_le_mul_of_nonneg_left hγ.le hK0.le
  have h3 : K * log 2 ≤ K * 0.6932 := mul_le_mul_of_nonneg_left (by linarith) hK0.le
  have h4 : K * (3 / (H:ℝ)) ≤ K * (3 / 235) := by
    apply mul_le_mul_of_nonneg_left _ hK0.le
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hH235.le
  have hKL : 1 / (2 * π) * s * L = K * L / 2 := by rw [hK]; ring
  have hKL2 : 1 / π * s * log L = K * log L := by rw [hK]; ring
  rw [hKL, hKL2]
  have e : K * (log (H:ℝ) + eulerMascheroniConstant + log 2 + 3 / (H:ℝ)) =
    K * log (H:ℝ) + K * eulerMascheroniConstant + K * log 2 + K * (3 / (H:ℝ)) := by ring
  rw [e]
  have e2 : K * (log (4 / π) + L / 2 + log L) = K * log (4 / π) + K * L / 2 + K * log L := by ring
  linarith

private theorem odd_close_proof {q : ℕ} (hq : 1000 < q) :
    1 ≤ ⌊4 / π * sqrt q * log q⌋₊ ∧ 2 * (⌊4 / π * sqrt q * log q⌋₊ + 1) < q ∧
      1 + 4 * q / (π ^ 2 * (⌊4 / π * sqrt q * log q⌋₊ + 1)) *
          (log q + log (4 / π) + π ^ 2 / (12 * q ^ 2)) ≤
        1 / (2 * π) * sqrt q * log q + 1 / π * sqrt q * log (log q) + sqrt q -
          sqrt q / π * (log ⌊4 / π * sqrt q * log q⌋₊ + eulerMascheroniConstant + log 2 +
            3 / ⌊4 / π * sqrt q * log q⌋₊) :=
  ⟨(odd_one hq).1, odd_two hq, odd_main hq⟩



open Real Finset

/-- PROVED in S75, formerly LEAF: Pomerance 2011 Section 4, the bound for C_n on page 9, in cotangent form: for χ odd
the terms h and q - h of the head pair to cot(πm/q) times a cosine difference, as in
`PVOddFold1122.cot_sum_fold` restricted to m ≤ H. Class MEDIUM. -/
private theorem odd_head_fold {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq7 : 7 ≤ q) (hodd : χ (-1) ≠ 1) (H : ℕ) (hH : 1 ≤ H) (hHq : 2 * H < q) (M N : ℕ) :
    ‖∑ h ∈ univ.filter (fun h : ZMod q => h.val ≤ H ∨ q - H ≤ h.val),
        χ⁻¹ h * (Real.cot (π * h.val / q) : ℂ) *
          (ZMod.stdAddChar h ^ (N + 1) - ZMod.stdAddChar h ^ M)‖ ≤
      2 * ∑ m ∈ Icc 1 H,
        Real.cot (π * m / q) * |cos (m * (2 * π * M / q)) - cos (m * (2 * π * (N + 1) / q))| := by
  apply odd_head_fold_proof <;> assumption

/-- PROVED in S75, formerly LEAF: Pomerance 2011 Section 4, the bound for D_n on page 9, "estimated as with B_n", the
entry of Lemma 4: by `PVTailAbel1122.dual_bound` with w(h) = cot(πh/q)(e(h)^(N+1) - e(h)^M),
e(h)^n e(ah) = e((a+n)h), and the shifts a ↦ a + N + 1, a ↦ a + M turn the sum over a into
twice the sum over b of the tail norms. Class MEDIUM. -/
private theorem odd_tail_dual {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (H M N : ℕ) :
    ‖∑ h ∈ univ.filter (fun h : ZMod q => ¬ (h.val ≤ H ∨ q - H ≤ h.val)),
        χ⁻¹ h * (Real.cot (π * h.val / q) : ℂ) *
          (ZMod.stdAddChar h ^ (N + 1) - ZMod.stdAddChar h ^ M)‖ ≤
      2 / sqrt q * ∑ b : ZMod q, ‖∑ h ∈ univ.filter (fun h : ZMod q => ¬ (h.val ≤ H ∨ q - H ≤ h.val)),
        (cot (π * h.val / q) : ℂ) * ZMod.stdAddChar (b * h)‖ := by
  apply odd_tail_dual_proof <;> assumption

/-- PROVED in S75, formerly LEAF: Pomerance 2011 Section 4, page 10, the choice n = ⌊(4/π) q^(1/2) log q⌋ and the final
inequality: for q > 1000, 2(n+1) < q and 1 + 4q/(π²(n+1)) (log q + log(4/π) + π²/(12q²)) is at
most the remainder of `odd_truncated_large` at n. Uses log n ≤ log(4/π) + log √q + log log q,
n + 1 ≥ (4/π) √q log q and γ < 0.5773. Class MEDIUM. -/
private theorem odd_close {q : ℕ} (hq : 1000 < q) :
    1 ≤ ⌊4 / π * sqrt q * log q⌋₊ ∧ 2 * (⌊4 / π * sqrt q * log q⌋₊ + 1) < q ∧
      1 + 4 * q / (π ^ 2 * (⌊4 / π * sqrt q * log q⌋₊ + 1)) *
          (log q + log (4 / π) + π ^ 2 / (12 * q ^ 2)) ≤
        1 / (2 * π) * sqrt q * log q + 1 / π * sqrt q * log (log q) + sqrt q -
          sqrt q / π * (log ⌊4 / π * sqrt q * log q⌋₊ + eulerMascheroniConstant + log 2 +
            3 / ⌊4 / π * sqrt q * log q⌋₊) := by
  apply odd_close_proof <;> assumption

/-- The head of the cotangent sum over 2√q is at most √q/π ∑_{m ≤ H} |cos mβ - cos mα|/m,
Pomerance's bound for |C_n| before Lemma 2. PROVED from the LEAF `odd_head_fold` and
`PVOddTrunc1122.cot_le`. -/
private theorem head_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq7 : 7 ≤ q) (hodd : χ (-1) ≠ 1) (H : ℕ) (hH : 1 ≤ H) (hHq : 2 * H < q) (M N : ℕ) :
    ‖∑ h ∈ univ.filter (fun h : ZMod q => h.val ≤ H ∨ q - H ≤ h.val),
        χ⁻¹ h * (Real.cot (π * h.val / q) : ℂ) *
          (ZMod.stdAddChar h ^ (N + 1) - ZMod.stdAddChar h ^ M)‖ / (2 * sqrt q) ≤
      sqrt q / π * ∑ m ∈ Icc 1 H,
        |cos (m * (2 * π * M / q)) - cos (m * (2 * π * (N + 1) / q))| / m := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hs : 0 < sqrt (q : ℝ) := sqrt_pos.mpr hq0
  have h1 := odd_head_fold χ hq7 hodd H hH hHq M N
  have h2 : ∑ m ∈ Icc 1 H,
        Real.cot (π * m / q) * |cos (m * (2 * π * M / q)) - cos (m * (2 * π * (N + 1) / q))| ≤
      ∑ m ∈ Icc 1 H, q / π *
        (|cos (m * (2 * π * M / q)) - cos (m * (2 * π * (N + 1) / q))| / m) := by
    refine sum_le_sum fun m hm => ?_
    rw [mem_Icc] at hm
    have hc := cot_le (q := q) (h := m) hm.1 (by omega)
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have ha := abs_nonneg (cos (m * (2 * π * M / q)) - cos (m * (2 * π * (N + 1) / q)))
    calc Real.cot (π * m / q) * |cos (m * (2 * π * M / q)) - cos (m * (2 * π * (N + 1) / q))|
        ≤ q / (π * m) * |cos (m * (2 * π * M / q)) - cos (m * (2 * π * (N + 1) / q))| :=
          mul_le_mul_of_nonneg_right hc ha
      _ = q / π * (|cos (m * (2 * π * M / q)) - cos (m * (2 * π * (N + 1) / q))| / m) := by
          field_simp
  rw [← mul_sum] at h2
  set S := ∑ m ∈ Icc 1 H, |cos (m * (2 * π * M / q)) - cos (m * (2 * π * (N + 1) / q))| / m
  rw [div_le_iff₀ (by positivity)]
  have hqs : (q : ℝ) = sqrt q * sqrt q := (mul_self_sqrt hq0.le).symm
  calc _ ≤ 2 * (q / π * S) := h1.trans (by linarith)
    _ = sqrt q / π * S * (2 * sqrt q) := by linear_combination (2 * S / π) * hqs

/-- The tail of the cotangent sum over 2√q is at most 4q/(π²(H+1)) (log q + log(4/π) +
π²/(12q²)), Pomerance's bound for |D_n|. PROVED from the LEAF `odd_tail_dual` and the
pieces of `PVTailAbel1122`. -/
private theorem tail_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (H : ℕ) (hHq : 2 * (H + 1) < q) (M N : ℕ) :
    ‖∑ h ∈ univ.filter (fun h : ZMod q => ¬ (h.val ≤ H ∨ q - H ≤ h.val)),
        χ⁻¹ h * (Real.cot (π * h.val / q) : ℂ) *
          (ZMod.stdAddChar h ^ (N + 1) - ZMod.stdAddChar h ^ M)‖ / (2 * sqrt q) ≤
      4 * q / (π ^ 2 * (H + 1)) * (log q + log (4 / π) + π ^ 2 / (12 * q ^ 2)) := by
  have hq1 : 1 < q := by omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hs : 0 < sqrt (q : ℝ) := sqrt_pos.mpr hq0
  have hd := odd_tail_dual χ hχ H M N
  have hV := tail_V_sum (q := q) H hHq
  have hC := csc_sum hq1
  have hy0 : 0 < π * ((H : ℝ) + 1) / q := by positivity
  have hy1 : π * ((H : ℝ) + 1) / q < π / 2 := by
    have : (2 : ℝ) * ((H : ℝ) + 1) < q := by exact_mod_cast hHq
    rw [div_lt_div_iff₀ hq0 two_pos]; nlinarith [pi_pos]
  obtain ⟨hcp, hcl⟩ := cot_pos_le_inv hy0 hy1
  have hcl' : cot (π * ((H : ℝ) + 1) / q) ≤ q / (π * ((H : ℝ) + 1)) := by
    rw [one_div_div] at hcl; exact hcl
  set Lq := log q + log (4 / π) + π ^ 2 / (12 * q ^ 2)
  set C := ∑ a ∈ Icc 1 (q - 1), 1 / sin (π * a / q)
  have hC0 : 0 ≤ C := by
    refine sum_nonneg fun a ha => ?_
    rw [mem_Icc] at ha
    have : 0 < sin (π * a / q) := by
      apply sin_pos_of_pos_of_lt_pi
      · have : (1:ℝ) ≤ a := by exact_mod_cast ha.1
        positivity
      · have : (a : ℝ) < q := by exact_mod_cast (show a < q by omega)
        rw [div_lt_iff₀ hq0]; nlinarith [pi_pos]
    positivity
  set T := ‖∑ h ∈ univ.filter (fun h : ZMod q => ¬ (h.val ≤ H ∨ q - H ≤ h.val)),
        χ⁻¹ h * (Real.cot (π * h.val / q) : ℂ) *
          (ZMod.stdAddChar h ^ (N + 1) - ZMod.stdAddChar h ^ M)‖
  have h1 : T ≤ 2 / sqrt q * (2 * (q / (π * ((H : ℝ) + 1))) * (2 * q / π * Lq)) := by
    refine hd.trans (mul_le_mul_of_nonneg_left (hV.trans ?_) (by positivity))
    have : 2 * cot (π * ((H : ℝ) + 1) / q) * C ≤ 2 * (q / (π * ((H : ℝ) + 1))) * C :=
      mul_le_mul_of_nonneg_right (by linarith) hC0
    refine this.trans (mul_le_mul_of_nonneg_left hC.le (by positivity))
  rw [div_le_iff₀ (by positivity)]
  have hqs : (q : ℝ) = sqrt q * sqrt q := (mul_self_sqrt hq0.le).symm
  calc T ≤ 2 / sqrt q * (2 * (q / (π * ((H : ℝ) + 1))) * (2 * q / π * Lq)) := h1
    _ = 4 * q / (π ^ 2 * ((H : ℝ) + 1)) * Lq * (2 * sqrt q) := by
      field_simp
      rw [sq_sqrt hq0.le]; ring

/-- From the PROVED identity `PVOddCot1122.polya_interval_cot` and |τ(χ⁻¹)| = √q:
‖S‖ ≤ 1 + ‖W‖/(2√q), Pomerance page 9, the terms χ(M)/2 + χ(N)/2. PROVED. -/
private theorem interval_le_cot_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q ≠ 1) {M N : ℕ} (hMN : M ≤ N + 1) :
    ‖∑ m ∈ Icc M N, χ (m : ZMod q)‖ ≤
      1 + ‖∑ h : ZMod q, χ⁻¹ h * (Real.cot (π * h.val / q) : ℂ) *
          (ZMod.stdAddChar h ^ (N + 1) - ZMod.stdAddChar h ^ M)‖ / (2 * sqrt q) := by
  have hid := LeanLab.HelfgottMajor.PVOddCot1122.polya_interval_cot hχ hq hMN
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hs : 0 < sqrt (q : ℝ) := sqrt_pos.mpr hq0
  have hg := norm_gauss_inv hχ
  set S := ∑ m ∈ Icc M N, χ (m : ZMod q)
  set W := ∑ h : ZMod q, χ⁻¹ h * (Real.cot (π * h.val / q) : ℂ) *
          (ZMod.stdAddChar h ^ (N + 1) - ZMod.stdAddChar h ^ M)
  set G := gaussSum χ⁻¹ ZMod.stdAddChar
  have hn := congrArg norm hid
  rw [norm_mul, hg] at hn
  have hc : ‖χ ((N + 1 : ℕ) : ZMod q) - χ (M : ZMod q)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have := DirichletCharacter.norm_le_one χ ((N + 1 : ℕ) : ZMod q)
    have := DirichletCharacter.norm_le_one χ (M : ZMod q)
    linarith
  have htri : ‖-(1 / 2) * G * (χ ((N + 1 : ℕ) : ZMod q) - χ (M : ZMod q)) - Complex.I / 2 * W‖ ≤
      1 / 2 * sqrt q * 2 + 1 / 2 * ‖W‖ := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_mul, hg]
      have : ‖-(1 / 2 : ℂ)‖ = 1 / 2 := by simp
      rw [this]
      exact mul_le_mul_of_nonneg_left hc (by positivity)
    · rw [norm_mul]
      have : ‖Complex.I / 2‖ = 1 / 2 := by simp
      rw [this]
  rw [← hn] at htri
  rw [div_eq_mul_inv, mul_inv]
  have hsq : sqrt (q : ℝ) * ‖S‖ ≤ sqrt q * (1 + ‖W‖ * (2⁻¹ * (sqrt q)⁻¹)) := by
    have : sqrt q * (1 + ‖W‖ * (2⁻¹ * (sqrt q)⁻¹)) = 1 / 2 * sqrt q * 2 + 1 / 2 * ‖W‖ := by
      field_simp
    rw [this]; exact htri
  exact le_of_mul_le_mul_left hsq hs

/-- Assembly: exactly the LEAF `PVOddTrunc1122.odd_truncated_large`. PROVED from the LEAFs
above and those of `PVTailAbel1122`. -/
private theorem odd_truncated_large_core {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : 1000 < q) (hodd : χ (-1) ≠ 1) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ M N : ℕ,
      ‖∑ m ∈ Icc M N, χ (m : ZMod q)‖ ≤
        sqrt q / π * ∑ m ∈ Icc 1 H,
          |cos (m * (2 * π * M / q)) - cos (m * (2 * π * (N + 1) / q))| / m +
        (1 / (2 * π) * sqrt q * log q + 1 / π * sqrt q * log (log q) + sqrt q -
          sqrt q / π * (log H + eulerMascheroniConstant + log 2 + 3 / H)) := by
  obtain ⟨hH1, hHq, hcl⟩ := odd_close hq
  set H := ⌊4 / π * sqrt q * log q⌋₊ with hHdef
  refine ⟨H, hH1, fun M N => ?_⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hs : 0 < sqrt (q : ℝ) := sqrt_pos.mpr hq0
  set Lq := log q + log (4 / π) + π ^ 2 / (12 * q ^ 2)
  have hLq : 0 ≤ 4 * q / (π ^ 2 * ((H : ℝ) + 1)) * Lq := by
    have : 0 ≤ log (q : ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
    have : 0 ≤ log (4 / π) := log_nonneg (by rw [le_div_iff₀ pi_pos]; linarith [pi_lt_four])
    positivity
  have hhead0 : 0 ≤ sqrt q / π * ∑ m ∈ Icc 1 H,
      |cos (m * (2 * π * M / q)) - cos (m * (2 * π * (N + 1) / q))| / m := by
    refine mul_nonneg (by positivity) (sum_nonneg fun m _ => by positivity)
  by_cases hMN : M ≤ N + 1
  · have h1 := interval_le_cot_sum χ hχ (by omega) hMN
    set f : ZMod q → ℂ := fun h => χ⁻¹ h * (Real.cot (π * h.val / q) : ℂ) *
          (ZMod.stdAddChar h ^ (N + 1) - ZMod.stdAddChar h ^ M)
    have hsplit := (sum_filter_add_sum_filter_not univ
      (fun h : ZMod q => h.val ≤ H ∨ q - H ≤ h.val) f)
    have htri := norm_add_le (∑ h ∈ univ.filter (fun h : ZMod q => h.val ≤ H ∨ q - H ≤ h.val), f h)
      (∑ h ∈ univ.filter (fun h : ZMod q => ¬ (h.val ≤ H ∨ q - H ≤ h.val)), f h)
    rw [hsplit] at htri
    have hd : 0 < 2 * sqrt (q : ℝ) := by positivity
    have hdiv := div_le_div_of_nonneg_right htri hd.le
    rw [add_div] at hdiv
    have hh := head_bound χ (by omega) hodd H hH1 (by omega) M N
    have ht := tail_bound χ hχ H hHq M N
    linarith
  · have hE : Icc M N = ∅ := by
      ext m; simp only [mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hE, sum_empty, norm_zero]
    linarith

/-- LEAF: Pomerance 2011 proof of Theorem 1 for odd χ, large moduli q > 1000: the Polya Fourier
expansion of the interval indicator, Frolenkov display 12, truncated at Pomerance's parameter H
with his explicit truncation error, Frolenkov displays 15 and 21, reduced through display 10 and
|τ(χ)| = √q, Frolenkov displays 13, 14 and 22; here the full length bound `odd_full_bound` no
longer suffices, the remainder at H = (q-1)/2 being below 1 from q = 14763 on and of size
-√q log q/(2π) asymptotically, so cancellation in the h sum beyond H is needed. Class HARD. -/
theorem odd_truncated_large {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : 1000 < q) (hodd : χ (-1) ≠ 1) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ M N : ℕ,
      ‖∑ m ∈ Icc M N, χ (m : ZMod q)‖ ≤
        sqrt q / π * ∑ m ∈ Icc 1 H,
          |cos (m * (2 * π * M / q)) - cos (m * (2 * π * (N + 1) / q))| / m +
        (1 / (2 * π) * sqrt q * log q + 1 / π * sqrt q * log (log q) + sqrt q -
          sqrt q / π * (log H + eulerMascheroniConstant + log 2 + 3 / H)) := by
  exact odd_truncated_large_core χ hχ hq hodd

/-- Assembly: exactly `PVCases1122.odd_truncated`. For q ≤ 1000, H = (q-1)/2 with
`odd_full_bound` and `remainder_ge_one`; for q > 1000, the LEAF `odd_truncated_large`. -/
theorem odd_truncated {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq7 : 7 ≤ q) (hodd : χ (-1) ≠ 1) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ M N : ℕ,
      ‖∑ m ∈ Icc M N, χ (m : ZMod q)‖ ≤
        sqrt q / π * ∑ m ∈ Icc 1 H,
          |cos (m * (2 * π * M / q)) - cos (m * (2 * π * (N + 1) / q))| / m +
        (1 / (2 * π) * sqrt q * log q + 1 / π * sqrt q * log (log q) + sqrt q -
          sqrt q / π * (log H + eulerMascheroniConstant + log 2 + 3 / H)) := by
  by_cases hQ : q ≤ 1000
  · refine ⟨(q - 1) / 2, by omega, fun M N => ?_⟩
    have a := odd_full_bound χ hχ hq7 hodd M N
    have b := remainder_ge_one hq7 hQ
    linarith
  · exact odd_truncated_large χ hχ (by omega) hodd

end LeanLab.HelfgottMajor.PVOddTrunc1122

