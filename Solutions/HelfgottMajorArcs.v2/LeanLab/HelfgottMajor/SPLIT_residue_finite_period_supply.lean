module

public import LeanLab.HelfgottMajor.SPLIT_landau_residue_open_disk
public import LeanLab.PNTPort.DirichletZF.LogDeriv
public import LeanLab.HelfgottMajor.Decomp510a
public import LeanLab.HelfgottMajor.Residue123

/-!
Finite sum estimates for the residue certificate derived from P0014 pages 36 and 37.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor
open Real Finset

/-- LEAF. Class EASY. P0014 page 36, display 4.18 at one.
At the end of any whole number of periods the boundary term vanishes.
The error of the finite harmonic sum has norm at most M divided by N + 1. -/
theorem L_one_period_approx {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {M : ℝ} (hM : ∀ n : ℕ, ‖∑ m ∈ Icc 1 n, χ (m : ZMod q)‖ ≤ M)
    (N : ℕ) (hN : q ∣ N) :
    ‖DirichletCharacter.LFunction χ 1 -
      ∑ n ∈ range N, χ ((n + 1 : ℕ) : ZMod q) / ((n + 1 : ℕ) : ℂ)‖ ≤
      M / (N + 1) := by
  have hzero : (∑ m ∈ Icc 1 N, χ (m : ZMod q)) = 0 := by
    obtain ⟨k, rfl⟩ := hN
    induction k with
    | zero => simp
    | succ k ih => rwa [Nat.mul_succ, StripBound123.partialSum_add_period χ hχ]
  have h := StripBound123.norm_tail_le hM (s := (1 : ℂ)) (by norm_num) N
  rw [StripBound123.LFunction_eq_head_add_tail χ hχ (by norm_num) N, hzero,
    zero_mul, sub_zero]
  simpa [Complex.cpow_neg_one, Real.rpow_neg_one, div_eq_mul_inv] using h

/-- LEAF. Class MEDIUM. P0014 pages 36 and 37, displays 4.18 and 4.23.
At the end of a complete period the derivative at one differs from the
derivative of the finite Dirichlet sum by at most 6 M divided by √(N+1).
The estimate uses a Cauchy circle of radius one half about one. -/
theorem L_deriv_one_period_approx {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {M : ℝ} (hM : ∀ n : ℕ, ‖∑ m ∈ Icc 1 n, χ (m : ZMod q)‖ ≤ M)
    (N : ℕ) (hN : q ∣ N) :
    let P := fun s : ℂ => ∑ n ∈ range N, χ ((n + 1 : ℕ) : ZMod q) * ((n + 1 : ℕ) : ℂ) ^ (-s)
    ‖deriv (DirichletCharacter.LFunction χ) 1 - deriv P 1‖ ≤ 6 * M / √(N + 1) := by
  intro P
  have hpos : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hzero : (∑ m ∈ Icc 1 N, χ (m : ZMod q)) = 0 := by
    obtain ⟨k, rfl⟩ := hN
    induction k with
    | zero => simp
    | succ k ih => rwa [Nat.mul_succ, StripBound123.partialSum_add_period χ hχ]
  have hP : Differentiable ℂ P := by
    apply Differentiable.fun_sum
    intro i hi
    exact (differentiable_const _).mul
      (differentiable_neg.const_cpow (Or.inl (by exact_mod_cast Nat.succ_ne_zero i)))
  have hL := DirichletCharacter.differentiable_LFunction hχ
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (f := fun s : ℂ => DirichletCharacter.LFunction χ s - P s) (c := 1) (R := 1 / 2)
    (C := 3 * M / √(N + 1)) (by norm_num) (hL.sub hP).diffContOnCl
  have hb : ∀ z ∈ Metric.sphere (1 : ℂ) (1 / 2),
      ‖DirichletCharacter.LFunction χ z - P z‖ ≤ 3 * M / √(N + 1) := by
    intro z hz
    have hd := Metric.mem_sphere.mp hz
    rw [Complex.dist_eq] at hd
    have hσ := Complex.abs_re_le_norm (z - 1)
    rw [hd, Complex.sub_re, Complex.one_re] at hσ
    have hhalf : 1 / 2 ≤ z.re := by linarith only [(abs_le.mp hσ).1]
    have hσ0 : 0 < z.re := by linarith
    have hnorm : ‖z‖ ≤ 3 / 2 := by
      have h := norm_add_le (z - 1) 1
      rw [sub_add_cancel, hd, norm_one] at h
      linarith
    have hratio : ‖z‖ / z.re ≤ 3 := (div_le_iff₀ hσ0).mpr (by linarith)
    have hpow := StripBound123.rpow_neg_le_inv_sqrt hhalf (x := ((N + 1 : ℕ) : ℝ))
      (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N))
    have ht := StripBound123.norm_tail_le hM hσ0 N
    rw [StripBound123.LFunction_eq_head_add_tail χ hχ hσ0 N, hzero, zero_mul, sub_zero]
    change ‖P z + _ - P z‖ ≤ _
    rw [add_sub_cancel_left]
    refine ht.trans ?_
    push_cast at hpow ⊢
    calc
      _ ≤ (M * 3) * (√(N + 1))⁻¹ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hratio hpos) hpow (by positivity) (by positivity)
      _ = _ := by ring
  have h := hC hb
  rw [deriv_fun_sub hL.differentiableAt hP.differentiableAt] at h
  exact h.trans_eq (by ring)

/-- LEAF. Class EASY. P0014 page 36, display 4.18.
The derivative at one of the finite Dirichlet polynomial has real weights
minus log n divided by n. -/
theorem deriv_period_polynomial {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) :
    deriv (fun s : ℂ => ∑ n ∈ range N,
        χ ((n + 1 : ℕ) : ZMod q) * ((n + 1 : ℕ) : ℂ) ^ (-s)) 1 =
      -(∑ n ∈ range N, (log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) •
        χ ((n + 1 : ℕ) : ZMod q)) := by
  have hd (n : ℕ) : HasDerivAt
      (fun s : ℂ => χ ((n + 1 : ℕ) : ZMod q) * ((n + 1 : ℕ) : ℂ) ^ (-s))
      (-((log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) • χ ((n + 1 : ℕ) : ZMod q))) 1 := by
    have h := (((hasDerivAt_id (1 : ℂ)).neg).const_cpow
      (c := ((n + 1 : ℕ) : ℂ)) (Or.inl (by exact_mod_cast Nat.succ_ne_zero n))).const_mul
        (χ ((n + 1 : ℕ) : ZMod q))
    convert h using 1 <;> (try with_reducible_and_instances rfl) <;> try rfl
    simp only [Pi.neg_apply, id_eq]
    rw [Complex.real_smul, Complex.ofReal_div, Complex.natCast_log, Complex.ofReal_natCast,
      Complex.cpow_neg_one]
    ring
  rw [← sum_neg_distrib]
  exact (HasDerivAt.fun_sum (fun n _ => hd n)).deriv

/-- LEAF. Class EASY. P0014 page 36, displays 4.17 and 4.18.
The norm of every initial character sum is at most half the totient.
The prefix and its complement have opposite sums in a complete period. -/
theorem norm_partial_sum_le_half_totient {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ j ∈ range n, χ ((1+j : ℕ) : ZMod q)‖ ≤ (q.totient : ℝ)/2 := by
  let f (j : ℕ) := χ ((1+j : ℕ) : ZMod q)
  have hm (j : ℕ) : ‖χ (j : ZMod q)‖ = if q.Coprime j then 1 else 0 := by
    split_ifs with hj
    · have hu := (ZMod.isUnit_iff_coprime j q).mpr hj.symm
      exact χ.unit_norm_eq_one hu.unit
    · rw [χ.map_nonunit (mt (ZMod.isUnit_iff_coprime j q).mp (fun h => hj h.symm)), norm_zero]
  have hmass : (∑ j ∈ range q, ‖f j‖) = q.totient := by
    have h := (sum_range_succ' (fun j : ℕ => ‖χ (j : ZMod q)‖) q).symm.trans
      (sum_range_succ _ q)
    simp only [ZMod.natCast_self, Nat.cast_zero] at h
    have heq := add_right_cancel h
    calc
      _ = ∑ j ∈ range q, ‖χ (j : ZMod q)‖ := by simpa only [f, Nat.add_comm] using heq
      _ = _ := by simp only [hm, Finset.sum_boole, Nat.totient_eq_card_coprime]
  rw [Residue123.psum_mod χ hχ n]
  let r := n % q
  have hr : r ≤ q := (Nat.mod_lt n (NeZero.pos q)).le
  have hqsum : ∑ j ∈ range q, f j = 0 := by simpa [f] using Residue123.psum_add_period χ hχ 0
  have hs := sum_range_add f r (q-r)
  have ha := sum_range_add (fun j => ‖f j‖) r (q-r)
  rw [Nat.add_sub_cancel' hr, hqsum] at hs
  rw [Nat.add_sub_cancel' hr, hmass] at ha
  have he : ∑ j ∈ range r, f j = -(∑ j ∈ range (q-r), f (r+j)) :=
    eq_neg_of_add_eq_zero_left hs.symm
  have hl := norm_sum_le (range r) f
  have hu := norm_sum_le (range (q-r)) (fun j => f (r+j))
  rw [← norm_neg, ← he] at hu
  change ‖∑ j ∈ range r, f j‖ ≤ _
  linarith only [hl,hu,ha]

/-- LEAF. Class EASY. P0014 page 36, display 4.18.
Summation by parts with log n divided by n bounds the finite derivative sum
by three quarters of a uniform bound on the initial sums. -/
theorem norm_log_weighted_sum_le (a : ℕ → ℂ) {M : ℝ}
    (hM : ∀ n : ℕ, ‖∑ j ∈ range n, a j‖ ≤ M) (N : ℕ) (hN : 3 ≤ N) :
    ‖∑ j ∈ range N, (log ((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) • a j‖ ≤
      (3 / 4 : ℝ) * M := by
  let w (j : ℕ) : ℝ := log ((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hw (j : ℕ) : 0 ≤ w j := by
    dsimp [w]
    exact div_nonneg (log_nonneg (by exact_mod_cast Nat.succ_pos j)) (by positivity)
  have hw0 : w 0 = 0 := by simp [w]
  have hw12 : w 1 ≤ w 2 := by
    norm_num [w]
    linarith only [log_two_lt_d9, log_three_gt_d9]
  have hstep (j : ℕ) : w (j + 2 + 1) ≤ w (j + 2) := by
    have hj : (3 : ℝ) ≤ ((j + 2 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ j + 2 + 1)
    unfold w
    exact log_div_self_antitoneOn (exp_one_lt_three.le.trans hj)
      (exp_one_lt_three.le.trans (hj.trans (by exact_mod_cast Nat.le_succ _)))
      (by exact_mod_cast Nat.le_succ _)
  have htail (k : ℕ) :
      ∑ j ∈ range k, |w (2 + j + 1) - w (2 + j)| = w 2 - w (2 + k) := by
    calc
      _ = ∑ j ∈ range k, (w (2 + j) - w (2 + j + 1)) := by
        apply sum_congr rfl
        intro j _
        rw [abs_of_nonpos (sub_nonpos.mpr (by simpa only [Nat.add_comm 2 j] using hstep j)), neg_sub]
      _ = _ := by
        simpa only [Nat.add_zero, Nat.add_assoc] using
          (Finset.sum_range_sub' (fun j => w (2 + j)) k)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, N - 1 = 2 + k := ⟨N - 3, by omega⟩
  have hvar : (∑ j ∈ range (N - 1), |w (j + 1) - w j|) = 2 * w 2 - w (N - 1) := by
    rw [hk, sum_range_add, htail k]
    simp only [sum_range_succ, sum_range_zero, zero_add, hw0, sub_zero,
      abs_of_nonneg (hw 1), abs_of_nonneg (sub_nonneg.mpr hw12)]
    ring
  have hcap : 2 * w 2 ≤ 3 / 4 := by
    norm_num [w]
    linarith only [log_three_lt_d9]
  change ‖∑ j ∈ range N, w j • a j‖ ≤ _
  rw [sum_range_by_parts]
  calc
    _ ≤ ‖w (N - 1) • ∑ j ∈ range N, a j‖ +
        ‖∑ j ∈ range (N - 1), (w (j + 1) - w j) • ∑ i ∈ range (j + 1), a i‖ :=
      norm_sub_le _ _
    _ ≤ w (N - 1) * M + (∑ j ∈ range (N - 1), |w (j + 1) - w j|) * M := by
      apply add_le_add
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw _)]
        exact mul_le_mul_of_nonneg_left (hM _) (hw _)
      · rw [sum_mul]
        refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
    _ = (2 * w 2) * M := by rw [hvar]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcap hM0

/-- LEAF. Class MEDIUM. P0014 page 36, display 4.18.
A rational cosine check encloses the real parts used in a finite character sum.
At an argument between zero and sixteen fifths, the error of the
degree sixteen Taylor polynomial is at most one ten thousandth. -/
theorem cos_taylor_enclosure_for_period_check (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 16/5) :
    |cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 +
      x^12/479001600 - x^14/87178291200 + x^16/20922789888000)| ≤ 1/10000 := by
  let I := Set.Icc (0 : ℝ) (16/5)
  have hI : 0 < (16/5 : ℝ) := by norm_num
  have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, hI.le⟩
  have hder (n : ℕ) : iteratedDeriv n cos 0 = if n % 2 = 0 then (-1)^ (n/2) else 0 := by
    by_cases he : n % 2 = 0
    · rw [ite_eq_left he]
      have hn : n = 2 * (n / 2) := by omega
      conv_lhs => rw [hn, iteratedDeriv_even_cos]
      simp
    · rw [ite_eq_right he]
      have hn : n = 2 * (n / 2) + 1 := by omega
      conv_lhs => rw [hn, iteratedDeriv_odd_cos]
      simp
  have hpoly :
      taylorWithinEval cos 16 I 0 x =
        1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 +
          x^12/479001600 - x^14/87178291200 + x^16/20922789888000 := by
    rw [taylor_within_apply]
    have hdw (k : ℕ) : iteratedDerivWithin k cos I 0 = iteratedDeriv k cos 0 :=
      iteratedDerivWithin_cos_Icc k hI h0I
    simp only [hdw, hder, sub_zero, smul_eq_mul]
    norm_num [Finset.sum_range_succ, Nat.factorial]
    ring
  have hnorm (y : ℝ) (hy : y ∈ I) : ‖iteratedDerivWithin 17 cos I y‖ ≤ 1 := by
    rw [iteratedDerivWithin_cos_Icc _ hI hy, Real.norm_eq_abs]
    exact abs_iteratedDeriv_cos_le_one _ _
  have ht := taylor_mean_remainder_bound (n := 16) (C := 1) (x := x)
    hI.le (contDiff_cos.contDiffOn : ContDiffOn ℝ 17 cos I) (show x ∈ I from ⟨h0,h1⟩) hnorm
  rw [hpoly, Real.norm_eq_abs] at ht
  refine ht.trans ?_
  have hx : x^17 ≤ (16/5 : ℝ)^17 := pow_le_pow_left₀ h0 h1 _
  norm_num [Nat.factorial] at hx ⊢
  linarith only [hx]

/-- LEAF. Class EASY. P0014 page 36, display 4.18.
Rational polynomial checks give lower bounds on the cosines of rational
multiples of pi used in the finite harmonic sum. -/
theorem cos_angle_lower_of_rational_check (k m : ℕ) (hm : 0 < m) (hk : 2 * k ≤ m)
    (lower : ℝ)
    (hcheck : let x := (2 * (k : ℝ) / m) * (3141593 / 1000000)
      lower ≤ 1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 +
        x^12/479001600 - x^14/87178291200 + x^16/20922789888000 - 1/5000) :
    lower ≤ cos ((2 * (k : ℝ) / m) * π) := by
  let u : ℝ := 2 * (k : ℝ) / m
  let x : ℝ := u * (3141593 / 1000000)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u ≤ 1 := by
    dsimp [u]
    rw [div_le_iff₀ hm0, one_mul]
    exact_mod_cast hk
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x ≤ 16/5 := by
    dsimp [x]
    linarith only [mul_le_mul_of_nonneg_right hu1 (by norm_num : (0 : ℝ) ≤ 3141593/1000000)]
  have ht := abs_le.mp (cos_taylor_enclosure_for_period_check x hx0 hx1)
  have hd : |u * π - x| ≤ 1/1000000 := by
    rw [show u * π - x = u * (π - 3141593 / 1000000) by dsimp [x]; ring,
      abs_mul, abs_of_nonneg hu0, abs_of_nonpos (sub_nonpos.mpr (show π ≤ 3141593 / 1000000 by linarith only [pi_lt_d6]))]
    have h := mul_le_mul hu1 (show -(π - 3141593/1000000) ≤ 1/1000000 by
      linarith only [pi_gt_d6]) (by linarith only [pi_lt_d6]) zero_le_one
    simpa only [one_mul] using h
  have hc := abs_le.mp ((abs_cos_sub_cos_le (u * π) x).trans hd)
  change lower ≤ cos (u * π)
  change lower ≤ 1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 +
    x^12/479001600 - x^14/87178291200 + x^16/20922789888000 - 1/5000 at hcheck
  linarith only [hcheck, ht.1, hc.1]

/-- LEAF. Class EASY. P0014 page 36, display 4.18.
A rational test bounds the real part of a root of unity after reflecting
the angle into the interval from zero to pi. -/
theorem re_exp_root_pow_ge_of_rational_check (m j : ℕ) (hm : 0 < m) (hj : j < m)
    (lower : ℝ)
    (hcheck : let k := min j (m-j)
      let x := (2 * (k : ℝ) / m) * (3141593 / 1000000)
      lower ≤ 1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 +
        x^12/479001600 - x^14/87178291200 + x^16/20922789888000 - 1/5000) :
    lower ≤ (Complex.exp (2 * (π : ℂ) * Complex.I / m) ^ j).re := by
  let k := min j (m-j)
  have hk1 : k ≤ j := min_le_left _ _
  have hk2 : k ≤ m-j := min_le_right _ _
  have hk : 2 * k ≤ m := by omega
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hcos : (Complex.exp (2 * (π : ℂ) * Complex.I / m) ^ j).re =
      cos ((2 * (j : ℝ) / m) * π) := by
    rw [← Complex.exp_nat_mul]
    rw [show (j : ℂ) * (2 * (π : ℂ) * Complex.I / m) =
      ((((2 * (j : ℝ) / m) * π : ℝ)) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.exp_ofReal_mul_I_re _
  rw [hcos]
  have h := cos_angle_lower_of_rational_check k m hm hk lower hcheck
  by_cases hle : j ≤ m-j
  · simpa only [k, min_eq_left hle] using h
  have hk' : k = m-j := min_eq_right (le_of_not_ge hle)
  have he : (2 * (k : ℝ) / m) * π = 2 * π - (2 * (j : ℝ) / m) * π := by
    rw [hk', Nat.cast_sub hj.le]
    field_simp [hm0]
  rwa [he, cos_two_pi_sub] at h

/-- LEAF. Class MEDIUM. P0014 page 36, display 4.18.
Rational lower bounds on the real parts of roots of unity give a finite
lower bound on the real harmonic head of a character. -/
theorem re_harmonic_head_ge_of_root_table {q m N : ℕ} [NeZero q] [NeZero m]
    (χ : DirichletCharacter ℂ q) (g : ZMod q) (hg : g ^ m = 1)
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ m) (exponent : ℕ → ℕ)
    (hexponent : ∀ n : ℕ, n.Coprime q → g ^ exponent n = (n : ZMod q))
    (lower : ℕ → ℚ) (hlower : ∀ j < m, (lower j : ℝ) ≤ (ζ ^ j).re) (A : ℚ)
    (hcheck : ∀ k < m, A ≤ ∑ j ∈ range N,
      (if (j + 1).Coprime q then lower (k * exponent (j + 1) % m) else 0) /
        (j + 1 : ℕ)) :
    (A : ℝ) ≤ (∑ j ∈ range N, χ ((j + 1 : ℕ) : ZMod q) / ((j + 1 : ℕ) : ℂ)).re := by
  have hχg : χ g ^ m = 1 := by rw [← map_pow, hg, map_one]
  obtain ⟨k, hk, hval⟩ := hζ.eq_pow_of_pow_eq_one hχg
  let b (n : ℕ) := if n.Coprime q then lower (k * exponent n % m) else 0
  have hterm (n : ℕ) : (b n : ℝ) ≤ (χ (n : ZMod q)).re := by
    by_cases hn : n.Coprime q
    · rw [← hexponent n hn, map_pow, ← hval, ← pow_mul]
      have h := hlower (k * exponent n % m) (Nat.mod_lt _ (NeZero.pos m))
      have hp : ζ ^ (k * exponent n % m) = ζ ^ (k * exponent n) := by
        rw [hζ.eq_orderOf, pow_mod_orderOf]
      rw [hp] at h
      simpa only [b, ite_eq_left hn] using h
    · rw [χ.map_nonunit (mt (ZMod.isUnit_iff_coprime n q).mp hn), Complex.zero_re]
      simp [b, hn]
  have hl : (A : ℝ) ≤ ∑ j ∈ range N, (b (j + 1) : ℝ) / (j + 1 : ℕ) := by
    have hcast := (Rat.cast_le (K := ℝ)).mpr (show A ≤ ∑ j ∈ range N, b (j + 1) / (j + 1 : ℕ)
      from hcheck k hk)
    push_cast at hcast
    simpa only [Nat.cast_add, Nat.cast_one] using hcast
  apply hl.trans
  rw [Complex.re_sum]
  apply sum_le_sum
  intro j _
  rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]
  exact div_le_div_of_nonneg_right (hterm (j + 1)) (by positivity)

/-- LEAF. Class MEDIUM. P0014 page 36, display 4.18.
The real part of the harmonic sum over two periods modulo thirteen
is at least forty nine hundredths for every character. -/
theorem re_harmonic_sum_two_periods_mod_thirteen (χ : DirichletCharacter ℂ 13) :
    (49 / 100 : ℝ) ≤
      (∑ n ∈ range 26, χ ((n + 1 : ℕ) : ZMod 13) / ((n + 1 : ℕ) : ℂ)).re := by
  let ζ := Complex.exp (2 * (π : ℂ) * Complex.I / 12)
  have hζ : IsPrimitiveRoot ζ 12 := Complex.isPrimitiveRoot_exp 12 (by decide)
  let lower : List ℚ :=
    [999/1000, 865/1000, 499/1000, -1/1000, -501/1000, -867/1000, -1001/1000, -867/1000, -501/1000, -1/1000, 499/1000, 865/1000]
  have hlower (j : ℕ) (hj : j < 12) : (lower.getD j 0 : ℝ) ≤ (ζ ^ j).re := by
    apply re_exp_root_pow_ge_of_rational_check 12 j (by decide) hj
    interval_cases j <;> norm_num [lower, Nat.min_def]
  let logs : List ℕ := [0, 0, 1, 4, 2, 9, 5, 11, 3, 8, 10, 7, 6]
  let exponent (r : ℕ) := logs.getD (r % 13) 0
  have hexponent (r : ℕ) (hr : r.Coprime 13) : (2 : ZMod 13) ^ exponent r = r := by
    have hr' : r % 13 ≠ 0 := fun h =>
      (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 13)).mp hr.symm
        (Nat.dvd_of_mod_eq_zero h)
    dsimp only [exponent]
    rw [← ZMod.natCast_mod r 13]
    have hm := Nat.mod_lt r (by decide : 0 < 13)
    generalize r % 13 = j at hm hr' ⊢
    interval_cases j <;> first | contradiction | decide
  have hcheck (k : ℕ) (hk : k < 12) :
      (49 / 100 : ℚ) ≤ ∑ j ∈ range 26,
        (if (j + 1).Coprime 13 then lower.getD (k * exponent (j + 1) % 12) 0 else 0) /
          (j + 1 : ℕ) := by
    rw [← Multiset.toFinset_range]
    change (49 / 100 : ℚ) ≤ ∑ j ∈ (List.range 26).toFinset,
      (if (j + 1).Coprime 13 then lower.getD (k * exponent (j + 1) % 12) 0 else 0) /
        (j + 1 : ℕ)
    rw [List.sum_toFinset _ List.nodup_range]
    interval_cases k <;> decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using
    re_harmonic_head_ge_of_root_table χ 2 (by decide) ζ hζ exponent hexponent
      (fun j => lower.getD j 0) hlower (49 / 100) hcheck

open Filter in
open scoped Topology in
/-- LEAF. Class MEDIUM. P0014 page 36, display 4.18.
The bound on the finite logarithmic sum passes to the derivative at one
along the complete period cutoffs. -/
theorem L_deriv_one_le_three_quarters_mul_partials {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {M : ℝ}
    (hM : ∀ n : ℕ, ‖∑ j ∈ range n, χ ((j + 1 : ℕ) : ZMod q)‖ ≤ M) :
    ‖deriv (DirichletCharacter.LFunction χ) 1‖ ≤ (3 / 4 : ℝ) * M := by
  let P (k : ℕ) (s : ℂ) := ∑ j ∈ range (q * k),
    χ ((j + 1 : ℕ) : ZMod q) * ((j + 1 : ℕ) : ℂ) ^ (-s)
  have hm (n : ℕ) : ‖∑ j ∈ Icc 1 n, χ (j : ZMod q)‖ ≤ M := by
    simpa only [Residue123.sum_Icc_eq_psum, Nat.add_comm 1] using hM n
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have htop : Tendsto (fun k : ℕ => ((q * k : ℕ) : ℝ) + 1) atTop atTop := by
    simp only [Nat.cast_mul]
    exact tendsto_atTop_add_const_right _ _
      ((tendsto_const_mul_atTop_of_pos hq).mpr tendsto_natCast_atTop_atTop)
  have herr : Tendsto (fun k : ℕ => 6 * M / √(((q * k : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp htop)
  have hder : Tendsto (fun k => deriv (P k) 1) atTop
      (𝓝 (deriv (DirichletCharacter.LFunction χ) 1)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ herr
    intro k
    rw [norm_sub_rev]
    exact L_deriv_one_period_approx χ hχ hm (q * k) (dvd_mul_right q k)
  apply le_of_tendsto hder.norm
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with k hk
  change ‖deriv (fun s : ℂ => ∑ j ∈ range (q * k),
    χ ((j + 1 : ℕ) : ZMod q) * ((j + 1 : ℕ) : ℂ) ^ (-s)) 1‖ ≤ _
  rw [deriv_period_polynomial, norm_neg]
  have hcut : 3 ≤ q * k := hk.trans (by simpa using Nat.mul_le_mul_right k (NeZero.pos q))
  exact norm_log_weighted_sum_le _ hM (q * k) hcut

/-- LEAF. Class EASY. P0014 pages 36 and 37, display 4.18 and the bound before display 4.23.
A complete harmonic sum and the half totient bound for partial sums certify the residue
when the sharper derivative budget fits. -/
theorem residue_bound_of_sharp_period_check {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hq : 12 ≤ q)
    (N : ℕ) (hN : q ∣ N)
    (hbudget : (3 / 4 : ℝ) * (q.totient / 2) ≤ 20 *
      ((∑ j ∈ range N, χ ((j + 1 : ℕ) : ZMod q) / ((j + 1 : ℕ) : ℂ)).re -
        (q.totient / 2) / (N + 1))) :
    ‖((log (2 * π / q) + eulerMascheroniConstant : ℝ) : ℂ) -
      deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1‖ ≤
      3 * log q + 15.289 := by
  have hm (n : ℕ) : ‖∑ j ∈ range n, χ ((j + 1 : ℕ) : ZMod q)‖ ≤ (q.totient : ℝ) / 2 := by
    simpa only [Nat.add_comm 1] using norm_partial_sum_le_half_totient χ hχ n
  have hIcc (n : ℕ) : ‖∑ j ∈ Icc 1 n, χ (j : ZMod q)‖ ≤ (q.totient : ℝ) / 2 := by
    simpa only [Residue123.sum_Icc_eq_psum, Nat.add_comm 1] using hm n
  let H := ∑ j ∈ range N, χ ((j + 1 : ℕ) : ZMod q) / ((j + 1 : ℕ) : ℂ)
  let L := DirichletCharacter.LFunction χ
  have hv := L_one_period_approx χ hχ hIcc N hN
  change ‖L 1 - H‖ ≤ (q.totient / 2) / (N + 1) at hv
  have hre : H.re - (q.totient / 2) / (N + 1) ≤ (L 1).re := by
    have hr := Complex.re_le_norm (H - L 1)
    rw [Complex.sub_re, norm_sub_rev] at hr
    linarith only [hr, hv]
  have hn : L 1 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp)
  have hd := L_deriv_one_le_three_quarters_mul_partials χ hχ hm
  have hquot : ‖deriv L 1 / L 1‖ ≤ 20 := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hn)]
    change (3 / 4 : ℝ) * (q.totient / 2) ≤ 20 * (H.re - (q.totient / 2) / (N + 1)) at hbudget
    linarith only [hd, hbudget, hre, Complex.re_le_norm (L 1)]
  have hq12 : (12 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog := log_le_log (by norm_num : (0 : ℝ) < 12) hq12
  have h12 : log (12 : ℝ) = log 3 + 2 * log 2 := by
    rw [show (12 : ℝ) = 3 * 2 ^ 2 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  rw [h12] at hlog
  exact Decomp510a.residue_bound_of_log_derivative q (by omega) _
    (by linarith only [hquot, hlog, log_three_gt_d9, log_two_gt_d9])

/-- LEAF. Class EASY. P0014 pages 36 and 37, display 4.18 and the bound before display 4.23.
Two harmonic periods and the derivative bound certify every primitive character
of conductor thirteen. -/
theorem residue_log_derivative_bound_mod_thirteen (χ : DirichletCharacter ℂ 13)
    (hχ : χ.IsPrimitive) :
    ‖((log (2 * π / 13) + eulerMascheroniConstant : ℝ) : ℂ) -
      deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1‖ ≤
      3 * log 13 + 15.289 := by
  apply residue_bound_of_sharp_period_check χ
    (Residue123.ne_one_of_isPrimitive χ hχ (by decide)) (by decide) 26 (by decide)
  have h := re_harmonic_sum_two_periods_mod_thirteen χ
  norm_num only [show Nat.totient 13 = 12 by decide, Nat.cast_ofNat]
  linarith only [h]

/-- LEAF. Class EASY. P0014 page 36, display 4.18.
The first complete harmonic period modulo fifteen has real part at least one half. -/
theorem re_harmonic_period_mod_fifteen (χ : DirichletCharacter ℂ 15) :
    (1 / 2 : ℝ) ≤
      (∑ n ∈ range 15, χ ((n + 1 : ℕ) : ZMod 15) / ((n + 1 : ℕ) : ℂ)).re := by
  let a := χ (2 : ZMod 15)
  let b := χ (11 : ZMod 15)
  have heval (i j n : ℕ)
      (h : (2 : ZMod 15) ^ i * (11 : ZMod 15) ^ j = (n : ZMod 15)) :
      χ (n : ZMod 15) = a ^ i * b ^ j := by
    rw [← h, map_mul, map_pow, map_pow]
  have ha : a ^ 4 = 1 := by
    dsimp [a]
    rw [← map_pow, show (2 : ZMod 15) ^ 4 = 1 by decide, map_one]
  have hb : b ^ 2 = 1 := by
    dsimp [b]
    rw [← map_pow, show (11 : ZMod 15) ^ 2 = 1 by decide, map_one]
  have hc1 : χ (1 : ZMod 15) = a ^ 0 * b ^ 0 := heval 0 0 1 (by decide)
  have hc2 : χ (2 : ZMod 15) = a ^ 1 * b ^ 0 := heval 1 0 2 (by decide)
  have hc3 : χ (3 : ZMod 15) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 3 15).mp (by decide))
  have hc4 : χ (4 : ZMod 15) = a ^ 2 * b ^ 0 := heval 2 0 4 (by decide)
  have hc5 : χ (5 : ZMod 15) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 5 15).mp (by decide))
  have hc6 : χ (6 : ZMod 15) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 6 15).mp (by decide))
  have hc7 : χ (7 : ZMod 15) = a ^ 1 * b ^ 1 := heval 1 1 7 (by decide)
  have hc8 : χ (8 : ZMod 15) = a ^ 3 * b ^ 0 := heval 3 0 8 (by decide)
  have hc9 : χ (9 : ZMod 15) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 9 15).mp (by decide))
  have hc10 : χ (10 : ZMod 15) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 10 15).mp (by decide))
  have hc11 : χ (11 : ZMod 15) = a ^ 0 * b ^ 1 := heval 0 1 11 (by decide)
  have hc12 : χ (12 : ZMod 15) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 12 15).mp (by decide))
  have hc13 : χ (13 : ZMod 15) = a ^ 3 * b ^ 1 := heval 3 1 13 (by decide)
  have hc14 : χ (14 : ZMod 15) = a ^ 2 * b ^ 1 := heval 2 1 14 (by decide)
  have hc15 : χ (15 : ZMod 15) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 15 15).mp (by decide))
  have hi3 : Complex.I ^ 3 = -Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, Complex.I_sq, neg_one_mul]
  obtain ⟨k, hk, he⟩ := Complex.isPrimitiveRoot_I.eq_pow_of_pow_eq_one ha
  rcases sq_eq_one_iff.mp hb with hb | hb <;> interval_cases k <;>
    norm_num [Finset.sum_range_succ, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10,
      hc11, hc12, hc13, hc14, hc15, ← he, hb, hi3, neg_pow, Complex.I_sq, Complex.div_re]

/-- LEAF. Class EASY. P0014 page 36, display 4.18.
The first complete harmonic period modulo sixteen has real part at least one half. -/
theorem re_harmonic_period_mod_sixteen (χ : DirichletCharacter ℂ 16) :
    (1 / 2 : ℝ) ≤
      (∑ n ∈ range 16, χ ((n + 1 : ℕ) : ZMod 16) / ((n + 1 : ℕ) : ℂ)).re := by
  let a := χ (3 : ZMod 16)
  let b := χ (15 : ZMod 16)
  have heval (i j n : ℕ)
      (h : (3 : ZMod 16) ^ i * (15 : ZMod 16) ^ j = (n : ZMod 16)) :
      χ (n : ZMod 16) = a ^ i * b ^ j := by
    rw [← h, map_mul, map_pow, map_pow]
  have ha : a ^ 4 = 1 := by
    dsimp [a]
    rw [← map_pow, show (3 : ZMod 16) ^ 4 = 1 by decide, map_one]
  have hb : b ^ 2 = 1 := by
    dsimp [b]
    rw [← map_pow, show (15 : ZMod 16) ^ 2 = 1 by decide, map_one]
  have hc1 : χ (1 : ZMod 16) = a ^ 0 * b ^ 0 := heval 0 0 1 (by decide)
  have hc2 : χ (2 : ZMod 16) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 2 16).mp (by decide))
  have hc3 : χ (3 : ZMod 16) = a ^ 1 * b ^ 0 := heval 1 0 3 (by decide)
  have hc4 : χ (4 : ZMod 16) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 4 16).mp (by decide))
  have hc5 : χ (5 : ZMod 16) = a ^ 3 * b ^ 1 := heval 3 1 5 (by decide)
  have hc6 : χ (6 : ZMod 16) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 6 16).mp (by decide))
  have hc7 : χ (7 : ZMod 16) = a ^ 2 * b ^ 1 := heval 2 1 7 (by decide)
  have hc8 : χ (8 : ZMod 16) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 8 16).mp (by decide))
  have hc9 : χ (9 : ZMod 16) = a ^ 2 * b ^ 0 := heval 2 0 9 (by decide)
  have hc10 : χ (10 : ZMod 16) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 10 16).mp (by decide))
  have hc11 : χ (11 : ZMod 16) = a ^ 3 * b ^ 0 := heval 3 0 11 (by decide)
  have hc12 : χ (12 : ZMod 16) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 12 16).mp (by decide))
  have hc13 : χ (13 : ZMod 16) = a ^ 1 * b ^ 1 := heval 1 1 13 (by decide)
  have hc14 : χ (14 : ZMod 16) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 14 16).mp (by decide))
  have hc15 : χ (15 : ZMod 16) = a ^ 0 * b ^ 1 := heval 0 1 15 (by decide)
  have hc16 : χ (16 : ZMod 16) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 16 16).mp (by decide))
  have hi3 : Complex.I ^ 3 = -Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, Complex.I_sq, neg_one_mul]
  obtain ⟨k, hk, he⟩ := Complex.isPrimitiveRoot_I.eq_pow_of_pow_eq_one ha
  rcases sq_eq_one_iff.mp hb with hb | hb <;> interval_cases k <;>
    norm_num [Finset.sum_range_succ, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10,
      hc11, hc12, hc13, hc14, hc15, hc16, ← he, hb, hi3, neg_pow, Complex.I_sq, Complex.div_re]

/-- LEAF. Class MEDIUM. P0014 page 36, display 4.18.
Fifteen complete harmonic periods modulo seventeen give a real part of at least one third.
The rational check encloses the real parts of sixteenth roots of unity. -/
theorem re_harmonic_sum_fifteen_periods_mod_seventeen (χ : DirichletCharacter ℂ 17) :
    (1 / 3 : ℝ) ≤
      (∑ n ∈ range 255, χ ((n + 1 : ℕ) : ZMod 17) / ((n + 1 : ℕ) : ℂ)).re := by
  let ζ := Complex.exp (2 * (π : ℂ) * Complex.I / 16)
  have hζ : IsPrimitiveRoot ζ 16 := Complex.isPrimitiveRoot_exp 16 (by decide)
  have hcos (n : ℕ) : (ζ ^ n).re = cos ((n : ℝ) * (π / 8)) := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    rw [show (n : ℂ) * (2 * (π : ℂ) * Complex.I / 16) =
      (((n : ℝ) * (π / 8) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.exp_ofReal_mul_I_re _
  have hs2 : (√(2 : ℝ))^2 = 2 := sq_sqrt (by norm_num)
  have hs2lo : (1414/1000 : ℝ) ≤ √2 :=
    (le_of_sq_le_sq (by nlinarith only [hs2]) (sqrt_nonneg _))
  have hs2hi : √2 ≤ (1415/1000 : ℝ) :=
    (le_of_sq_le_sq (by nlinarith only [hs2]) (by norm_num))
  have ha : (923/1000 : ℝ) ≤ cos (π/8) ∧ cos (π/8) ≤ 924/1000 := by
    rw [cos_pi_div_eight]
    have hs : (√(2 + √(2 : ℝ)))^2 = 2 + √2 := sq_sqrt (by positivity)
    have hl : (1846/1000 : ℝ) ≤ √(2 + √2) :=
      le_of_sq_le_sq (by nlinarith only [hs, hs2lo]) (sqrt_nonneg _)
    have hu : √(2 + √2) ≤ (1848/1000 : ℝ) :=
      le_of_sq_le_sq (by nlinarith only [hs, hs2hi]) (by norm_num)
    constructor <;> linarith only [hl, hu]
  have hb : (382/1000 : ℝ) ≤ sin (π/8) ∧ sin (π/8) ≤ 383/1000 := by
    rw [sin_pi_div_eight]
    have hs : (√(2 - √(2 : ℝ)))^2 = 2 - √2 := sq_sqrt (by linarith only [hs2hi])
    have hl : (764/1000 : ℝ) ≤ √(2 - √2) :=
      le_of_sq_le_sq (by nlinarith only [hs, hs2hi]) (sqrt_nonneg _)
    have hu : √(2 - √2) ≤ (766/1000 : ℝ) :=
      le_of_sq_le_sq (by nlinarith only [hs, hs2lo]) (by norm_num)
    constructor <;> linarith only [hl, hu]
  have hr : (707/1000 : ℝ) ≤ cos (π/4) ∧ cos (π/4) ≤ 708/1000 := by
    rw [cos_pi_div_four]
    constructor <;> linarith only [hs2lo, hs2hi]
  let lower : List ℚ :=
    [1, 923/1000, 707/1000, 382/1000, 0, -383/1000, -708/1000, -924/1000,
     -1, -924/1000, -708/1000, -383/1000, 0, 382/1000, 707/1000, 923/1000]
  have hlower (n : ℕ) : ((lower.getD (n % 16) 0 : ℚ) : ℝ) ≤ (ζ ^ n).re := by
    have hpow : ζ ^ (n % 16) = ζ ^ n := by
      nth_rw 2 [← Nat.mod_add_div n 16]
      rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
    rw [← hpow, hcos]
    have hj := Nat.mod_lt n (by decide : 0 < 16)
    generalize n % 16 = j at hj ⊢
    interval_cases j <;> norm_num [lower]
    · simpa only [cos_pi_div_eight] using ha.1
    · rw [show 2 * (π / 8) = π / 4 by ring]
      exact_mod_cast hr.1
    · rw [show 3 * (π / 8) = π / 2 - π / 8 by ring, cos_pi_div_two_sub]
      linarith only [hb.1]
    · rw [show 4 * (π / 8) = π / 2 by ring, cos_pi_div_two]
    · rw [show 5 * (π / 8) = π - (π / 2 - π / 8) by ring, cos_pi_sub, cos_pi_div_two_sub]
      linarith only [hb.2]
    · rw [show 6 * (π / 8) = π - π / 4 by ring, cos_pi_sub]
      linarith only [hr.2]
    · rw [show 7 * (π / 8) = π - π / 8 by ring, cos_pi_sub]
      linarith only [ha.2]
    · rw [show 8 * (π / 8) = π by ring, cos_pi]
    · rw [show 9 * (π / 8) = π / 8 + π by ring, cos_add_pi]
      linarith only [ha.2]
    · rw [show 10 * (π / 8) = π / 4 + π by ring, cos_add_pi]
      linarith only [hr.2]
    · rw [show 11 * (π / 8) = π / 2 - π / 8 + π by ring, cos_add_pi, cos_pi_div_two_sub]
      linarith only [hb.2]
    · rw [show 12 * (π / 8) = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero]
    · rw [show 13 * (π / 8) = 2 * π - (π / 2 - π / 8) by ring, cos_two_pi_sub, cos_pi_div_two_sub]
      linarith only [hb.1]
    · rw [show 14 * (π / 8) = 2 * π - π / 4 by ring, cos_two_pi_sub]
      linarith only [hr.1]
    · rw [show 15 * (π / 8) = 2 * π - π / 8 by ring, cos_two_pi_sub]
      linarith only [ha.1]
  let logTable : List ℕ := [0, 0, 14, 1, 12, 5, 15, 11, 10, 2, 3, 7, 13, 4, 9, 6, 8]
  let bound (k n : ℕ) : ℚ :=
    if n % 17 = 0 then 0 else lower.getD ((k * logTable.getD (n % 17) 0) % 16) 0
  have hlist (f : ℕ → ℚ) (N : ℕ) :
      (∑ j ∈ range N, f j) = ((List.range N).map f).sum := by
    induction N with
    | zero => simp
    | succ N ih => simp [Finset.sum_range_succ, List.range_succ, ih]
  have hsum (k : ℕ) (hk : k < 16) :
      (1 / 3 : ℚ) ≤ ∑ j ∈ range 255, bound k (j + 1) / (j + 1 : ℕ) := by
    rw [hlist]
    interval_cases k <;> decide +kernel
  have hgen : χ (3 : ZMod 17)^16 = 1 := by
    rw [← map_pow, show (3 : ZMod 17)^16 = 1 by decide, map_one]
  obtain ⟨k, hk, hχ⟩ := hζ.eq_pow_of_pow_eq_one hgen
  have hterm (n : ℕ) : ((bound k n : ℚ) : ℝ) ≤ (χ (n : ZMod 17)).re := by
    by_cases hn : n % 17 = 0
    · have h0 : χ (0 : ZMod 17) = 0 :=
        χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 0 17).mp (by decide))
      rw [← ZMod.natCast_mod n 17, hn, Nat.cast_zero, h0]
      simp [bound, hn]
    · have hexp : (3 : ZMod 17) ^ logTable.getD (n % 17) 0 = (n : ZMod 17) := by
        rw [← ZMod.natCast_mod n 17]
        have hm := Nat.mod_lt n (by decide : 0 < 17)
        generalize n % 17 = j at hm hn ⊢
        interval_cases j <;> first | contradiction | decide
      rw [← hexp, map_pow, ← hχ, ← pow_mul]
      simpa only [bound, ite_eq_right hn] using hlower (k * logTable.getD (n % 17) 0)
  have hl : (1 / 3 : ℝ) ≤ ∑ j ∈ range 255, (bound k (j + 1) : ℝ) / (j + 1 : ℕ) := by
    have hcast := (Rat.cast_le (K := ℝ)).mpr (hsum k hk)
    push_cast at hcast
    simpa only [Nat.cast_add, Nat.cast_one] using hcast
  apply hl.trans
  rw [Complex.re_sum]
  apply sum_le_sum
  intro j _
  rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]
  exact div_le_div_of_nonneg_right (hterm (j + 1)) (by positivity)

/-- LEAF. Class EASY. P0014 pages 36 and 37, display 4.18 and the bound before display 4.23.
The harmonic certificates at fifteen, sixteen and seventeen fit the residue budget. -/
theorem residue_log_derivative_bound_fifteen_to_seventeen {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hlo : 15 ≤ q) (hhi : q ≤ 17) :
    ‖((log (2 * π / q) + eulerMascheroniConstant : ℝ) : ℂ) -
      deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1‖ ≤
      3 * log q + 15.289 := by
  have hn := Residue123.ne_one_of_isPrimitive χ hχ (by omega)
  have hcases : q = 15 ∨ q = 16 ∨ q = 17 := by omega
  rcases hcases with h | h | h <;> subst q
  · apply residue_bound_of_sharp_period_check χ hn (by decide) 15 (by decide)
    have h := re_harmonic_period_mod_fifteen χ
    norm_num only [show Nat.totient 15 = 8 by decide, Nat.cast_ofNat]
    linarith only [h]
  · apply residue_bound_of_sharp_period_check χ hn (by decide) 16 (by decide)
    have h := re_harmonic_period_mod_sixteen χ
    norm_num only [show Nat.totient 16 = 8 by decide, Nat.cast_ofNat]
    linarith only [h]
  · apply residue_bound_of_sharp_period_check χ hn (by decide) 255 (by decide)
    have h := re_harmonic_sum_fifteen_periods_mod_seventeen χ
    norm_num only [show Nat.totient 17 = 16 by decide, Nat.cast_ofNat]
    linarith only [h]

open Filter in
/-- LEAF. Class EASY. P0014 page 37, the bound before display 4.23.
A positive constant times the squared logarithm of a scaled conductor
eventually exceeds the printed linear logarithm budget. -/
theorem quadratic_log_envelope_exceeds_residue_budget {K c : ℝ}
    (hK : 0 < K) (hc : 1 ≤ c) :
    ∀ᶠ q : ℕ in atTop, 3 * log (q : ℝ) + 15.289 < K * log (c * q) ^ 2 := by
  have hlog : Tendsto (fun q : ℕ => log (q : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_atTop.1 hlog) (max 16 (4 / K)),
    eventually_ge_atTop (1 : ℕ)] with q hlarge hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have h16 : 16 ≤ log (q : ℝ) := (le_max_left _ _).trans hlarge
  have h4 : 4 ≤ K * log (q : ℝ) := by
    have h := (le_max_right (16 : ℝ) (4 / K)).trans hlarge
    simpa only [mul_comm (log (q : ℝ)) K] using (div_le_iff₀ hK).mp h
  have hmono : log (q : ℝ) ≤ log (c * q) :=
    log_le_log hq0 (le_mul_of_one_le_left hq0.le hc)
  calc
    3 * log (q : ℝ) + 15.289 < 4 * log (q : ℝ) := by linarith only [h16]
    _ ≤ K * log (q : ℝ) ^ 2 := by
      calc
        _ ≤ (K * log (q : ℝ)) * log (q : ℝ) :=
          mul_le_mul_of_nonneg_right h4 (by linarith only [h16])
        _ = _ := by ring
    _ ≤ K * log (c * q) ^ 2 := by gcongr

/-- LEAF. Class MEDIUM. P0014 page 36, display 4.18.
Eight complete harmonic periods modulo nineteen give a certified real lower bound. -/
theorem re_harmonic_sum_eight_periods_mod_nineteen (χ : DirichletCharacter ℂ 19) :
    (399 / 1000 : ℝ) ≤
      (∑ n ∈ range 152, χ ((n + 1 : ℕ) : ZMod 19) / ((n + 1 : ℕ) : ℂ)).re := by
  let ζ := Complex.exp (2 * (π : ℂ) * Complex.I / 18)
  have hζ : IsPrimitiveRoot ζ 18 := Complex.isPrimitiveRoot_exp 18 (by decide)
  let lower : List ℚ :=
    [999/1000, 939/1000, 765/1000, 499/1000, 173/1000, -174/1000, -501/1000, -767/1000, -940/1000,
     -1001/1000, -940/1000, -767/1000, -501/1000, -174/1000, 173/1000, 499/1000, 765/1000, 939/1000]
  have hlower (j : ℕ) (hj : j < 18) : (lower.getD j 0 : ℝ) ≤ (ζ ^ j).re := by
    apply re_exp_root_pow_ge_of_rational_check 18 j (by decide) hj
    interval_cases j <;> norm_num [lower, Nat.min_def]
  let logs : List ℕ := [0, 0, 1, 13, 2, 16, 14, 6, 3, 8, 17, 12, 15, 5, 7, 11, 4, 10, 9]
  let exponent (r : ℕ) := logs.getD (r % 19) 0
  have hexponent (r : ℕ) (hr : r.Coprime 19) : (2 : ZMod 19) ^ exponent r = r := by
    have hr' : r % 19 ≠ 0 := fun h =>
      (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 19)).mp hr.symm
        (Nat.dvd_of_mod_eq_zero h)
    dsimp only [exponent]
    rw [← ZMod.natCast_mod r 19]
    have hm := Nat.mod_lt r (by decide : 0 < 19)
    generalize r % 19 = j at hm hr' ⊢
    interval_cases j <;> first | contradiction | decide
  have hcheck (k : ℕ) (hk : k < 18) :
      (399 / 1000 : ℚ) ≤ ∑ j ∈ range 152,
        (if (j + 1).Coprime 19 then lower.getD (k * exponent (j + 1) % 18) 0 else 0) /
          (j + 1 : ℕ) := by
    rw [← Multiset.toFinset_range]
    change (399 / 1000 : ℚ) ≤ ∑ j ∈ (List.range 152).toFinset,
      (if (j + 1).Coprime 19 then lower.getD (k * exponent (j + 1) % 18) 0 else 0) /
        (j + 1 : ℕ)
    rw [List.sum_toFinset _ List.nodup_range]
    interval_cases k <;> decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using
    re_harmonic_head_ge_of_root_table χ 2 (by decide) ζ hζ exponent hexponent
      (fun j => lower.getD j 0) hlower (399 / 1000) hcheck

/-- LEAF. Class EASY. P0014 page 36, display 4.18.
The first complete harmonic period modulo twenty has real part at least one half. -/
theorem re_harmonic_period_mod_twenty (χ : DirichletCharacter ℂ 20) :
    (1 / 2 : ℝ) ≤
      (∑ n ∈ range 20, χ ((n + 1 : ℕ) : ZMod 20) / ((n + 1 : ℕ) : ℂ)).re := by
  let a := χ (3 : ZMod 20)
  let b := χ (19 : ZMod 20)
  have heval (i j n : ℕ)
      (h : (3 : ZMod 20) ^ i * (19 : ZMod 20) ^ j = (n : ZMod 20)) :
      χ (n : ZMod 20) = a ^ i * b ^ j := by
    rw [← h, map_mul, map_pow, map_pow]
  have ha : a ^ 4 = 1 := by
    dsimp [a]
    rw [← map_pow, show (3 : ZMod 20) ^ 4 = 1 by decide, map_one]
  have hb : b ^ 2 = 1 := by
    dsimp [b]
    rw [← map_pow, show (19 : ZMod 20) ^ 2 = 1 by decide, map_one]
  have hc1 : χ (1 : ZMod 20) = a ^ 0 * b ^ 0 :=
    heval 0 0 1 (by decide)
  have hc2 : χ (2 : ZMod 20) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 2 20).mp (by decide))
  have hc3 : χ (3 : ZMod 20) = a ^ 1 * b ^ 0 :=
    heval 1 0 3 (by decide)
  have hc4 : χ (4 : ZMod 20) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 4 20).mp (by decide))
  have hc5 : χ (5 : ZMod 20) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 5 20).mp (by decide))
  have hc6 : χ (6 : ZMod 20) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 6 20).mp (by decide))
  have hc7 : χ (7 : ZMod 20) = a ^ 3 * b ^ 0 :=
    heval 3 0 7 (by decide)
  have hc8 : χ (8 : ZMod 20) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 8 20).mp (by decide))
  have hc9 : χ (9 : ZMod 20) = a ^ 2 * b ^ 0 :=
    heval 2 0 9 (by decide)
  have hc10 : χ (10 : ZMod 20) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 10 20).mp (by decide))
  have hc11 : χ (11 : ZMod 20) = a ^ 2 * b ^ 1 :=
    heval 2 1 11 (by decide)
  have hc12 : χ (12 : ZMod 20) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 12 20).mp (by decide))
  have hc13 : χ (13 : ZMod 20) = a ^ 3 * b ^ 1 :=
    heval 3 1 13 (by decide)
  have hc14 : χ (14 : ZMod 20) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 14 20).mp (by decide))
  have hc15 : χ (15 : ZMod 20) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 15 20).mp (by decide))
  have hc16 : χ (16 : ZMod 20) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 16 20).mp (by decide))
  have hc17 : χ (17 : ZMod 20) = a ^ 1 * b ^ 1 :=
    heval 1 1 17 (by decide)
  have hc18 : χ (18 : ZMod 20) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 18 20).mp (by decide))
  have hc19 : χ (19 : ZMod 20) = a ^ 0 * b ^ 1 :=
    heval 0 1 19 (by decide)
  have hc20 : χ (20 : ZMod 20) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 20 20).mp (by decide))
  have hi3 : Complex.I ^ 3 = -Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, Complex.I_sq, neg_one_mul]
  obtain ⟨k, hk, he⟩ := Complex.isPrimitiveRoot_I.eq_pow_of_pow_eq_one ha
  rcases sq_eq_one_iff.mp hb with hb | hb <;> interval_cases k <;>
    norm_num [Finset.sum_range_succ, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8,
      hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16,
      hc17, hc18, hc19, hc20, ← he, hb, hi3, neg_pow, Complex.I_sq, Complex.div_re]

/-- LEAF. Class EASY. P0014 page 36, display 4.18.
The first complete harmonic period modulo twenty one has real part at least one half. -/
theorem re_harmonic_period_mod_twenty_one (χ : DirichletCharacter ℂ 21) :
    (1 / 2 : ℝ) ≤
      (∑ n ∈ range 21, χ ((n + 1 : ℕ) : ZMod 21) / ((n + 1 : ℕ) : ℂ)).re := by
  let a := χ (2 : ZMod 21)
  let b := χ (20 : ZMod 21)
  have heval (i j n : ℕ)
      (h : (2 : ZMod 21) ^ i * (20 : ZMod 21) ^ j = (n : ZMod 21)) :
      χ (n : ZMod 21) = a ^ i * b ^ j := by
    rw [← h, map_mul, map_pow, map_pow]
  have ha : a ^ 6 = 1 := by
    dsimp [a]
    rw [← map_pow, show (2 : ZMod 21) ^ 6 = 1 by decide, map_one]
  have hb : b ^ 2 = 1 := by
    dsimp [b]
    rw [← map_pow, show (20 : ZMod 21) ^ 2 = 1 by decide, map_one]
  have hc1 : χ (1 : ZMod 21) = a ^ 0 * b ^ 0 :=
    heval 0 0 1 (by decide)
  have hc2 : χ (2 : ZMod 21) = a ^ 1 * b ^ 0 :=
    heval 1 0 2 (by decide)
  have hc3 : χ (3 : ZMod 21) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 3 21).mp (by decide))
  have hc4 : χ (4 : ZMod 21) = a ^ 2 * b ^ 0 :=
    heval 2 0 4 (by decide)
  have hc5 : χ (5 : ZMod 21) = a ^ 4 * b ^ 1 :=
    heval 4 1 5 (by decide)
  have hc6 : χ (6 : ZMod 21) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 6 21).mp (by decide))
  have hc7 : χ (7 : ZMod 21) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 7 21).mp (by decide))
  have hc8 : χ (8 : ZMod 21) = a ^ 3 * b ^ 0 :=
    heval 3 0 8 (by decide)
  have hc9 : χ (9 : ZMod 21) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 9 21).mp (by decide))
  have hc10 : χ (10 : ZMod 21) = a ^ 5 * b ^ 1 :=
    heval 5 1 10 (by decide)
  have hc11 : χ (11 : ZMod 21) = a ^ 5 * b ^ 0 :=
    heval 5 0 11 (by decide)
  have hc12 : χ (12 : ZMod 21) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 12 21).mp (by decide))
  have hc13 : χ (13 : ZMod 21) = a ^ 3 * b ^ 1 :=
    heval 3 1 13 (by decide)
  have hc14 : χ (14 : ZMod 21) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 14 21).mp (by decide))
  have hc15 : χ (15 : ZMod 21) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 15 21).mp (by decide))
  have hc16 : χ (16 : ZMod 21) = a ^ 4 * b ^ 0 :=
    heval 4 0 16 (by decide)
  have hc17 : χ (17 : ZMod 21) = a ^ 2 * b ^ 1 :=
    heval 2 1 17 (by decide)
  have hc18 : χ (18 : ZMod 21) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 18 21).mp (by decide))
  have hc19 : χ (19 : ZMod 21) = a ^ 1 * b ^ 1 :=
    heval 1 1 19 (by decide)
  have hc20 : χ (20 : ZMod 21) = a ^ 0 * b ^ 1 :=
    heval 0 1 20 (by decide)
  have hc21 : χ (21 : ZMod 21) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 21 21).mp (by decide))
  let ζ := Complex.exp (2 * (π : ℂ) * Complex.I / 6)
  have hζ : IsPrimitiveRoot ζ 6 := Complex.isPrimitiveRoot_exp 6 (by decide)
  have hcos (n : ℕ) : (ζ ^ n).re = cos ((n : ℝ) * (π / 3)) := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    rw [show (n : ℂ) * (2 * (π : ℂ) * Complex.I / 6) =
      (((n : ℝ) * (π / 3) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.exp_ofReal_mul_I_re _
  let rootRe : List ℝ := [1, 1/2, -1/2, -1, -1/2, 1/2]
  have hre (n : ℕ) : (ζ ^ n).re = rootRe.getD (n % 6) 0 := by
    have hp : ζ ^ (n % 6) = ζ ^ n := by rw [hζ.eq_orderOf, pow_mod_orderOf]
    rw [← hp, hcos]
    have h := Nat.mod_lt n (by decide : 0 < 6)
    generalize n % 6 = j at h ⊢
    interval_cases j <;> norm_num [rootRe]
    · rw [show 2 * (π / 3) = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
    · rw [show 3 * (π / 3) = π by ring, cos_pi]
    · rw [show 4 * (π / 3) = π / 3 + π by ring, cos_add_pi, cos_pi_div_three]
    · rw [show 5 * (π / 3) = 2 * π - π / 3 by ring, cos_two_pi_sub, cos_pi_div_three]
  have hre1 : ζ.re = 1 / 2 := by simpa [rootRe] using hre 1
  obtain ⟨k, hk, he⟩ := hζ.eq_pow_of_pow_eq_one ha
  rcases sq_eq_one_iff.mp hb with hb | hb <;> interval_cases k <;>
    norm_num [Finset.sum_range_succ, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8,
      hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16,
      hc17, hc18, hc19, hc20, hc21, ← he, hb, ← pow_mul, Complex.div_re, hre, hre1, rootRe]

/-- LEAF. Class MEDIUM. P0014 page 36, display 4.18.
Eight complete harmonic periods modulo twenty three give a certified real lower bound. -/
theorem re_harmonic_sum_eight_periods_mod_twenty_three (χ : DirichletCharacter ℂ 23) :
    (1 / 2 : ℝ) ≤
      (∑ n ∈ range 184, χ ((n + 1 : ℕ) : ZMod 23) / ((n + 1 : ℕ) : ℂ)).re := by
  let ζ := Complex.exp (2 * (π : ℂ) * Complex.I / 22)
  have hζ : IsPrimitiveRoot ζ 22 := Complex.isPrimitiveRoot_exp 22 (by decide)
  let lower : List ℚ :=
    [999/1000, 959/1000, 840/1000, 654/1000, 415/1000, 142/1000, -143/1000, -416/1000, -656/1000,
     -842/1000, -960/1000, -1001/1000, -960/1000, -842/1000, -656/1000, -416/1000, -143/1000, 142/1000, 415/1000, 654/1000, 840/1000, 959/1000]
  have hlower (j : ℕ) (hj : j < 22) : (lower.getD j 0 : ℝ) ≤ (ζ ^ j).re := by
    apply re_exp_root_pow_ge_of_rational_check 22 j (by decide) hj
    interval_cases j <;> norm_num [lower, Nat.min_def]
  let logs : List ℕ := [0, 0, 2, 16, 4, 1, 18, 19, 6, 10, 3, 9, 20, 14, 21, 17, 8, 7, 12, 15, 5, 13, 11]
  let exponent (r : ℕ) := logs.getD (r % 23) 0
  have hexponent (r : ℕ) (hr : r.Coprime 23) : (5 : ZMod 23) ^ exponent r = r := by
    have hr' : r % 23 ≠ 0 := fun h =>
      (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 23)).mp hr.symm
        (Nat.dvd_of_mod_eq_zero h)
    dsimp only [exponent]
    rw [← ZMod.natCast_mod r 23]
    have hm := Nat.mod_lt r (by decide : 0 < 23)
    generalize r % 23 = j at hm hr' ⊢
    interval_cases j <;> first | contradiction | decide
  have hcheck (k : ℕ) (hk : k < 22) :
      (1 / 2 : ℚ) ≤ ∑ j ∈ range 184,
        (if (j + 1).Coprime 23 then lower.getD (k * exponent (j + 1) % 22) 0 else 0) /
          (j + 1 : ℕ) := by
    rw [← Multiset.toFinset_range]
    change (1 / 2 : ℚ) ≤ ∑ j ∈ (List.range 184).toFinset,
      (if (j + 1).Coprime 23 then lower.getD (k * exponent (j + 1) % 22) 0 else 0) /
        (j + 1 : ℕ)
    rw [List.sum_toFinset _ List.nodup_range]
    interval_cases k <;> decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using
    re_harmonic_head_ge_of_root_table χ 5 (by decide) ζ hζ exponent hexponent
      (fun j => lower.getD j 0) hlower (1 / 2) hcheck

/-- LEAF. Class EASY. P0014 page 36, display 4.18.
The first complete harmonic period modulo twenty four has real part at least one half. -/
theorem re_harmonic_period_mod_twenty_four (χ : DirichletCharacter ℂ 24) :
    (1 / 2 : ℝ) ≤
      (∑ n ∈ range 24, χ ((n + 1 : ℕ) : ZMod 24) / ((n + 1 : ℕ) : ℂ)).re := by
  let a := χ (5 : ZMod 24)
  let b := χ (7 : ZMod 24)
  let c := χ (23 : ZMod 24)
  have heval (i j l n : ℕ)
      (h : (5 : ZMod 24) ^ i * (7 : ZMod 24) ^ j * (23 : ZMod 24) ^ l = (n : ZMod 24)) :
      χ (n : ZMod 24) = a ^ i * b ^ j * c ^ l := by
    simp only [← h, map_mul, map_pow, a, b, c]
  have ha : a ^ 2 = 1 := by
    dsimp [a]
    rw [← map_pow, show (5 : ZMod 24) ^ 2 = 1 by decide, map_one]
  have hb : b ^ 2 = 1 := by
    dsimp [b]
    rw [← map_pow, show (7 : ZMod 24) ^ 2 = 1 by decide, map_one]
  have hc : c ^ 2 = 1 := by
    dsimp [c]
    rw [← map_pow, show (23 : ZMod 24) ^ 2 = 1 by decide, map_one]
  have hc1 : χ (1 : ZMod 24) = a ^ 0 * b ^ 0 * c ^ 0 :=
    heval 0 0 0 1 (by decide)
  have hc2 : χ (2 : ZMod 24) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 2 24).mp (by decide))
  have hc3 : χ (3 : ZMod 24) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 3 24).mp (by decide))
  have hc4 : χ (4 : ZMod 24) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 4 24).mp (by decide))
  have hc5 : χ (5 : ZMod 24) = a ^ 1 * b ^ 0 * c ^ 0 :=
    heval 1 0 0 5 (by decide)
  have hc6 : χ (6 : ZMod 24) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 6 24).mp (by decide))
  have hc7 : χ (7 : ZMod 24) = a ^ 0 * b ^ 1 * c ^ 0 :=
    heval 0 1 0 7 (by decide)
  have hc8 : χ (8 : ZMod 24) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 8 24).mp (by decide))
  have hc9 : χ (9 : ZMod 24) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 9 24).mp (by decide))
  have hc10 : χ (10 : ZMod 24) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 10 24).mp (by decide))
  have hc11 : χ (11 : ZMod 24) = a ^ 1 * b ^ 1 * c ^ 0 :=
    heval 1 1 0 11 (by decide)
  have hc12 : χ (12 : ZMod 24) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 12 24).mp (by decide))
  have hc13 : χ (13 : ZMod 24) = a ^ 1 * b ^ 1 * c ^ 1 :=
    heval 1 1 1 13 (by decide)
  have hc14 : χ (14 : ZMod 24) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 14 24).mp (by decide))
  have hc15 : χ (15 : ZMod 24) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 15 24).mp (by decide))
  have hc16 : χ (16 : ZMod 24) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 16 24).mp (by decide))
  have hc17 : χ (17 : ZMod 24) = a ^ 0 * b ^ 1 * c ^ 1 :=
    heval 0 1 1 17 (by decide)
  have hc18 : χ (18 : ZMod 24) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 18 24).mp (by decide))
  have hc19 : χ (19 : ZMod 24) = a ^ 1 * b ^ 0 * c ^ 1 :=
    heval 1 0 1 19 (by decide)
  have hc20 : χ (20 : ZMod 24) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 20 24).mp (by decide))
  have hc21 : χ (21 : ZMod 24) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 21 24).mp (by decide))
  have hc22 : χ (22 : ZMod 24) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 22 24).mp (by decide))
  have hc23 : χ (23 : ZMod 24) = a ^ 0 * b ^ 0 * c ^ 1 :=
    heval 0 0 1 23 (by decide)
  have hc24 : χ (24 : ZMod 24) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 24 24).mp (by decide))
  rcases sq_eq_one_iff.mp ha with ha | ha <;> rcases sq_eq_one_iff.mp hb with hb | hb <;>
    rcases sq_eq_one_iff.mp hc with hc | hc <;>
    norm_num [Finset.sum_range_succ, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8,
      hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16,
      hc17, hc18, hc19, hc20, hc21, hc22, hc23, hc24, ha, hb, hc, Complex.div_re]

/-- LEAF. Class MEDIUM. P0014 page 36, display 4.18.
The indicated complete periods modulo twenty five give a certified real lower bound. -/
theorem re_harmonic_sum_ten_periods_mod_twenty_five (χ : DirichletCharacter ℂ 25) :
    (21 / 50 : ℝ) ≤
      (∑ n ∈ range 250, χ ((n + 1 : ℕ) : ZMod 25) / ((n + 1 : ℕ) : ℂ)).re := by
  let ζ := Complex.exp (2 * (π : ℂ) * Complex.I / 20)
  have hζ : IsPrimitiveRoot ζ 20 := Complex.isPrimitiveRoot_exp 20 (by decide)
  let lower : List ℚ :=
    [999/1000, 950/1000, 808/1000, 587/1000, 308/1000, -1/1000, -310/1000, -589/1000, -810/1000,
     -952/1000, -1001/1000, -952/1000, -810/1000, -589/1000, -310/1000, -1/1000, 308/1000, 587/1000, 808/1000, 950/1000]
  have hlower (j : ℕ) (hj : j < 20) : (lower.getD j 0 : ℝ) ≤ (ζ ^ j).re := by
    apply re_exp_root_pow_ge_of_rational_check 20 j (by decide) hj
    interval_cases j <;> norm_num [lower, Nat.min_def]
  let logs : List ℕ := [0, 0, 1, 7, 2, 0, 8, 5, 3, 14, 0, 16, 9, 19, 6, 0, 4, 13, 15, 18, 0, 12, 17, 11, 10]
  let exponent (r : ℕ) := logs.getD (r % 25) 0
  have hexponent (r : ℕ) (hr : r.Coprime 25) : (2 : ZMod 25) ^ exponent r = r := by
    have hr' : (r % 25).Coprime 25 := by
      rw [Nat.Coprime, ← Nat.gcd_rec]
      exact hr.symm
    dsimp only [exponent]
    rw [← ZMod.natCast_mod r 25]
    have hm := Nat.mod_lt r (by decide : 0 < 25)
    generalize r % 25 = j at hm hr' ⊢
    interval_cases j <;> first | decide | norm_num [Nat.Coprime] at hr'
  have hcheck (k : ℕ) (hk : k < 20) :
      (21 / 50 : ℚ) ≤ ∑ j ∈ range 250,
        (if (j + 1).Coprime 25 then lower.getD (k * exponent (j + 1) % 20) 0 else 0) /
          (j + 1 : ℕ) := by
    rw [← Multiset.toFinset_range]
    change (21 / 50 : ℚ) ≤ ∑ j ∈ (List.range 250).toFinset,
      (if (j + 1).Coprime 25 then lower.getD (k * exponent (j + 1) % 20) 0 else 0) /
        (j + 1 : ℕ)
    rw [List.sum_toFinset _ List.nodup_range]
    interval_cases k <;> decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using
    re_harmonic_head_ge_of_root_table χ 2 (by decide) ζ hζ exponent hexponent
      (fun j => lower.getD j 0) hlower (21 / 50) hcheck

/-- LEAF. Class MEDIUM. P0014 page 36, display 4.18.
The indicated complete periods modulo twenty seven give a certified real lower bound. -/
theorem re_harmonic_sum_three_periods_mod_twenty_seven (χ : DirichletCharacter ℂ 27) :
    (9 / 20 : ℝ) ≤
      (∑ n ∈ range 81, χ ((n + 1 : ℕ) : ZMod 27) / ((n + 1 : ℕ) : ℂ)).re := by
  let ζ := Complex.exp (2 * (π : ℂ) * Complex.I / 18)
  have hζ : IsPrimitiveRoot ζ 18 := Complex.isPrimitiveRoot_exp 18 (by decide)
  let lower : List ℚ :=
    [999/1000, 939/1000, 765/1000, 499/1000, 173/1000, -174/1000, -501/1000, -767/1000, -940/1000,
     -1001/1000, -940/1000, -767/1000, -501/1000, -174/1000, 173/1000, 499/1000, 765/1000, 939/1000]
  have hlower (j : ℕ) (hj : j < 18) : (lower.getD j 0 : ℝ) ≤ (ζ ^ j).re := by
    apply re_exp_root_pow_ge_of_rational_check 18 j (by decide) hj
    interval_cases j <;> norm_num [lower, Nat.min_def]
  let logs : List ℕ := [0, 0, 1, 0, 2, 5, 0, 16, 3, 0, 6, 13, 0, 8, 17, 0, 4, 15, 0, 12, 7, 0, 14, 11, 0, 10, 9]
  let exponent (r : ℕ) := logs.getD (r % 27) 0
  have hexponent (r : ℕ) (hr : r.Coprime 27) : (2 : ZMod 27) ^ exponent r = r := by
    have hr' : (r % 27).Coprime 27 := by
      rw [Nat.Coprime, ← Nat.gcd_rec]
      exact hr.symm
    dsimp only [exponent]
    rw [← ZMod.natCast_mod r 27]
    have hm := Nat.mod_lt r (by decide : 0 < 27)
    generalize r % 27 = j at hm hr' ⊢
    interval_cases j <;> first | decide | norm_num [Nat.Coprime] at hr'
  have hcheck (k : ℕ) (hk : k < 18) :
      (9 / 20 : ℚ) ≤ ∑ j ∈ range 81,
        (if (j + 1).Coprime 27 then lower.getD (k * exponent (j + 1) % 18) 0 else 0) /
          (j + 1 : ℕ) := by
    rw [← Multiset.toFinset_range]
    change (9 / 20 : ℚ) ≤ ∑ j ∈ (List.range 81).toFinset,
      (if (j + 1).Coprime 27 then lower.getD (k * exponent (j + 1) % 18) 0 else 0) /
        (j + 1 : ℕ)
    rw [List.sum_toFinset _ List.nodup_range]
    interval_cases k <;> decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using
    re_harmonic_head_ge_of_root_table χ 2 (by decide) ζ hζ exponent hexponent
      (fun j => lower.getD j 0) hlower (9 / 20) hcheck

open Filter in
open scoped Topology in
open LeanLab.PNTPort.DirichletZF in
/-- LEAF. Class EASY. P0014 pages 35 to 37, Lemma 4.2 and the bound before display 4.23.
The residue budget forces an explicit upper bound on the reciprocal distance of a real zero
from one. The local logarithmic derivative formula controls the other terms. -/
theorem real_zero_reciprocal_le_of_residue_bound {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {β : ℝ}
    (hβ : DirichletCharacter.LFunction χ (β : ℂ) = 0)
    (hres : ‖((log (2 * π / q) + eulerMascheroniConstant : ℝ) : ℂ) -
      deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1‖ ≤
      3 * log q + 15.289) :
    1 / (1 - β) ≤ K0 * log (Bt q 0) + 4 + (3 * log q + 15.289) +
      (log (2 * π / q) + eulerMascheroniConstant) := by
  let L := DirichletCharacter.LFunction χ
  have hb : β < 1 := by
    by_contra! h
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simpa using h) hβ
  have hL : Differentiable ℂ L := DirichletCharacter.differentiable_LFunction hχ
  have hD : Continuous (deriv L) := hL.contDiff.continuous_deriv (n := 1) le_rfl
  have hL1 : L 1 ≠ 0 := DirichletCharacter.LFunction_apply_one_ne_zero hχ
  have ht : Tendsto (fun δ : ℝ => (1 : ℂ) + δ) (𝓝[>] 0) (𝓝 (1 : ℂ)) := by
    have h : ContinuousAt (fun δ : ℝ => (1 : ℂ) + δ) 0 := by fun_prop
    simpa using h.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hQ : Tendsto (fun δ : ℝ => (deriv L (1 + δ) / L (1 + δ)).re)
      (𝓝[>] 0) (𝓝 (deriv L 1 / L 1).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp
      (((hD.continuousAt.tendsto.comp ht).div (hL.continuous.continuousAt.tendsto.comp ht)) hL1)
  have hR : Tendsto (fun δ : ℝ => 1 / (1 + δ - β)) (𝓝[>] 0) (𝓝 (1 / (1 - β))) := by
    have h : ContinuousAt (fun δ : ℝ => 1 + δ - β) 0 := by fun_prop
    have hd : ContinuousAt (fun δ : ℝ => 1 / (1 + δ - β)) 0 :=
      continuousAt_const.div h (by simpa using ne_of_gt (sub_pos.mpr hb))
    simpa using hd.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hlocal : 1 / (1 - β) ≤ K0 * log (Bt q 0) + 4 + (deriv L 1 / L 1).re := by
    apply le_of_tendsto_of_tendsto hR (tendsto_const_nhds.add hQ)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ hδ
    have h := shiftOne_bound hχ hδ hβ
    simp only [Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_zero, mul_zero, add_zero] at h
    change 1 / (1 + δ - β) ≤ K0 * log (Bt q 0) + 4 + (deriv L (1 + δ) / L (1 + δ)).re
    linarith only [h]
  have hreal := (Complex.re_le_norm (deriv L 1 / L 1 -
    ((log (2 * π / q) + eulerMascheroniConstant : ℝ) : ℂ)))
  rw [norm_sub_rev, Complex.sub_re, Complex.ofReal_re] at hreal
  change ‖((log (2 * π / q) + eulerMascheroniConstant : ℝ) : ℂ) - deriv L 1 / L 1‖ ≤ _ at hres
  linarith only [hlocal, hreal, hres]

/-- LEAF. Class MEDIUM. P0014 pages 36 and 37, displays 4.17 to 4.23.
Nonvanishing on the open Landau disk bounds the residue quotient. -/
theorem residue_log_derivative_norm_le_of_landau_disk {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q ≠ 1)
    (hzero : ∀ z ∈ Metric.ball (9/8 : ℂ) (5/8), DirichletCharacter.LFunction χ z ≠ 0) :
    ‖deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1‖ ≤
      2 * log q + 15.07017 := by
  let L := DirichletCharacter.LFunction χ
  let M := ⨆ n : ℕ, ‖∑ m ∈ Icc 1 n, χ (m : ZMod q)‖
  let A := 2 * √3 * (‖riemannZeta (9 / 8)‖ / ‖riemannZeta (9 / 4)‖)
  have hχ₁ := Residue123.ne_one_of_isPrimitive χ hχ hq
  have hM : 0 < M := zero_lt_one.trans_le (Residue123.one_le_charSumMax χ hχ₁)
  have h98 : 0 < ‖riemannZeta (9 / 8)‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by norm_num))
  have h94 : 0 < ‖riemannZeta (9 / 4)‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by norm_num))
  have hlow : ‖riemannZeta (9 / 4)‖ / ‖riemannZeta (9 / 8)‖ ≤ ‖L (9 / 8)‖ :=
    Residue123.euler_lower_bound χ
  have hlandau := landau_residue_open_disk L (DirichletCharacter.differentiable_LFunction hχ₁)
    (2 * √3 * √M) hzero
    (fun z hz => Residue123.strip_bound_4_19 χ hχ hq z (Metric.ball_subset_closedBall hz))
  have hlog : log (2 * √3 * √M / ‖L (9 / 8)‖) ≤ log (A * √M) := by
    have hlhs : 0 < 2 * √3 * √M / ‖L (9 / 8)‖ :=
      div_pos (by positivity) ((div_pos h94 h98).trans_le hlow)
    apply log_le_log hlhs
    calc
      _ ≤ 2 * √3 * √M / (‖riemannZeta (9 / 4)‖ / ‖riemannZeta (9 / 8)‖) :=
        div_le_div_of_nonneg_left (by positivity) (div_pos h94 h98) hlow
      _ = _ := by dsimp [A]; field_simp
  rw [log_mul (by dsimp [A]; positivity) (by positivity), log_sqrt hM.le] at hlog
  have hq0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hMlog : log M ≤ (4 / 5 : ℝ) * log q := by
    calc
      log M ≤ log ((q : ℝ) ^ (4 / 5 : ℝ)) := log_le_log hM (Residue123.charSumMax_le χ hχ hq)
      _ = _ := log_rpow hq0 _
  linarith only [hlandau, hlog, hMlog, show 5 * log A ≤ 15.07017 from Residue123.constant_c_le]

open Filter in
open scoped Topology in
/-- LEAF. Class EASY. P0014 page 36, display 4.18.
At one half the tail with the printed offset exponent fails the term test.
The complete period prefix used here has value one. -/
theorem not_summable_printed_abel_tail_at_half {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N : ℕ) :
    ¬ Summable (fun n : ℕ => (∑ m ∈ Icc 1 (n + N + 1), χ (m : ZMod q)) *
      ((((n + N + 1 : ℕ) : ℂ) ^ (-(1/2) : ℂ)) -
        (((n + N + 2 : ℕ) : ℂ) ^ (1/2 : ℂ)))) := by
  let term (n : ℕ) := (∑ m ∈ Icc 1 (n + 1), χ (m : ZMod q)) *
    ((((n + 1 : ℕ) : ℂ) ^ (-(1/2) : ℂ)) - (((n + 2 : ℕ) : ℂ) ^ (1/2 : ℂ)))
  intro hs
  have hs0 : Summable term := (summable_nat_add_iff N).mp hs
  have hprefix (k : ℕ) : ∑ m ∈ Icc 1 (q * k + 1), χ (m : ZMod q) = 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show q * (k+1) + 1 = q*k + 1 + q by ring,
        StripBound123.partialSum_add_period χ hχ]
      exact ih
  have hcofinal : Tendsto (fun k : ℕ => q*k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k (NeZero.pos q)) tendsto_id
  have hz : Tendsto (fun k : ℕ => (term (q*k)).re) atTop (𝓝 (0 : ℝ)) := by
    change Tendsto (Complex.re ∘ (term ∘ fun k : ℕ => q*k)) atTop (𝓝 ((0 : ℂ).re))
    exact Complex.continuous_re.continuousAt.tendsto.comp (hs0.tendsto_atTop_zero.comp hcofinal)
  have hterm (k : ℕ) : (term (q*k)).re ≤ 1 - √2 := by
    have h1 : (1 : ℝ) ≤ (q*k+1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le (q*k))
    have h2 : (2 : ℝ) ≤ (q*k+2 : ℕ) := by exact_mod_cast Nat.le_add_left 2 (q*k)
    have ha : (0 : ℝ) ≤ (q*k+1 : ℕ) := by positivity
    have hb : (0 : ℝ) ≤ (q*k+2 : ℕ) := by positivity
    have hx := (Complex.ofReal_cpow ha (-(1/2) : ℝ)).symm
    have hy := (Complex.ofReal_cpow hb (1/2 : ℝ)).symm
    simp only [Complex.ofReal_natCast, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat] at hx hy
    dsimp only [term]
    rw [hprefix, one_mul, hx, hy, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re,
      ← Real.sqrt_eq_rpow]
    exact sub_le_sub (Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)) (Real.sqrt_le_sqrt h2)
  have hnonneg := le_of_tendsto hz (Filter.Eventually.of_forall hterm)
  linarith only [hnonneg, Real.one_lt_sqrt_two]

end LeanLab.HelfgottMajor
