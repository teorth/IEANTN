module

public import LeanLab.HelfgottMajor.SPLIT_residue_open_disk_nonvanishing_of_critical_line
public import LeanLab.HelfgottMajor.SPLIT_residue_finite_period_supply
public import LeanLab.HelfgottMajor.StripBound123
public import LeanLab.HelfgottMajor.Residue123
public import LeanLab.HelfgottMajor.Decomp510a

/-!
Finite sums for the residue estimate in P0014, pages 36 and 37.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor
open Real Finset

/-- LEAF. Class MEDIUM. P0014 page 36 display 4.18 and page 37 before
display 4.23. Finite Dirichlet data at a complete period certify an upper
bound on the residue. The value and the derivative have separate errors. -/
theorem residue_bound_of_period_enclosure {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {M : ℝ} (hM : ∀ n : ℕ, ‖∑ m ∈ Icc 1 n, χ (m : ZMod q)‖ ≤ M)
    (N : ℕ) (hN : q ∣ N) (B : ℝ) (hB : 0 ≤ B) :
    let P := fun s : ℂ => ∑ n ∈ range N, χ ((n + 1 : ℕ) : ZMod q) * ((n + 1 : ℕ) : ℂ) ^ (-s)
    let c : ℂ := ((log (2 * π / q) + eulerMascheroniConstant : ℝ) : ℂ)
    ‖c * P 1 - deriv P 1‖ + (‖c‖ + B) * (M / (N + 1)) + 6 * M / √(N + 1)
        ≤ B * ‖P 1‖ →
      ‖c - deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1‖ ≤ B := by
  intro P c htest
  let L := DirichletCharacter.LFunction χ
  have hv : ‖L 1 - P 1‖ ≤ M / (N + 1) := by
    simpa [L, P, Complex.cpow_neg_one, div_eq_mul_inv] using L_one_period_approx χ hχ hM N hN
  have hd := L_deriv_one_period_approx χ hχ hM N hN
  change ‖deriv L 1 - deriv P 1‖ ≤ 6 * M / √(N + 1) at hd
  have hdiff : ‖P 1‖ - ‖L 1‖ ≤ M / (N + 1) :=
    (norm_sub_norm_le _ _).trans ((norm_sub_rev _ _).le.trans hv)
  have hn : L 1 ≠ 0 := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp)
  have herr : ‖c * L 1 - deriv L 1‖ ≤
      ‖c * P 1 - deriv P 1‖ + ‖c‖ * (M / (N + 1)) + 6 * M / √(N + 1) := by
    calc
      _ = ‖(c * P 1 - deriv P 1) + c * (L 1 - P 1) - (deriv L 1 - deriv P 1)‖ := by
        congr 1
        ring
      _ ≤ ‖c * P 1 - deriv P 1‖ + ‖c * (L 1 - P 1)‖ + ‖deriv L 1 - deriv P 1‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := by rw [norm_mul]; gcongr
  change ‖c - deriv L 1 / L 1‖ ≤ B
  rw [← mul_div_cancel_right₀ c hn, ← sub_div, norm_div, div_le_iff₀ (norm_pos_iff.mpr hn)]
  nlinarith only [htest, herr, mul_le_mul_of_nonneg_left hdiff hB]

/-- LEAF. Class MEDIUM. P0014 page 36, display 4.18.
An initial sum bound M gives a derivative bound 2 M at one, without a
zero free disk. On the Cauchy circle of radius √2 / 2, the ratio of the
modulus of s to its real part is at most √2. -/
theorem L_deriv_one_le_two_mul_partials {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {M : ℝ} (hM : ∀ n : ℕ, ‖∑ m ∈ Icc 1 n, χ (m : ZMod q)‖ ≤ M) :
    ‖deriv (DirichletCharacter.LFunction χ) 1‖ ≤ 2 * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have ht : 0 < √(2 : ℝ) := by positivity
  have ht2 : √(2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
  have hh := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (c := (1 : ℂ)) (R := √2 / 2) (C := M * √2) (by positivity)
    (DirichletCharacter.differentiable_LFunction hχ).diffContOnCl
  have hb : ∀ z ∈ Metric.sphere (1 : ℂ) (√2 / 2),
      ‖DirichletCharacter.LFunction χ z‖ ≤ M * √2 := by
    intro z hz
    have hd := Metric.mem_sphere.mp hz
    rw [Complex.dist_eq] at hd
    have hre := Complex.abs_re_le_norm (z - 1)
    rw [Complex.sub_re, Complex.one_re, hd] at hre
    have hσ : 0 < z.re := by nlinarith only [(abs_le.mp hre).1, ht2, ht]
    have hc := Complex.sq_norm_sub_sq_re (z - 1)
    rw [hd, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at hc
    have hnorm : ‖z‖ ≤ √2 * z.re := by
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ht.le hσ.le)).mp
      rw [mul_pow, ht2]
      nlinarith only [Complex.sq_norm_sub_sq_re z, hc, ht2, sq_nonneg (z.re - 1 / 2)]
    have h := StripBound123.norm_LFunction_le χ hχ hM hσ 0
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_add,
      Nat.cast_one, Real.one_rpow, mul_one, add_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ hσ).mpr hnorm) hM0)
  exact (hh hb).trans_eq (by field_simp)

open Filter in
open scoped Topology in
/-- LEAF. Class MEDIUM. P0014 page 36 display 4.18 and page 37 before
display 4.23. If a fixed character meets a strict residue bound, the
finite period enclosure certifies that bound at all sufficiently large
multiples of its modulus. -/
theorem period_enclosure_eventually_of_strict_bound {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {M : ℝ}
    (hM : ∀ n : ℕ, ‖∑ m ∈ Icc 1 n, χ (m : ZMod q)‖ ≤ M) (B : ℝ) :
    let c : ℂ := ((log (2 * π / q) + eulerMascheroniConstant : ℝ) : ℂ)
    ‖c - deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1‖ < B →
      ∀ᶠ k : ℕ in atTop,
        let N := q * k
        let P := fun s : ℂ => ∑ n ∈ range N, χ ((n + 1 : ℕ) : ZMod q) * ((n + 1 : ℕ) : ℂ) ^ (-s)
        ‖c * P 1 - deriv P 1‖ + (‖c‖ + B) * (M / (N + 1)) + 6 * M / √(N + 1)
          < B * ‖P 1‖ := by
  intro c hlt
  let L := DirichletCharacter.LFunction χ
  let P (k : ℕ) (s : ℂ) := ∑ n ∈ range (q * k),
    χ ((n + 1 : ℕ) : ZMod q) * ((n + 1 : ℕ) : ℂ) ^ (-s)
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have htop : Tendsto (fun k : ℕ => ((q * k : ℕ) : ℝ) + 1) atTop atTop := by
    simp only [Nat.cast_mul]
    exact tendsto_atTop_add_const_right _ _
      ((tendsto_const_mul_atTop_of_pos hq).mpr tendsto_natCast_atTop_atTop)
  have he : Tendsto (fun k : ℕ => M / (((q * k : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop htop
  have hf : Tendsto (fun k : ℕ => 6 * M / √(((q * k : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp htop)
  have hval : Tendsto (fun k => P k 1) atTop (𝓝 (L 1)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ he
    intro k
    rw [norm_sub_rev]
    simpa [P, L, Complex.cpow_neg_one, div_eq_mul_inv] using
      L_one_period_approx χ hχ hM (q * k) (dvd_mul_right q k)
  have hder : Tendsto (fun k => deriv (P k) 1) atTop (𝓝 (deriv L 1)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ hf
    intro k
    rw [norm_sub_rev]
    exact L_deriv_one_period_approx χ hχ hM (q * k) (dvd_mul_right q k)
  have hl := (((hval.const_mul c).sub hder).norm.add (he.const_mul (‖c‖ + B))).add hf
  have hr := hval.norm.const_mul B
  have hn : L 1 ≠ 0 := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp)
  have hlim : ‖c * L 1 - deriv L 1‖ < B * ‖L 1‖ := by
    have h := mul_lt_mul_of_pos_right hlt (norm_pos_iff.mpr hn)
    change ‖c - deriv L 1 / L 1‖ * ‖L 1‖ < B * ‖L 1‖ at h
    rwa [← norm_mul, sub_mul, div_mul_cancel₀ _ hn] at h
  exact hl.eventually_lt hr (by simpa using hlim)

/-- LEAF. Class EASY. P0014 pages 36 and 37, displays 4.18 to 4.23.
A complete period test for the residue. A positive lower bound for the real
part at one is obtained from a finite sum. Every initial sum need only be
checked within one period. -/
theorem residue_bound_of_period_check {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hq : 3 ≤ q) {M : ℝ} (hM : ∀ k : ℕ, k < q →
      ‖∑ j ∈ range k, χ ((1 + j : ℕ) : ZMod q)‖ ≤ M)
    (N : ℕ) (hN : q ∣ N)
    (hbudget : 2 * M ≤ 17 *
      ((∑ n ∈ range N, χ ((n + 1 : ℕ) : ZMod q) / ((n + 1 : ℕ) : ℂ)).re - M / (N + 1))) :
    ‖((log (2 * π / q) + eulerMascheroniConstant : ℝ) : ℂ) -
      deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1‖ ≤
      3 * log q + 15.289 := by
  have hm (n : ℕ) : ‖∑ m ∈ Icc 1 n, χ (m : ZMod q)‖ ≤ M := by
    rw [Residue123.sum_Icc_eq_psum, Residue123.psum_mod χ hχ]
    exact hM _ (Nat.mod_lt _ (NeZero.pos _))
  have h := L_one_period_approx χ hχ hm N hN
  let H := ∑ n ∈ range N, χ ((n + 1 : ℕ) : ZMod q) / ((n + 1 : ℕ) : ℂ)
  have hre : H.re - M / (N + 1) ≤ (DirichletCharacter.LFunction χ 1).re := by
    have hu := Complex.re_le_norm (H - DirichletCharacter.LFunction χ 1)
    rw [Complex.sub_re, norm_sub_rev] at hu
    linarith only [hu, h]
  have hd := L_deriv_one_le_two_mul_partials χ hχ hm
  have hnorm := Complex.re_le_norm (DirichletCharacter.LFunction χ 1)
  have hn : DirichletCharacter.LFunction χ 1 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp)
  have ratio : ‖deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1‖ ≤ 17 := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hn)]
    change 2 * M ≤ 17 * (H.re - M / (N + 1)) at hbudget
    linarith only [hbudget, hre, hnorm, hd]
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog : 1 ≤ log (q : ℝ) := by
    rw [← log_exp 1]
    exact log_le_log (exp_pos _) (exp_one_lt_three.le.trans hq3)
  exact Decomp510a.residue_bound_of_log_derivative q hq _ (by linarith only [ratio, hlog])

/-- LEAF. Class EASY. P0014 pages 36 and 37, displays 4.18 to 4.23.
Every primitive character of conductor eight satisfies the sealed residue bound.
One period suffices for the harmonic approximation at one. -/
theorem residue_log_derivative_bound_mod_eight (χ : DirichletCharacter ℂ 8)
    (hχ : χ.IsPrimitive) :
    ‖((log (2 * π / 8) + eulerMascheroniConstant : ℝ) : ℂ) -
      deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1‖ ≤
      3 * log 8 + 15.289 := by
  have hχ' := Residue123.ne_one_of_isPrimitive χ hχ (by decide)
  have heven (k : ℕ) (hk : ¬ Nat.Coprime k 8) : χ (k : ZMod 8) = 0 :=
    χ.map_nonunit (mt (ZMod.isUnit_iff_coprime k 8).mp hk)
  have h2 : χ (2 : ZMod 8) = 0 := heven 2 (by decide)
  have h4 : χ (4 : ZMod 8) = 0 := heven 4 (by decide)
  have h6 : χ (6 : ZMod 8) = 0 := heven 6 (by decide)
  have h8 : χ (8 : ZMod 8) = 0 := heven 8 (by decide)
  have h7 : χ (7 : ZMod 8) = χ 3 * χ 5 := by rw [← map_mul]; rfl
  have h3sq : χ (3 : ZMod 8) ^ 2 = 1 := by rw [← map_pow]; exact χ.map_one
  have h5sq : χ (5 : ZMod 8) ^ 2 = 1 := by rw [← map_pow]; exact χ.map_one
  have hperiod := Residue123.psum_add_period χ hχ' 0
  have hsum : 1 + χ (3 : ZMod 8) + χ 5 + χ 3 * χ 5 = 0 := by
    norm_num [Finset.sum_range_succ, h2, h4, h6, h8, h7] at hperiod
    exact hperiod
  have solve (M : ℝ) (hs : ∀ k : ℕ, k < 8 →
        ‖∑ j ∈ range k, χ ((1 + j : ℕ) : ZMod 8)‖ ≤ M)
      (hb : 2 * M ≤ 17 *
        ((∑ n ∈ range 8, χ ((n + 1 : ℕ) : ZMod 8) / ((n + 1 : ℕ) : ℂ)).re - M / 9)) :
      ‖((log (2 * π / 8) + eulerMascheroniConstant : ℝ) : ℂ) -
      deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1‖ ≤
      3 * log 8 + 15.289 := by
    apply residue_bound_of_period_check χ hχ' (by decide) hs 8 (by decide)
    convert hb using 1 <;> try with_reducible_and_instances rfl
    norm_num
  rcases sq_eq_one_iff.mp h3sq with ha | ha <;> rcases sq_eq_one_iff.mp h5sq with hb | hb
  · norm_num [ha, hb] at hsum
  · apply solve 2
    · intro k hk
      interval_cases k <;> norm_num [Finset.sum_range_succ, h2, h4, h6, h7, ha, hb]
    · norm_num [Finset.sum_range_succ, h2, h4, h6, h8, h7, ha, hb]
  all_goals
    apply solve 1
    · intro k hk
      interval_cases k <;> norm_num [Finset.sum_range_succ, h2, h4, h6, h7, ha, hb]
    · norm_num [Finset.sum_range_succ, h2, h4, h6, h8, h7, ha, hb]

/-- LEAF. Class EASY. P0014 page 36, display 4.18 and page 37 before
display 4.23. A closed residue budget holds exactly when every positive
relaxation has a finite certificate made of harmonic and logarithmic sums. -/
theorem residue_bound_iff_finite_periods {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (B : ℝ) (hB : 0 ≤ B) :
    let c : ℂ := ((log (2 * π / q) + eulerMascheroniConstant : ℝ) : ℂ)
    ‖c - deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1‖ ≤ B ↔
      ∀ ε : ℝ, 0 < ε → ∃ k : ℕ,
        let N := q * k
        let H := ∑ n ∈ range N, χ ((n+1 : ℕ) : ZMod q) / ((n+1 : ℕ) : ℂ)
        let D := ∑ n ∈ range N, (log ((n+1 : ℕ) : ℝ) / ((n+1 : ℕ) : ℝ)) • χ ((n+1 : ℕ) : ZMod q)
        ‖c * H + D‖ + (‖c‖ + (B+ε)) * (q / (N+1)) + 6 * q / √(N+1) <
          (B+ε) * ‖H‖ := by
  intro c
  have hm := StripBound123.norm_partialSum_le_modulus χ hχ
  constructor
  · intro hb ε he
    obtain ⟨k, hk⟩ := (period_enclosure_eventually_of_strict_bound χ hχ hm (B+ε)
      (show _ < B+ε from lt_of_le_of_lt hb (by linarith))).exists
    refine ⟨k, ?_⟩
    simpa only [c, deriv_period_polynomial, Complex.cpow_neg_one, div_eq_mul_inv, sub_neg_eq_add] using hk
  · intro hw
    apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨k, hk⟩ := hw ε he
    apply residue_bound_of_period_enclosure χ hχ hm (q*k) (dvd_mul_right q k) (B+ε) (by linarith)
    simpa only [c, deriv_period_polynomial, Complex.cpow_neg_one, div_eq_mul_inv, sub_neg_eq_add] using hk.le

/-- LEAF. Class EASY. P0014 pages 36 and 37, displays 4.18 to 4.23.
One period certifies the residue bound for all primitive characters modulo seven.
This includes the nonreal cubic and sextic characters. -/
theorem residue_log_derivative_bound_mod_seven (χ : DirichletCharacter ℂ 7)
    (hχ : χ.IsPrimitive) :
    ‖((log (2 * π / 7) + eulerMascheroniConstant : ℝ) : ℂ) -
      deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1‖ ≤
      3 * log 7 + 15.289 := by
  have hn := Residue123.ne_one_of_isPrimitive χ hχ (by decide)
  let a := χ (3 : ZMod 7)
  have h2 : χ (2 : ZMod 7) = a^2 := by dsimp [a]; rw [← map_pow]; rfl
  have h3 : χ (3 : ZMod 7) = a := rfl
  have h4 : χ (4 : ZMod 7) = a^4 := by dsimp [a]; rw [← map_pow]; rfl
  have h5 : χ (5 : ZMod 7) = a^5 := by dsimp [a]; rw [← map_pow]; rfl
  have h6 : χ (6 : ZMod 7) = a^3 := by dsimp [a]; rw [← map_pow]; rfl
  have h7 : χ (7 : ZMod 7) = 0 := χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 7 7).mp (by decide))
  have h6p : a^6 = 1 := by dsimp [a]; rw [← map_pow]; exact χ.map_one
  have hna : ‖a‖ = 1 := by
    have h := congrArg norm h6p
    rw [norm_pow,norm_one] at h
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 6 ≠ 0)).mp (by simpa using h)
  have hf : (a-1)*(a+1)*(a^2+a+1)*(a^2-a+1) = 0 := by
    linear_combination h6p
  rcases mul_eq_zero.mp hf with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · have ha := sub_eq_zero.mp h
        have hp := Residue123.psum_add_period χ hn 0
        norm_num [Finset.sum_range_succ,h2,h3,h4,h5,h6,h7,ha] at hp
      · have ha := eq_neg_of_add_eq_zero_left h
        apply residue_bound_of_period_check χ hn (by decide) (M:=2) _ 7 (by decide)
        · norm_num [Finset.sum_range_succ,h2,h3,h4,h5,h6,h7,ha]
        · intro k hk; interval_cases k <;> norm_num [Finset.sum_range_succ,h2,h3,h4,h5,h6,ha]
    · have hs : a^2 = -a - 1 := by linear_combination h
      have hcube : a^3 = 1 := by linear_combination (a + (-1))*hs
      have hfour : a^4 = a := by linear_combination a*hcube
      have hfive : a^5 = (-1)-a := by linear_combination a*hfour + (1)*hs
      have hsq : Complex.normSq a = 1 := by rw [Complex.normSq_eq_norm_sq,hna]; norm_num
      have hh : Complex.normSq (-a - 1) = 1 := by rw [← hs, map_pow, hsq]; norm_num
      rw [Complex.normSq_sub] at hh
      have hre : a.re = (-1:ℝ)/2 := by simp [hsq] at hh; linarith
      apply residue_bound_of_period_check χ hn (by decide) (M:=2) _ 7 (by decide)
      · norm_num [Finset.sum_range_succ,h2,h3,h4,h5,h6,h7,hfive,hfour,hcube,hs,Complex.div_re,Complex.normSq_apply,hre]
      · intro k hk
        interval_cases k <;> norm_num [Finset.sum_range_succ,h2,h3,h4,h5,h6,hfive,hfour,hcube,hs] <;>
          simp [hna]
  · have hs : a^2 = a - 1 := by linear_combination h
    have hcube : a^3 = -1 := by linear_combination (a + (1))*hs
    have hfour : a^4 = -a := by linear_combination a*hcube
    have hfive : a^5 = (1)-a := by linear_combination a*hfour + (-1)*hs
    have hsq : Complex.normSq a = 1 := by rw [Complex.normSq_eq_norm_sq,hna]; norm_num
    have hh : Complex.normSq (a - 1) = 1 := by rw [← hs, map_pow, hsq]; norm_num
    rw [Complex.normSq_sub] at hh
    have hre : a.re = (1:ℝ)/2 := by simp [hsq] at hh; linarith
    have htwo : ‖(2:ℂ)*a‖ ≤ 2 := by simp [hna]
    apply residue_bound_of_period_check χ hn (by decide) (M:=2) _ 7 (by decide)
    · norm_num [Finset.sum_range_succ,h2,h3,h4,h5,h6,h7,hfive,hfour,hcube,hs,Complex.div_re,Complex.normSq_apply,hre]
    · intro k hk
      interval_cases k <;> norm_num [Finset.sum_range_succ,h2,h3,h4,h5,h6,hfive,hfour,hcube,hs] <;>
        first | solve | simp [hna] | convert htwo using 2; ring

/-- LEAF. Class EASY. P0014 pages 35 to 37, Lemma 4.2.
A primitive conductor cannot be twice an odd integer. Reduction to the odd
factor preserves the unit group. -/
theorem primitive_conductor_ne_two_mod_four {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) : q % 4 ≠ 2 := by
  intro hmod
  let m := q / 2
  have hm : 0 < m := by dsimp [m]; omega
  let : NeZero m := ⟨hm.ne'⟩
  have hodd : Odd m := ⟨q / 4, by dsimp [m]; omega⟩
  have hq : q = 2*m := by dsimp [m]; omega
  have hd : m ∣ q := ⟨2, by omega⟩
  have hcard : Fintype.card (ZMod q)ˣ = Fintype.card (ZMod m)ˣ := by
    rw [ZMod.card_units_eq_totient, ZMod.card_units_eq_totient, hq, Nat.totient_two_mul_of_odd hodd]
  have hinj := ((Fintype.bijective_iff_surjective_and_card (ZMod.unitsMap hd)).mpr
    ⟨ZMod.unitsMap_surjective hd, hcard⟩).injective
  have hft : DirichletCharacter.FactorsThrough χ m := by
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hd]
    intro x hx
    have hx1 : x = 1 := hinj (by rw [hx, map_one])
    simp [hx1]
  have hc := Nat.sInf_le ((DirichletCharacter.mem_conductorSet_iff χ).mpr hft)
  have hp := (DirichletCharacter.isPrimitive_def χ).mp hχ
  change χ.conductor ≤ m at hc
  omega

/-- LEAF. Class EASY. P0014 pages 36 and 37, displays 4.18 to 4.23.
One period certifies the residue bound for all primitive characters modulo nine.
This includes the nonreal cubic and sextic characters. -/
theorem residue_log_derivative_bound_mod_nine (χ : DirichletCharacter ℂ 9)
    (hχ : χ.IsPrimitive) :
    ‖((log (2 * π / 9) + eulerMascheroniConstant : ℝ) : ℂ) -
      deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1‖ ≤
      3 * log 9 + 15.289 := by
  have hn := Residue123.ne_one_of_isPrimitive χ hχ (by decide)
  let a := χ (2 : ZMod 9)
  have h2 : χ (2 : ZMod 9) = a := rfl
  have h3 : χ (3 : ZMod 9) = 0 := χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 3 9).mp (by decide))
  have h4 : χ (4 : ZMod 9) = a^2 := by dsimp [a]; rw [← map_pow]; rfl
  have h5 : χ (5 : ZMod 9) = a^5 := by dsimp [a]; rw [← map_pow]; rfl
  have h6 : χ (6 : ZMod 9) = 0 := χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 6 9).mp (by decide))
  have h7 : χ (7 : ZMod 9) = a^4 := by dsimp [a]; rw [← map_pow]; rfl
  have h8 : χ (8 : ZMod 9) = a^3 := by dsimp [a]; rw [← map_pow]; rfl
  have h9 : χ (9 : ZMod 9) = 0 := χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 9 9).mp (by decide))
  have h6p : a^6 = 1 := by dsimp [a]; rw [← map_pow]; exact χ.map_one
  have hna : ‖a‖ = 1 := by
    have h := congrArg norm h6p
    rw [norm_pow,norm_one] at h
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 6 ≠ 0)).mp (by simpa using h)
  have ha1 : ‖1+a‖ ≤ 2 := by have h := norm_add_le (1:ℂ) a; norm_num [hna] at h; exact h
  have hneg : ‖-1-a‖ ≤ 2 := by rw [show (-1:ℂ)-a = -(1+a) by ring, norm_neg]; exact ha1
  have hf : (a-1)*(a+1)*(a^2+a+1)*(a^2-a+1) = 0 := by
    linear_combination h6p
  rcases mul_eq_zero.mp hf with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · have ha := sub_eq_zero.mp h
        have hp := Residue123.psum_add_period χ hn 0
        norm_num [Finset.sum_range_succ,h2,h3,h4,h5,h6,h7,h8,h9,ha] at hp
      · have ha := eq_neg_of_add_eq_zero_left h
        apply residue_bound_of_period_check χ hn (by decide) (M:=2) _ 9 (by decide)
        · norm_num [Finset.sum_range_succ,h2,h3,h4,h5,h6,h7,h8,h9,ha]
        · intro k hk; interval_cases k <;> norm_num [Finset.sum_range_succ,h2,h3,h4,h5,h6,h7,h8,ha]
    · have hs : a^2 = -a - 1 := by linear_combination h
      have hcube : a^3 = 1 := by linear_combination (a + (-1))*hs
      have hfour : a^4 = a := by linear_combination a*hcube
      have hfive : a^5 = (-1)-a := by linear_combination a*hfour + (1)*hs
      have hsq : Complex.normSq a = 1 := by rw [Complex.normSq_eq_norm_sq,hna]; norm_num
      have hh : Complex.normSq (-a - 1) = 1 := by rw [← hs, map_pow, hsq]; norm_num
      rw [Complex.normSq_sub] at hh
      have hre : a.re = (-1:ℝ)/2 := by simp [hsq] at hh; linarith
      apply residue_bound_of_period_check χ hn (by decide) (M:=2) _ 9 (by decide)
      · norm_num [Finset.sum_range_succ,h2,h3,h4,h5,h6,h7,h8,h9,hfive,hfour,hcube,hs,Complex.div_re,Complex.normSq_apply,hre]
      · intro k hk
        interval_cases k <;> norm_num [Finset.sum_range_succ,h2,h3,h4,h5,h6,h7,h8,hfive,hfour,hcube,hs] <;>
          ring_nf <;> norm_num [hna] <;> first | exact ha1 | exact hneg
  · have hs : a^2 = a - 1 := by linear_combination h
    have hcube : a^3 = -1 := by linear_combination (a + (1))*hs
    have hfour : a^4 = -a := by linear_combination a*hcube
    have hfive : a^5 = (1)-a := by linear_combination a*hfour + (-1)*hs
    have hsq : Complex.normSq a = 1 := by rw [Complex.normSq_eq_norm_sq,hna]; norm_num
    have hh : Complex.normSq (a - 1) = 1 := by rw [← hs, map_pow, hsq]; norm_num
    rw [Complex.normSq_sub] at hh
    have hre : a.re = (1:ℝ)/2 := by simp [hsq] at hh; linarith
    apply residue_bound_of_period_check χ hn (by decide) (M:=2) _ 9 (by decide)
    · norm_num [Finset.sum_range_succ,h2,h3,h4,h5,h6,h7,h8,h9,hfive,hfour,hcube,hs,Complex.div_re,Complex.normSq_apply,hre]
    · intro k hk
      interval_cases k <;> norm_num [Finset.sum_range_succ,h2,h3,h4,h5,h6,h7,h8,hfive,hfour,hcube,hs] <;>
        ring_nf <;> norm_num [hna] <;> exact ha1

/-- LEAF. Class EASY. P0014 page 36 display 4.18 and page 37 before display 4.23.
A rational check using only the units in one period suffices for the residue.
It uses the triangle inequality for each harmonic term after the first. -/
theorem residue_bound_of_coprime_harmonic_budget {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hq : 3 ≤ q)
    (hb : (q.totient : ℝ) ≤ 17 * (1 - (∑ j ∈ range (q-1),
      if q.Coprime (j+2) then 1 / ((j+2 : ℕ) : ℝ) else 0) -
        q.totient / (2*((q:ℝ)+1)))) :
    ‖((log (2 * π / q) + eulerMascheroniConstant : ℝ) : ℂ) -
      deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1‖ ≤
      3 * log q + 15.289 := by
  let f (j : ℕ) := χ ((j+1 : ℕ) : ZMod q) / ((j+1 : ℕ) : ℂ)
  have hl (j : ℕ) : -(if q.Coprime (j+2) then 1 / ((j+2 : ℕ) : ℝ) else 0) ≤ (f (j+1)).re := by
    have hn : ‖χ ((j+2 : ℕ) : ZMod q)‖ = if q.Coprime (j+2) then 1 else 0 := by
      split_ifs with hj
      · exact χ.unit_norm_eq_one ((ZMod.isUnit_iff_coprime (j+2) q).mpr hj.symm).unit
      · rw [χ.map_nonunit (mt (ZMod.isUnit_iff_coprime (j+2) q).mp (fun h => hj h.symm)), norm_zero]
    have h := Complex.re_le_norm (-f (j+1))
    rw [Complex.neg_re,norm_neg] at h
    dsimp [f] at h ⊢
    rw [norm_div, hn] at h
    change -(χ ((j+2:ℕ) : ZMod q) / ((j+2:ℕ) : ℂ)).re ≤
      (if q.Coprime (j+2) then 1 else 0) / ‖((j+2:ℕ) : ℂ)‖ at h
    rw [Complex.norm_natCast] at h
    change -(if q.Coprime (j+2) then 1 / ((j+2:ℕ):ℝ) else 0) ≤
      (χ ((j+2:ℕ):ZMod q) / ((j+2:ℕ):ℂ)).re
    by_cases hh : q.Coprime (j+2)
    · rw [ite_eq_left hh] at h ⊢
      linarith only [h]
    · rw [ite_eq_right hh, zero_div] at h
      rw [ite_eq_right hh, neg_zero]
      linarith only [h]
  have hs := Finset.sum_le_sum (fun j (_ : j ∈ range (q-1)) => hl j)
  have hv : (∑ j ∈ range q, f j).re =
      (∑ j ∈ range (q-1), (f (j+1)).re) + 1 := by
    conv_lhs => rw [show q = (q-1)+1 by omega]
    rw [sum_range_succ', Complex.add_re, Complex.re_sum]
    simp [f]
  apply residue_bound_of_period_check χ hχ hq (M := q.totient/2)
    (fun k _ => norm_partial_sum_le_half_totient χ hχ k) q dvd_rfl
  change 2*((q.totient : ℝ)/2) ≤ 17*((∑ j ∈ range q, f j).re - _)
  rw [hv]
  rw [Finset.sum_neg_distrib] at hs
  have hadd : (q.totient:ℝ)/2 / ((q:ℝ)+1) = q.totient / (2*((q:ℝ)+1)) := (div_div ..)
  rw [hadd]
  linarith

/-- LEAF. Class EASY. P0014 pages 36 and 37, displays 4.18 to 4.23.
The first complete period of a nonprincipal character modulo five certifies
the residue budget, including the error from all later periods. -/
theorem residue_period_budget_mod_five (χ : DirichletCharacter ℂ 5) (hn : χ ≠ 1) :
    ∃ M : ℝ, (∀ k : ℕ, k < 5 → ‖∑ j ∈ range k, χ ((1+j : ℕ) : ZMod 5)‖ ≤ M) ∧
      2*M ≤ 17*((∑ j ∈ range 5, χ ((j+1 : ℕ) : ZMod 5) / ((j+1 : ℕ) : ℂ)).re-M/6) := by
  let a := χ (2 : ZMod 5)
  have h2 : χ (2 : ZMod 5) = a := rfl
  have h3 : χ (3 : ZMod 5) = a^3 := by dsimp [a]; rw [← map_pow]; rfl
  have h4 : χ (4 : ZMod 5) = a^2 := by dsimp [a]; rw [← map_pow]; rfl
  have h5 : χ (5 : ZMod 5) = 0 := χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 5 5).mp (by decide))
  have hp : (a^2)^2 = 1 := by dsimp [a]; rw [← map_pow,← map_pow]; exact χ.map_one
  rcases sq_eq_one_iff.mp hp with hs | hs
  · rcases sq_eq_one_iff.mp hs with ha | ha
    · have h := Residue123.psum_add_period χ hn 0
      norm_num [Finset.sum_range_succ,h2,h3,h4,h5,ha] at h
    · refine ⟨1, ?_, ?_⟩
      · intro k hk; interval_cases k <;> norm_num [Finset.sum_range_succ,h2,h3,h4,ha]
      · norm_num [Finset.sum_range_succ,h2,h3,h4,h5,ha]
  · have hc : a^3 = -a := by linear_combination a*hs
    have hre : a.re = 0 := by
      have hf : (a-Complex.I)*(a+Complex.I) = 0 := by
        rw [show (a-Complex.I)*(a+Complex.I) = a^2-Complex.I^2 by ring,Complex.I_sq,hs]; ring
      rcases mul_eq_zero.mp hf with h | h
      · rw [sub_eq_zero.mp h, Complex.I_re]
      · rw [eq_neg_of_add_eq_zero_left h]; simp
    refine ⟨2, ?_, ?_⟩
    · intro k _
      have h := norm_partial_sum_le_half_totient χ hn k
      norm_num [show Nat.totient 5 = 4 by decide] at h
      simpa only [Nat.cast_add, Nat.cast_one] using h
    · norm_num [Finset.sum_range_succ,h2,h3,h4,h5,hc,hs,Complex.div_re,Complex.normSq_apply,hre]

set_option maxHeartbeats 1600000 in
/-- LEAF. Class MEDIUM. P0014 pages 36 and 37, displays 4.18 to 4.23.
One period gives the residue budget at conductor eleven. The real parts of
the nontrivial fifth roots control the squared partial sums. -/
theorem residue_log_derivative_bound_mod_eleven (χ : DirichletCharacter ℂ 11)
    (hχ : χ.IsPrimitive) :
    ‖((log (2 * π / 11) + eulerMascheroniConstant : ℝ) : ℂ) -
      deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1‖ ≤
      3 * log 11 + 15.289 := by
  have hn := Residue123.ne_one_of_isPrimitive χ hχ (by decide)
  let a := χ (2 : ZMod 11)
  have hp : a^10 = 1 := by dsimp [a]; rw [← map_pow]; exact χ.map_one
  have h2 : χ (2 : ZMod 11) = a := rfl
  have h3 : χ (3 : ZMod 11) = a^8 := by dsimp [a]; rw [← map_pow]; rfl
  have h4 : χ (4 : ZMod 11) = a^2 := by dsimp [a]; rw [← map_pow]; rfl
  have h5 : χ (5 : ZMod 11) = a^4 := by dsimp [a]; rw [← map_pow]; rfl
  have h6 : χ (6 : ZMod 11) = a^9 := by dsimp [a]; rw [← map_pow]; rfl
  have h7 : χ (7 : ZMod 11) = a^7 := by dsimp [a]; rw [← map_pow]; rfl
  have h8 : χ (8 : ZMod 11) = a^3 := by dsimp [a]; rw [← map_pow]; rfl
  have h9 : χ (9 : ZMod 11) = a^6 := by dsimp [a]; rw [← map_pow]; rfl
  have h10 : χ (10 : ZMod 11) = a^5 := by dsimp [a]; rw [← map_pow]; rfl
  have h11 : χ (11 : ZMod 11) = 0 := χ.map_nonunit (mt (ZMod.isUnit_iff_coprime 11 11).mp (by decide))
  have hsq (z : ℂ) : ‖z‖^2 = (z * starRingEnd ℂ z).re := by rw [Complex.mul_conj']; norm_cast
  have solve (b : ℂ) (hb : b^5 = 1) (hb1 : b ≠ 1) (hab : a = b ∨ a = -b) :
      ‖((log (2 * π / 11) + eulerMascheroniConstant : ℝ) : ℂ) -
        deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1‖ ≤
        3 * log 11 + 15.289 := by
    have hN : ‖b‖ = 1 := by
      have h := congrArg norm hb
      rw [norm_pow,norm_one] at h
      exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 5 ≠ 0)).mp (by simpa using h)
    have hb0 : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hN]; norm_num)
    have hc : starRingEnd ℂ b = b^4 := by
      apply mul_left_cancel₀ hb0
      rw [Complex.mul_conj',hN]
      push_cast
      linear_combination -hb
    have hsum : b^4+b^3+b^2+b+1 = 0 := by
      have h : (b-1)*(b^4+b^3+b^2+b+1) = 0 := by linear_combination hb
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hb1)
    have hfour : (b^4).re = b.re := by rw [← hc]; rfl
    have hthree : (b^3).re = (b^2).re := by
      have h : b^3 = starRingEnd ℂ (b^2) := by
        rw [map_pow,hc, ← pow_mul]
        calc b^3 = b^3 * b^5 := by rw [hb,mul_one]
             _ = _ := by ring
      rw [h]; rfl
    have htwo : (b^2).re = -b.re - 1/2 := by
      have h := congrArg Complex.re hsum
      simp only [Complex.add_re,hfour,hthree,Complex.one_re,Complex.zero_re] at h
      linarith
    have hquad : 4*b.re^2 + 2*b.re = 1 := by
      have hv := Complex.sq_norm_sub_sq_re b
      rw [hN] at hv
      rw [pow_two,Complex.mul_re] at htwo
      nlinarith
    have hlo : -(13/16:ℝ) ≤ b.re := by nlinarith only [hquad,sq_nonneg (4*b.re+3)]
    have hhi : b.re ≤ (5/16:ℝ) := by nlinarith only [hquad,sq_nonneg (4*b.re-1)]
    -- Reduce powers in the product of a partial sum with its conjugate.
    have red (k : ℕ) : b^(k+5) = b^k := by rw [pow_add,hb,mul_one]
    have red6 : b^6 = b^1 := by simpa only [pow_one] using red 1
    have red7 : b^7 = b^2 := by exact red 2
    have red8 : b^8 = b^3 := by exact red 3
    have red9 : b^9 = b^4 := by exact red 4
    have red10 : b^10 = b^0 := by simpa only [pow_zero,hb] using red 5
    have red11 : b^11 = b^1 := by exact (red 6).trans red6
    have red12 : b^12 = b^2 := by exact (red 7).trans red7
    have red13 : b^13 = b^3 := by exact (red 8).trans red8
    have red14 : b^14 = b^4 := by exact (red 9).trans red9
    have red15 : b^15 = b^0 := by exact (red 10).trans red10
    have red16 : b^16 = b^1 := by exact (red 11).trans red11
    have red17 : b^17 = b^2 := by exact (red 12).trans red12
    have red18 : b^18 = b^3 := by exact (red 13).trans red13
    have red19 : b^19 = b^4 := by exact (red 14).trans red14
    have red20 : b^20 = b^0 := by exact (red 15).trans red15
    -- The two signs correspond to characters of orders five and ten.
    rcases hab with ha | ha
    · apply residue_bound_of_period_check χ hn (by decide) (M:=2) _ 11 (by decide)
      · norm_num [Finset.sum_range_succ, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ha, neg_pow, red6, red7,
          red8, red9, red10, red11, red12, red13, red14, red15, red16, red17, red18, red19, red20, hb,
          pow_one, pow_zero, Complex.div_re, Complex.normSq_apply, hfour, hthree, htwo]
        linarith only [hlo,hhi]
      · intro k hk
        apply le_of_sq_le_sq _ (by positivity)
        rw [hsq]
        interval_cases k <;>
          (conv_lhs =>
            arg 1
            norm_num [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.cast_ofNat,
              Nat.cast_one, map_one, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ha, neg_pow, red6, red7, red8,
              red9, red10, red11, red12, red13, red14, red15, red16, red17, red18, red19, red20, hb, pow_one,
              pow_zero, map_add, map_pow, hc]
            ring_nf)
        all_goals
          norm_num [red6, red7, red8, red9, red10, red11, red12, red13, red14, red15, red16, red17, red18,
            red19, red20, hb, pow_one, pow_zero, Complex.add_re, Complex.sub_re, Complex.mul_re, hfour,
            hthree, htwo]
          all_goals linarith only [hlo,hhi]
    · apply residue_bound_of_period_check χ hn (by decide) (M:=(13/5)) _ 11 (by decide)
      · norm_num [Finset.sum_range_succ, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ha, neg_pow, red6, red7,
          red8, red9, red10, red11, red12, red13, red14, red15, red16, red17, red18, red19, red20, hb,
          pow_one, pow_zero, Complex.div_re, Complex.normSq_apply, hfour, hthree, htwo]
        linarith only [hlo,hhi]
      · intro k hk
        apply le_of_sq_le_sq _ (by positivity)
        rw [hsq]
        interval_cases k <;>
          (conv_lhs =>
            arg 1
            norm_num [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.cast_ofNat,
              Nat.cast_one, map_one, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ha, neg_pow, red6, red7, red8,
              red9, red10, red11, red12, red13, red14, red15, red16, red17, red18, red19, red20, hb, pow_one,
              pow_zero, map_add, map_pow, hc]
            ring_nf)
        all_goals
          norm_num [red6, red7, red8, red9, red10, red11, red12, red13, red14, red15, red16, red17, red18,
            red19, red20, hb, pow_one, pow_zero, Complex.add_re, Complex.sub_re, Complex.mul_re, hfour,
            hthree, htwo]
          all_goals linarith only [hlo,hhi]
  by_cases ha : a = 1
  · have h := Residue123.psum_add_period χ hn 0
    norm_num [Finset.sum_range_succ,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,ha] at h
  by_cases hm : a = -1
  · apply residue_bound_of_period_check χ hn (by decide) (M:=3) _ 11 (by decide)
    · norm_num [Finset.sum_range_succ,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,hm]
    · intro k hk
      interval_cases k <;> norm_num [Finset.sum_range_succ,h2,h3,h4,h5,h6,h7,h8,h9,h10,hm]
  have h : (a^5)^2 = 1 := by simpa only [← pow_mul] using hp
  rcases sq_eq_one_iff.mp h with h | h
  · exact solve a h ha (Or.inl rfl)
  · apply solve (-a) (by rw [show (-a)^5 = -(a^5) by ring,h,neg_neg]) (by intro hn; apply hm; linear_combination -hn)
    exact Or.inr (neg_neg _).symm

/-- LEAF. Class EASY. P0014 pages 35 to 37, Lemma 4.2 and display 4.23.
The complete period tests cover every primitive conductor from two through twelve. -/
theorem residue_log_derivative_bound_le_twelve {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q ≠ 1) (hu : q ≤ 12) :
    ‖((log (2 * π / q) + eulerMascheroniConstant : ℝ) : ℂ) -
      deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1‖ ≤
      3 * log q + 15.289 := by
  have hn := Residue123.ne_one_of_isPrimitive χ hχ hq
  have hq0 := NeZero.pos q
  have hodd := primitive_conductor_ne_two_mod_four χ hχ
  have cases : q = 3 ∨ q = 4 ∨ q = 12 ∨ q = 5 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 11 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst q
  any_goals exact residue_log_derivative_bound_mod_seven χ hχ
  any_goals exact residue_log_derivative_bound_mod_eight χ hχ
  any_goals exact residue_log_derivative_bound_mod_nine χ hχ
  any_goals exact residue_log_derivative_bound_mod_eleven χ hχ
  case inr.inr.inr.inl =>
    obtain ⟨M,hm,hb⟩ := residue_period_budget_mod_five χ hn
    apply residue_bound_of_period_check χ hn (by decide) hm 5 (by decide)
    convert hb using 1 <;> try with_reducible_and_instances rfl
    norm_num
  all_goals
    apply residue_bound_of_coprime_harmonic_budget χ hn (by decide)
    norm_num [Finset.sum_range_succ, Nat.Coprime, show Nat.totient 3 = 2 by decide,
      show Nat.totient 4 = 2 by decide, show Nat.totient 12 = 4 by decide]

/-- LEAF. Class EASY. P0014 pages 36 and 37, display 4.18 and the bound before display 4.23.
The complete period tests cover all primitive conductors through seventeen. -/
theorem residue_log_derivative_bound_le_seventeen {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q ≠ 1) (hhi : q ≤ 17) :
    ‖((log (2 * π / q) + eulerMascheroniConstant : ℝ) : ℂ) -
      deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1‖ ≤
      3 * log q + 15.289 := by
  by_cases h : q ≤ 12
  · exact residue_log_derivative_bound_le_twelve χ hχ hq h
  by_cases h13 : q = 13
  · subst q
    exact residue_log_derivative_bound_mod_thirteen χ hχ
  have hp := primitive_conductor_ne_two_mod_four χ hχ
  exact residue_log_derivative_bound_fifteen_to_seventeen χ hχ (by omega) hhi

/-- LEAF. Class EASY. P0014 pages 36 and 37, display 4.18 and the bound before display 4.23.
Complete harmonic tests give the residue estimate through conductor twenty seven. -/
theorem residue_log_derivative_bound_le_twenty_seven {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q ≠ 1) (hhi : q ≤ 27) :
    ‖((log (2 * π / q) + eulerMascheroniConstant : ℝ) : ℂ) -
      deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1‖ ≤
      3 * log q + 15.289 := by
  by_cases h : q ≤ 17
  · exact residue_log_derivative_bound_le_seventeen χ hχ hq h
  have hmod := primitive_conductor_ne_two_mod_four χ hχ
  have hn := Residue123.ne_one_of_isPrimitive χ hχ hq
  have hcases : q = 19 ∨ q = 20 ∨ q = 21 ∨ q = 23 ∨ q = 24 ∨ q = 25 ∨ q = 27 := by omega
  rcases hcases with hq | hq | hq | hq | hq | hq | hq <;> subst q
  · apply residue_bound_of_sharp_period_check χ hn (by decide) 152 (by decide)
    have h := re_harmonic_sum_eight_periods_mod_nineteen χ
    norm_num only [show Nat.totient 19 = 18 by decide, Nat.cast_ofNat]
    linarith only [h]
  · apply residue_bound_of_sharp_period_check χ hn (by decide) 20 (by decide)
    have h := re_harmonic_period_mod_twenty χ
    norm_num only [show Nat.totient 20 = 8 by decide, Nat.cast_ofNat]
    linarith only [h]
  · apply residue_bound_of_sharp_period_check χ hn (by decide) 21 (by decide)
    have h := re_harmonic_period_mod_twenty_one χ
    norm_num only [show Nat.totient 21 = 12 by decide, Nat.cast_ofNat]
    linarith only [h]
  · apply residue_bound_of_sharp_period_check χ hn (by decide) 184 (by decide)
    have h := re_harmonic_sum_eight_periods_mod_twenty_three χ
    norm_num only [show Nat.totient 23 = 22 by decide, Nat.cast_ofNat]
    linarith only [h]
  · apply residue_bound_of_sharp_period_check χ hn (by decide) 24 (by decide)
    have h := re_harmonic_period_mod_twenty_four χ
    norm_num only [show Nat.totient 24 = 8 by decide, Nat.cast_ofNat]
    linarith only [h]
  · apply residue_bound_of_sharp_period_check χ hn (by decide) 250 (by decide)
    have h := re_harmonic_sum_ten_periods_mod_twenty_five χ
    norm_num only [show Nat.totient 25 = 20 by decide, Nat.cast_ofNat]
    linarith only [h]
  · apply residue_bound_of_sharp_period_check χ hn (by decide) 81 (by decide)
    have h := re_harmonic_sum_three_periods_mod_twenty_seven χ
    norm_num only [show Nat.totient 27 = 18 by decide, Nat.cast_ofNat]
    linarith only [h]

/-- LEAF. Class EASY. P0014 pages 36 and 37, display 4.17 and the budget before display 4.23.
Nonvanishing on the open Landau disk gives the finite period test. -/
theorem residue_finite_period_supply_of_landau_disk {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q ≠ 1)
    (hzero : ∀ z ∈ Metric.ball (9 / 8 : ℂ) (5 / 8), DirichletCharacter.LFunction χ z ≠ 0) :
    let c : ℂ := ((log (2 * π / q) + eulerMascheroniConstant : ℝ) : ℂ)
    let B := 3 * log q + 15.289
    ∀ ε : ℝ, 0 < ε → ∃ k : ℕ,
      let N := q * k
      let H := ∑ n ∈ range N, χ ((n+1 : ℕ) : ZMod q) / ((n+1 : ℕ) : ℂ)
      let D := ∑ n ∈ range N, (log ((n+1 : ℕ) : ℝ) / ((n+1 : ℕ) : ℝ)) • χ ((n+1 : ℕ) : ZMod q)
      ‖c * H + D‖ + (‖c‖ + (B+ε)) * (q / (N+1)) + 6 * q / √(N+1) <
        (B+ε) * ‖H‖ := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hB : 0 ≤ 3 * log (q : ℝ) + 15.289 := by linarith only [log_nonneg hq1]
  have h3 : 3 ≤ q := by
    have hq0 := NeZero.pos q
    have hp := primitive_conductor_ne_two_mod_four χ hχ
    omega
  exact (residue_bound_iff_finite_periods χ (Residue123.ne_one_of_isPrimitive χ hχ hq) _ hB).mp
    (Decomp510a.residue_bound_of_log_derivative q h3 _
      (residue_log_derivative_norm_le_of_landau_disk χ hχ hq hzero))

/-- LEAF. Class EASY. P0014 pages 35 to 37, Lemma 4.2 and the budget before display 4.23.
The low zero hypothesis yields the residue bound, which gives a complete period at every
positive relaxation. -/
theorem residue_finite_period_supply_of_low_zero_check {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q ≠ 1)
    (hzeros : ∀ z : ℂ, DirichletCharacter.LFunction χ z = 0 → 0 < z.re → z.re < 1 →
      |z.im| ≤ 5/8 → z.re = 1/2) :
    let c : ℂ := ((log (2 * π / q) + eulerMascheroniConstant : ℝ) : ℂ)
    let B := 3 * log q + 15.289
    ∀ ε : ℝ, 0 < ε → ∃ k : ℕ,
      let N := q * k
      let H := ∑ n ∈ range N, χ ((n+1 : ℕ) : ZMod q) / ((n+1 : ℕ) : ℂ)
      let D := ∑ n ∈ range N, (log ((n+1 : ℕ) : ℝ) / ((n+1 : ℕ) : ℝ)) • χ ((n+1 : ℕ) : ZMod q)
      ‖c * H + D‖ + (‖c‖ + (B+ε)) * (q / (N+1)) + 6 * q / √(N+1) <
        (B+ε) * ‖H‖ :=
  residue_finite_period_supply_of_landau_disk χ hχ hq
    (residue_open_disk_nonvanishing_of_critical_line χ hχ hq hzeros)

/-- LEAF. Class EASY. P0014 pages 36 and 37, display 4.18 and the bound before display 4.23.
Through conductor twenty seven the finite period certificate is unconditional. -/
theorem residue_finite_period_supply_le_twenty_seven {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q ≠ 1) (hsmall : q ≤ 27) :
    let c : ℂ := ((log (2 * π / q) + eulerMascheroniConstant : ℝ) : ℂ)
    let B := 3 * log q + 15.289
    ∀ ε : ℝ, 0 < ε → ∃ k : ℕ,
      let N := q * k
      let H := ∑ n ∈ range N, χ ((n+1 : ℕ) : ZMod q) / ((n+1 : ℕ) : ℂ)
      let D := ∑ n ∈ range N, (log ((n+1 : ℕ) : ℝ) / ((n+1 : ℕ) : ℝ)) • χ ((n+1 : ℕ) : ZMod q)
      ‖c * H + D‖ + (‖c‖ + (B+ε)) * (q / (N+1)) + 6 * q / √(N+1) <
        (B+ε) * ‖H‖ := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hB : 0 ≤ 3 * log (q : ℝ) + 15.289 := by linarith only [log_nonneg hq1]
  exact (residue_bound_iff_finite_periods χ (Residue123.ne_one_of_isPrimitive χ hχ hq) _ hB).mp
    (residue_log_derivative_bound_le_twenty_seven χ hχ hq hsmall)

/-- LEAF. Class EASY. P0014 page 35, Lemma 4.2, and page 56, Section 4.6.
Platt page 14, Theorem 7.1, supplies the finite critical line hypothesis
through height five eighths on its stated conductor range.
The finite period test is a consequence of the residue bound on page 37. -/
theorem residue_finite_period_supply_of_platt_check {q : ℕ} [NeZero q]
    (hPlatt : LeanLab.GRHComputations.GRHCheck 400000 LeanLab.GRHComputations.t0)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q ≠ 1) (hverified : q ≤ 400000) :
    let c : ℂ := ((log (2 * π / q) + eulerMascheroniConstant : ℝ) : ℂ)
    let B := 3 * log q + 15.289
    ∀ ε : ℝ, 0 < ε → ∃ k : ℕ,
      let N := q * k
      let H := ∑ n ∈ range N, χ ((n+1 : ℕ) : ZMod q) / ((n+1 : ℕ) : ℂ)
      let D := ∑ n ∈ range N, (log ((n+1 : ℕ) : ℝ) / ((n+1 : ℕ) : ℝ)) • χ ((n+1 : ℕ) : ZMod q)
      ‖c * H + D‖ + (‖c‖ + (B+ε)) * (q / (N+1)) + 6 * q / √(N+1) <
        (B+ε) * ‖H‖ := by
  have hz (s : ℂ) (hs : DirichletCharacter.LFunction χ s = 0)
      (h0 : 0 < s.re) (h1 : s.re < 1) (hh : |s.im| ≤ 5 / 8) : s.re = 1 / 2 :=
    LeanLab.GRHComputations.platt_height200 hPlatt q hverified χ hχ s hs h0 h1
      (hh.trans (by norm_num))
  exact residue_finite_period_supply_of_low_zero_check χ hχ hq hz

/-- LEAF. Class EASY. P0014 page 6, Section 1.2, page 35, Lemma 4.2, and page 56, Section 4.6.
The named input of Theorem 1.1 gives the low zero check on its conductor range.
It therefore supplies the finite period test used for the residue. -/
theorem residue_finite_period_supply_of_helfgott_input {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hG : LeanLab.HelfgottArcs.HelfgottInput) (hχ : χ.IsPrimitive) (hq : q ≠ 1)
    (hverified : q ≤ 300000) :
    let c : ℂ := ((log (2 * π / q) + eulerMascheroniConstant : ℝ) : ℂ)
    let B := 3 * log q + 15.289
    ∀ ε : ℝ, 0 < ε → ∃ k : ℕ,
      let N := q * k
      let H := ∑ n ∈ range N, χ ((n+1 : ℕ) : ZMod q) / ((n+1 : ℕ) : ℂ)
      let D := ∑ n ∈ range N, (log ((n+1 : ℕ) : ℝ) / ((n+1 : ℕ) : ℝ)) • χ ((n+1 : ℕ) : ZMod q)
      ‖c * H + D‖ + (‖c‖ + (B+ε)) * (q / (N+1)) + 6 * q / √(N+1) <
        (B+ε) * ‖H‖ := by
  apply residue_finite_period_supply_of_low_zero_check χ hχ hq
  intro z hz h0 h1 him
  have hq0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hqle : (q : ℝ) ≤ 300000 := by exact_mod_cast hverified
  have hheight : (5 / 8 : ℝ) ≤ 10 ^ 8 / q := by
    rw [le_div_iff₀ hq0]
    norm_num
    linarith only [hqle]
  apply hG q χ hχ z hz h0 h1
  by_cases he : Even q
  · exact Or.inr ⟨he, hverified.trans (by norm_num), him.trans (hheight.trans (le_max_left _ _))⟩
  · exact Or.inl ⟨he, hverified, him.trans hheight⟩

end LeanLab.HelfgottMajor
