module

public import LeanLab.HardyLittlewood1923.U1482ZeroCount
public import LeanLab.HelfgottMajor.ZetaRatio123
public import LeanLab.HelfgottMajor.StripBound123
public import LeanLab.HelfgottMajor.SPLIT_tail_mass_conj_shift
public import LeanLab.HelfgottMajor.Decomp503a
public import LeanLab.HelfgottMajor.TailIntegral123
public import LeanLab.HelfgottMajor.SPLIT_tail_mass_window_nonneg_shift

/-!
Finite height windows for the Gaussian tail in P0014 Lemma 4.5.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section

namespace LeanLab.HelfgottMajor

-- The Jensen import also exposes PNTPort's bounded function named e.
-- Keep the Helfgott additive character available to this folder's importers.
export LeanLab.HelfgottArcs (e)

end LeanLab.HelfgottMajor

namespace LeanLab.HelfgottMajor.SplitGaussian123
open Real LeanLab.HelfgottArcs

open Classical in
/-- LEAF. Class EASY. P0014 page 41, displays 4.33 to 4.35.
A common bound on the mass in the finite windows T < |Im ρ| ≤ n
is equivalent to summability and the same bound on the infinite tail.
Both signs and all analytic multiplicities are retained. -/
theorem tail_mass_iff_height_windows {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T B : ℝ) :
    (Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} => mellinMassTerm χ δ ρ.val) ∧
      (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}, mellinMassTerm χ δ ρ.val) ≤ B) ↔
      ∀ n : ℕ, (∑ ρ ∈ (ZeroCount1623.stripZeros_finite χ n).toFinset.filter
        (fun ρ => T < |ρ.im|), mellinMassTerm χ δ ρ) ≤ B := by
  let I := {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
    0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}
  let val : I ↪ ℂ := ⟨Subtype.val, Subtype.val_injective⟩
  let W (n : ℕ) := (ZeroCount1623.stripZeros_finite χ n).toFinset.filter
    (fun ρ => T < |ρ.im|)
  have mem_window (n : ℕ) (z : ℂ) : z ∈ W n ↔
      (DirichletCharacter.LFunction χ z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ n) ∧
        T < |z.im| := by simp [W, ZeroCount1623.stripZeros]
  have nonneg (z : ℂ) : 0 ≤ mellinMassTerm χ δ z := by unfold mellinMassTerm; positivity
  constructor
  · rintro ⟨hs, hb⟩ n
    let lift (z : {z // z ∈ W n}) : I :=
      let hz := (mem_window n z.val).mp z.property
      ⟨z.val, hz.1.1, hz.1.2.1, hz.1.2.2.1, hz.2⟩
    let e : {z // z ∈ W n} ↪ I := ⟨lift, fun _ _ h => Subtype.ext (congrArg (fun t : I => t.val) h)⟩
    have h := hs.sum_le_tsum ((W n).attach.map e) (fun z _ => nonneg z.val)
    calc
      _ = ∑ z ∈ (W n).attach.map e, mellinMassTerm χ δ z.val := by
        rw [Finset.sum_map]
        exact (Finset.sum_attach (W n) (mellinMassTerm χ δ)).symm
      _ ≤ _ := h.trans hb
  · intro hw
    have bound (s : Finset I) : ∑ z ∈ s, mellinMassTerm χ δ z.val ≤ B := by
      let n := s.sup (fun z => ⌈|z.val.im|⌉₊)
      have hsub : s.map val ⊆ W n := by
        intro z hz
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hz
        apply (mem_window n a.val).mpr
        refine ⟨⟨a.property.1, a.property.2.1, a.property.2.2.1, ?_⟩, a.property.2.2.2⟩
        exact (Nat.le_ceil _).trans (by exact_mod_cast Finset.le_sup (f := fun z : I => ⌈|z.val.im|⌉₊) ha)
      calc
        _ = ∑ z ∈ s.map val, mellinMassTerm χ δ z := (Finset.sum_map ..).symm
        _ ≤ ∑ z ∈ W n, mellinMassTerm χ δ z :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => nonneg z)
        _ ≤ _ := hw n
    exact ⟨summable_of_sum_le (fun z => nonneg z.val) bound,
      Real.tsum_le_of_sum_le (fun z => nonneg z.val) bound⟩

/-- LEAF. Class EASY. P0014 pages 10 and 27, displays 3.4 and 3.73.
The paired Corollary 3.2 estimate for a shift also holds at its negative. -/
theorem corollary_pair_neg_shift (δ : ℝ)
    (hcor : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → max 100 (4 * π ^ 2 * |δ|) ≤ |s.im| →
      ‖gaussianMellin δ s‖ + ‖gaussianMellin δ (1 - s)‖ ≤ 4.226 * corEnvelope δ s.im)
    (s : ℂ) (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1)
    (ht : max 100 (4 * π ^ 2 * |-δ|) ≤ |s.im|) :
    ‖gaussianMellin (-δ) s‖ + ‖gaussianMellin (-δ) (1 - s)‖ ≤
      4.226 * corEnvelope (-δ) s.im := by
  have hn (z : ℂ) : ‖gaussianMellin (-δ) z‖ = ‖gaussianMellin δ (starRingEnd ℂ z)‖ := by
    simpa using (congrArg norm (Decomp511b.twisted_mellin_conjugate δ (starRingEnd ℂ z))).symm
  rw [hn s, hn (1 - s), map_sub, map_one]
  have h := hcor (starRingEnd ℂ s) (by simpa using h0) (by simpa using h1) (by simpa using ht)
  simpa [corEnvelope, neg_div, div_neg] using h

/-- LEAF. Class EASY. P0014 page 38, display 4.26 and page 41, display 4.35.
At real part two the first Dirichlet coefficient dominates the remaining
series. This gives a uniform lower bound at the center of each counting disk. -/
theorem L_norm_ge_quarter_on_two {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s.re = 2) : 1 / 4 ≤ ‖DirichletCharacter.LFunction χ s‖ := by
  have hs1 : 1 < s.re := by linarith
  let a := LSeries.term (fun n : ℕ => χ (n : ZMod q)) s
  let b := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2
  have ha : Summable a := DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs1
  have hb : HasSum b (π ^ 2 / 6) := hasSum_zeta_two
  have hat := ha.sum_add_tsum_nat_add 2
  have hbt := hb.summable.sum_add_tsum_nat_add 2
  have hhead : ∑ i ∈ Finset.range 2, a i = 1 := by
    simp [a, Finset.sum_range_succ, LSeries.term]
  have hhead' : ∑ i ∈ Finset.range 2, b i = 1 := by norm_num [b, Finset.sum_range_succ]
  rw [hhead'] at hbt
  rw [hb.tsum_eq] at hbt
  rw [hhead] at hat
  have hnorm (n : ℕ) : ‖a (n+2)‖ ≤ b (n+2) := by
    dsimp only [a,b]
    rw [LSeries.term_of_ne_zero (by omega), norm_div,
      Complex.norm_natCast_cpow_of_pos (by omega), hs, Real.rpow_two]
    gcongr
    exact DirichletCharacter.norm_le_one χ _
  have hmajor : Summable (fun n : ℕ => b (n + 2)) := (summable_nat_add_iff 2).mpr hb.summable
  have ht := (norm_tsum_le_tsum_norm (f := fun n : ℕ => a (n+2))
    (hmajor.of_nonneg_of_le (fun n => norm_nonneg _) hnorm)).trans
      (((hmajor.of_nonneg_of_le (fun n => norm_nonneg _) hnorm)).tsum_le_tsum hnorm hmajor)
  have heq : ∑' n, a n = DirichletCharacter.LFunction χ s :=
    (DirichletCharacter.LFunction_eq_LSeries χ hs1).symm
  rw [heq] at hat
  have h := norm_sub_le (DirichletCharacter.LFunction χ s) (∑' n : ℕ, a (n+2))
  rw [← hat, add_sub_cancel_right, norm_one] at h
  have hp := Real.pi_lt_d2
  have hpi : π ^ 2 < 10 := by nlinarith [Real.pi_pos]
  rw [hat] at h
  linarith

open Metric MeromorphicOn in
/-- LEAF. Class MEDIUM. P0014 pages 38 and 41, displays 4.26 and 4.35.
Jensen's inequality bounds the total multiplicity of any finite set
in a disk of radius eight fifths centered on real part two. -/
theorem zero_count_in_right_disk {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (c : ℂ) (hc : c.re = 2) (S : Finset ℂ)
    (hS : ∀ z ∈ S, z ∈ closedBall c (8/5)) :
    (∑ z ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction χ) z : ℝ)) ≤
        log (16 * q * (‖c‖ + 2)) / log (35/32) := by
  classical
  let L := DirichletCharacter.LFunction χ
  have ha (s : Set ℂ) : AnalyticOnNhd ℂ L s := fun z _ =>
    (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hM : 1 ≤ 4 * (q : ℝ) * (‖c‖ + 2) := by nlinarith [norm_nonneg c, mul_nonneg (Nat.cast_nonneg q) (norm_nonneg c)]
  have hcL := L_norm_ge_quarter_on_two χ hc
  have hc0 : L c ≠ 0 := norm_pos_iff.mp (by change 0 < ‖DirichletCharacter.LFunction χ c‖; linarith)
  have hbound (z : ℂ) (hz : z ∈ sphere c |(7/4 : ℝ)|) : ‖L z‖ ≤ 4 * q * (‖c‖ + 2) := by
    rw [mem_sphere, dist_eq_norm] at hz
    norm_num at hz
    have hre := Complex.re_le_norm (c-z)
    rw [Complex.sub_re, hc, norm_sub_rev, hz] at hre
    have hpos : 0 < z.re := by linarith
    have hh := StripBound123.norm_LFunction_le χ hχ (StripBound123.norm_partialSum_le_modulus χ hχ) hpos 0
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_add,
      Nat.cast_one, Real.one_rpow, mul_one, add_zero] at hh
    have hz' : ‖z‖ ≤ ‖z-c‖ + ‖c‖ := by simpa using norm_add_le (z-c) c
    have hratio : ‖z‖ / z.re ≤ 4 * (‖c‖ + 2) := by
      apply (div_le_iff₀ hpos).mpr
      rw [hz] at hz'
      nlinarith [mul_nonneg (norm_nonneg c) (show 0 ≤ z.re - 1/4 by linarith)]
    exact hh.trans (by simpa [mul_left_comm, mul_assoc, mul_comm] using
      mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg q))
  have hj := AnalyticOnNhd.sum_divisor_le (c := c) (f := L) (r := 8/5) (R := 7/4)
    (by norm_num) (by norm_num) hM (ha _) hc0 hbound
  rw [abs_of_pos (by norm_num : (0:ℝ) < 8/5),
    show (7/4:ℝ)/(8/5) = 35/32 by norm_num] at hj
  let d := divisor L (closedBall c (8/5))
  have hd (z : ℂ) (hz : z ∈ S) : (analyticOrderNatAt L z : ℤ) = d z := by
    rw [show d z = _ from (ha _).divisor_apply (hS z hz)]
    unfold analyticOrderNatAt
    cases h : analyticOrderAt L z using ENat.recTopCoe <;> rfl
  have hsupp := d.finiteSupport (isCompact_closedBall c (8/5))
  let U := S ∪ hsupp.toFinset
  have hsum : ∑ z ∈ S, (analyticOrderNatAt L z : ℤ) ≤ ∑ᶠ z, d z := by
    rw [finsum_eq_sum_of_support_subset (s := U) _ (by
      intro z hz
      exact Finset.mem_union_right _ (hsupp.mem_toFinset.mpr hz))]
    rw [Finset.sum_congr rfl hd]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun z _ _ => (ha _).divisor_nonneg z)
  have hcast : ∑ z ∈ S, (analyticOrderNatAt L z : ℝ) ≤ ((∑ᶠ z, d z : ℤ) : ℝ) := by
    exact_mod_cast hsum
  apply (hcast.trans hj).trans
  apply div_le_div_of_nonneg_right _ (log_nonneg (by norm_num))
  apply log_le_log (by positivity)
  rw [div_le_iff₀ (norm_pos_iff.mpr hc0)]
  change 1/4 ≤ ‖L c‖ at hcL
  nlinarith [mul_le_mul_of_nonneg_left hcL (show 0 ≤ 16*(q:ℝ)*(‖c‖+2) by positivity)]

open MeasureTheory Set in
/-- P0014 page 41 between displays 4.35 and 4.36.
The exponential integral E1 at a positive real x is bounded by exp of
minus x divided by x. The defining integral is absolutely convergent. -/
theorem exponential_integral_one_upper {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => exp (-t)/t) (Ioi x) ∧
    (∫ t : ℝ in Ioi x, exp (-t)/t) ≤ exp (-x)/x := by
  have hb := (integrableOn_exp_neg_Ioi x).div_const x
  have hm (t : ℝ) (ht : t ∈ Ioi x) : exp (-t)/t ≤ exp (-t)/x :=
    div_le_div_of_nonneg_left (exp_nonneg _) hx ht.le
  have hi : IntegrableOn (fun t : ℝ => exp (-t)/t) (Ioi x) := by
    apply hb.mono' ((Real.measurable_exp.comp measurable_neg).div measurable_id).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change ‖exp (-t)/t‖ ≤ exp (-t)/x
    rw [Real.norm_of_nonneg (div_nonneg (exp_nonneg _) (hx.trans ht).le)]
    exact hm t ht
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ t : ℝ in Ioi x, exp (-t)/x :=
      setIntegral_mono_on hi hb measurableSet_Ioi hm
    _ = _ := by rw [integral_div,integral_exp_neg_Ioi]

open MeasureTheory in
/-- LEAF. Class EASY. P0014 page 41, displays 4.35 and 4.36.
Freezing the logarithmic density at its lower endpoint gives an explicit
lower bound on the exponential tail integral. -/
theorem tail_exp_integral_lower_at_cutoff (q : ℕ) [NeZero q] (T : ℝ) (hT : 100 ≤ T) :
    exp (-0.1598*T) * log ((q:ℝ)*T/(2*π)) / (0.1598*(2*π)) ≤
      TailIntegral123.expTailIntegral q T := by
  let L := log ((q:ℝ)*T/(2*π))
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hp : 1 ≤ 2*π := by linarith [pi_gt_three]
  have hT0 : 0 < T := by linarith
  have hl : 0 ≤ L := by
    apply log_nonneg
    rw [le_div_iff₀ (by positivity),one_mul]
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) hT0.le, pi_lt_four]
  have bounds (t : ℝ) (ht : T < t) :
      L/(2*π) ≤ TailIntegral123.countDensity q t ∧
        TailIntegral123.countDensity q t ≤ q*t+1 := by
    have ht0 := hT0.trans ht
    have hq0 : (0:ℝ) < q := by linarith
    have hh : L ≤ log ((q:ℝ)*t/(2*π)) := by
      apply log_le_log (by positivity)
      gcongr
    have hh0 := hl.trans hh
    have hx := log_le_sub_one_of_pos (x := (q:ℝ)*t/(2*π)) (by positivity)
    have h1 := div_le_self (mul_nonneg hq0.le ht0.le) hp
    have h2 := div_le_self hh0 hp
    have h3 : 1/(4*t) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
    unfold TailIntegral123.countDensity
    rw [show 1/(2*π)*log ((q:ℝ)*t/(2*π)) = log ((q:ℝ)*t/(2*π))/(2*π) by ring]
    constructor
    · linarith [div_le_div_of_nonneg_right hh (show 0 ≤ 2*π by positivity),
        show 0 ≤ 1/(4*t) by positivity]
    · linarith
  have hi0 := integrableOn_exp_mul_Ioi (by norm_num : (-0.1598:ℝ)<0) T
  have hi1 : IntegrableOn (fun t : ℝ => t*exp (-0.1598*t)) (Set.Ioi T) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=1) (b:=0.1598)
      (by norm_num) (by norm_num) (by norm_num)
    simp only [rpow_one] at h
    exact h.mono_set (Set.Ioi_subset_Ioi hT0.le)
  have hi : IntegrableOn (fun t : ℝ => exp (-0.1598*t)*TailIntegral123.countDensity q t)
      (Set.Ioi T) := by
    apply ((hi1.const_mul (q:ℝ)).add hi0).mono' (by unfold TailIntegral123.countDensity; fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hb := bounds t ht
    have hb0 := (div_nonneg hl (show 0 ≤ 2*π by positivity)).trans hb.1
    rw [Real.norm_of_nonneg (mul_nonneg (exp_nonneg _) hb0)]
    have h := mul_le_mul_of_nonneg_left hb.2 (exp_nonneg (-0.1598*t))
    change _ ≤ (q:ℝ)*(t*exp (-0.1598*t))+exp (-0.1598*t)
    linarith only [h]
  have he := setIntegral_mono_on (hi0.mul_const (L/(2*π))) hi measurableSet_Ioi
    (fun t ht => mul_le_mul_of_nonneg_left (bounds t ht).1 (exp_nonneg _))
  rw [integral_mul_const, integral_exp_mul_Ioi (by norm_num : (-0.1598:ℝ)<0)] at he
  apply le_trans _ he
  dsimp [L]
  ring_nf
  exact le_rfl

/-- LEAF. Class EASY. P0014 page 10, display 3.3 and page 41, display 4.33.
At zero shift and height at least one hundred, the single Gaussian Mellin
transform is bounded by the exponential of minus half the absolute height. -/
theorem tail_zero_shift_half_rate (s : ℂ) (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1)
    (ht : 100 ≤ |s.im|) : ‖gaussianMellin 0 s‖ ≤ exp (-|s.im|/2) := by
  let t := |s.im|
  have ht100 : 100 ≤ t := ht
  have ht1 : 1 ≤ t := by linarith
  have hpow : t ^ (s.re/2) ≤ t := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le ht1 (show s.re/2 ≤ 1 by linarith)
  have htaylor := Real.sum_le_exp_of_nonneg (x := t/5) (by linarith) 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at htaylor
  have hx : t ≤ exp (t/5) := by nlinarith [mul_nonneg (sub_nonneg.mpr ht100) (show 0 ≤ t by linarith)]
  have hh := Decomp503a.zero_shift_mellin_decay s h0 h1 ht
  apply hh.trans
  change exp (π/2)/2 * t^(s.re/2) * exp (-(π/4)*t) ≤ exp (-t/2)
  calc
    _ ≤ exp (π/2) * exp (t/5) * exp (-(π/4)*t) := by
      gcongr
      · linarith [exp_pos (π/2)]
      · exact hpow.trans hx
    _ = exp (π/2+t/5+(-(π/4)*t)) := by rw [exp_add,exp_add]
    _ ≤ _ := by
      apply exp_le_exp.mpr
      nlinarith [pi_lt_four, mul_nonneg (sub_nonneg.mpr pi_gt_three.le) (show 0 ≤ t by linarith)]

open LeanLab.PNTPort.DirichletZF in
/-- LEAF. Class EASY. P0014 pages 38 and 41, displays 4.26 and 4.35.
The zeta series at three halves in the Jensen unit window constant is at
most three. The bound uses one Dirichlet term and the integral tail. -/
theorem tail_jensen_zeta_three_halves_le : Z ≤ 3 := by
  rw [Z, summable_Z.tsum_eq_zero_add]
  simp only [LSeries.term_zero, norm_zero, zero_add]
  have he (n : ℕ) : ‖LSeries.term 1 ((3:ℂ)/2) (n+1)‖ =
      ((n:ℝ)+1)^(-(3/2):ℝ) := by
    rw [LSeries.term_of_ne_zero (by omega), norm_div, Complex.norm_natCast_cpow_of_pos (by omega)]
    simp [rpow_neg (by positivity : 0 ≤ (n:ℝ)+1), one_div]
  simp_rw [he]
  have hb := ZetaRatio123.zeta_le (s := 3/2) (by norm_num) 1
  have hpow : ((1:ℝ)+1/2)^(1-3/2:ℝ) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ] at hb hpow
  linarith

open LeanLab.HardyLittlewood1923 in
/-- LEAF. Class EASY. P0014 page 38 display 4.26 and page 41 display 4.33.
The two sided unit shells of the tail have a polynomial multiplicity bound.
The constant can depend on the character modulus. -/
theorem tail_shell_count_exists_quadratic {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (T : ℝ) :
    ∃ C : ℝ, ∀ n : ℕ,
      (∑' ρ : {ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
          0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} // ⌊|ρ.val.im|⌋₊ = n},
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val.val : ℝ)) ≤
          C * ((n : ℝ) + 1) ^ 2 := by
  classical
  obtain ⟨A, hA, hcount⟩ := U1482.zeroCountUnit
  refine ⟨2 * A * q, fun n => ?_⟩
  let W := {z : ℂ | U1479.IsNTZero χ z ∧ (n:ℝ) ≤ |z.im| ∧ |z.im| ≤ n+1}
  obtain ⟨hfin, hb⟩ := hcount q χ hχ n (Nat.cast_nonneg n)
  let I := {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}
  let J := {ρ : I // ⌊|ρ.val.im|⌋₊ = n}
  let e : J ↪ ℂ := ⟨fun ρ => ρ.val.val, fun _ _ h => Subtype.ext (Subtype.ext h)⟩
  have hmem (ρ : J) : e ρ ∈ W := by
    have hlow := Nat.floor_le (abs_nonneg ρ.val.val.im)
    have hupp := Nat.lt_floor_add_one |ρ.val.val.im|
    rw [ρ.property] at hlow hupp
    exact ⟨⟨ρ.val.property.1,ρ.val.property.2.1,ρ.val.property.2.2.1⟩, hlow, hupp.le⟩
  let _ : Fintype W := hfin.fintype
  have hJ : Finite J := Finite.of_injective (fun ρ : J => (⟨e ρ,hmem ρ⟩ : W))
    (fun _ _ he => e.injective (congrArg (fun z : W => (z : ℂ)) he))
  let _ := Fintype.ofFinite J
  have bound := hb (Finset.univ.map e) (fun z hz => by
    obtain ⟨ρ, _, rfl⟩ := Finset.mem_map.mp hz
    exact hmem ρ)
  change (∑' ρ : J, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val.val : ℝ)) ≤ _
  rw [tsum_fintype]
  rw [Finset.sum_map] at bound
  apply bound.trans
  have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hl := log_le_sub_one_of_pos (mul_pos hq (show 0 < (n : ℝ)+2 by positivity))
  have hpoly : (n:ℝ)+2 ≤ 2*((n:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  calc A * log ((q:ℝ)*(n+2)) ≤ A * ((q:ℝ)*(n+2)) :=
        mul_le_mul_of_nonneg_left (by linarith) hA
    _ ≤ A * ((q:ℝ)*(2*((n:ℝ)+1)^2)) := by gcongr
    _ = _ := by ring

open LeanLab.HardyLittlewood1923 LeanLab.PNTPort.DirichletZF in
/-- LEAF. Class MEDIUM. P0014 pages 38 and 41, displays 4.26 and 4.33.
A signed unit window in the open strip has at most twice the right window
Jensen count. Reflection of its left half uses the inverse character. -/
theorem tail_signed_unit_count {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (τ : ℝ) (S : Finset ℂ)
    (hS : ∀ z ∈ S, U1479.IsNTZero χ z ∧ |z.im-τ| ≤ 1/2) :
    (∑ z ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction χ) z : ℝ)) ≤
      2 * (log (24*Z*q*(|τ|+4)^2) / log (7/6)) := by
  classical
  have hq : q = 1 ∨ χ ≠ 1 := by
    by_cases h : q = 1
    · exact Or.inl h
    · exact Or.inr (fun hc => h (by simpa [DirichletCharacter.isPrimitive_def,hc,DirichletCharacter.conductor_one] using (show χ.conductor = q from hχ).symm))
  have hi := hq.imp_right (fun h => inv_ne_one.mpr h)
  let p := fun z : ℂ => (1/2:ℝ) ≤ z.re
  have hr := (U1482.rw_count_all χ hq τ).2 (S.filter p) (fun z hz => by
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hz
    obtain ⟨h,ht⟩ := hS z hm
    exact ⟨h.1,hp,h.2.2,ht⟩)
  have hl := U1482.sum_le_RW χ⁻¹ hi (-τ) (S.filter fun z => ¬ p z) (fun z => 1-z)
    (fun _ _ _ _ h => sub_right_injective h) (fun z hz => by
      obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hz
      obtain ⟨h,ht⟩ := hS z hm
      have hz' := U1479.reflect_zero hχ h
      refine ⟨hz'.1, ?_, hz'.2.2, ?_⟩
      · change ¬ (1/2:ℝ) ≤ z.re at hp
        rw [Complex.sub_re, Complex.one_re]; linarith
      · simpa only [Complex.sub_im,Complex.one_im,zero_sub,sub_neg_eq_add,
          show -z.im+τ = -(z.im-τ) by ring, abs_neg] using ht)
    (fun z => (analyticOrderNatAt (DirichletCharacter.LFunction χ) z : ℝ)) (fun z hz => by
      have h := (hS z (Finset.mem_filter.mp hz).1).1
      have hn : z ≠ 1 := by rintro rfl; exact lt_irrefl _ h.2.2
      have hr' : 1-z ≠ 1 := by
        intro he
        have hh := congrArg Complex.re he
        simp at hh
        linarith [h.2.1]
      exact U1482.mult_le_reflect hχ h.2.1 h.2.2 (U1482.L_analyticAt χ hn)
        (U1482.L_ord_ne_top χ⁻¹ hi hr'))
  rw [abs_neg] at hl
  rw [← Finset.sum_filter_add_sum_filter_not S p]
  linarith only [hl,hr]

open LeanLab.HardyLittlewood1923 LeanLab.PNTPort.DirichletZF in
/-- LEAF. Class MEDIUM. P0014 page 41, displays 4.33 and 4.35.
The jth two sided unit window above T has total multiplicity at most
one thousand times j plus one times the initial density logarithm. -/
theorem tail_shifted_unit_count {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (T : ℝ) (hT : 100 ≤ T) (j : ℕ) (S : Finset ℂ)
    (hS : ∀ z ∈ S, U1479.IsNTZero χ z ∧ T+j ≤ |z.im| ∧ |z.im| ≤ T+j+1) :
    (∑ z ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction χ) z : ℝ)) ≤
      1000 * ((j:ℝ)+1) * log ((q:ℝ)*T/(2*π)) := by
  classical
  let τ := T+j+1/2
  let L := log ((q:ℝ)*T/(2*π))
  have ht0 : 0 < T := by linarith
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hj := Nat.cast_nonneg (α := ℝ) j
  have hτ : 0 ≤ τ := by dsimp [τ]; linarith
  let p := fun z : ℂ => 0 ≤ z.im
  have hp := tail_signed_unit_count χ hχ τ (S.filter p) (fun z hz => by
    obtain ⟨hm,hs⟩ := Finset.mem_filter.mp hz
    obtain ⟨h,hl,hu⟩ := hS z hm
    exact ⟨h,U1482.im_window_pos hl hu hs⟩)
  have hn := tail_signed_unit_count χ hχ (-τ) (S.filter fun z => ¬ p z) (fun z hz => by
    obtain ⟨hm,hs⟩ := Finset.mem_filter.mp hz
    obtain ⟨h,hl,hu⟩ := hS z hm
    exact ⟨h,U1482.im_window_neg hl hu (lt_of_not_ge hs)⟩)
  rw [abs_neg] at hn
  rw [← Finset.sum_filter_add_sum_filter_not S p]
  have hden : 1/7 ≤ log (7/6:ℝ) := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6/7)
    rw [show (6/7:ℝ)=(7/6)⁻¹ by norm_num,log_inv] at h
    linarith
  have hL : 1 ≤ L := by
    apply (le_log_iff_exp_le (by positivity)).mpr
    rw [le_div_iff₀ (by positivity)]
    calc exp 1*(2*π) ≤ 3*8 := by gcongr <;> linarith [exp_one_lt_three,pi_lt_four]
         _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hq) ht0.le]
  have hlog : log ((q:ℝ)*T) ≤ L+7 := by
    dsimp [L]; rw [log_div (by positivity) (by positivity)]
    linarith [log_le_sub_one_of_pos (show 0 < 2*π by positivity), pi_lt_four]
  have hqlog : log (q:ℝ) ≤ log ((q:ℝ)*T) := by
    apply log_le_log (by positivity)
    simpa using mul_le_mul_of_nonneg_left (show 1 ≤ T by linarith) (Nat.cast_nonneg (α := ℝ) q)
  have htlog : log T ≤ log ((q:ℝ)*T) := by
    apply log_le_log ht0
    simpa using mul_le_mul_of_nonneg_right hq ht0.le
  have hab : |τ|+4 ≤ T*((j:ℝ)+2) := by
    rw [abs_of_nonneg hτ]; dsimp [τ]
    nlinarith [mul_nonneg (show 0 ≤ T-1 by linarith) hj]
  have hw : log (|τ|+4) ≤ log T + ((j:ℝ)+1) := by
    have hm := log_le_log (show 0 < |τ|+4 by positivity) hab
    rw [log_mul ht0.ne' (by positivity)] at hm
    linarith [log_le_sub_one_of_pos (show 0 < (j:ℝ)+2 by positivity)]
  have hconst : log (24*Z) ≤ 5 := by
    apply (log_le_iff_le_exp (by have := Z_pos; positivity)).mpr
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/2)
      (by linarith [exp_one_gt_d9] : (5/2:ℝ) ≤ exp 1) 5
    rw [exp_one_pow] at he
    norm_num at he
    linarith [tail_jensen_zeta_three_halves_le]
  have hnum : log (24*Z*q*(|τ|+4)^2) ≤ 35*((j:ℝ)+1)*L := by
    have hZ := Z_pos
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow]
    push_cast
    nlinarith [mul_nonneg hj (sub_nonneg.mpr hL)]
  have hfrac : log (24*Z*q*(|τ|+4)^2)/log (7/6) ≤ 245*((j:ℝ)+1)*L := by
    apply (div_le_iff₀ (show 0 < log (7/6:ℝ) by linarith)).mpr
    have hb : 0 ≤ 245*((j:ℝ)+1)*L := by positivity
    nlinarith only [hnum,mul_le_mul_of_nonneg_left hden hb]
  nlinarith only [hp,hn,hfrac,mul_nonneg (show 0 ≤ (j:ℝ)+1 by positivity) (show 0 ≤ L by linarith)]

open LeanLab.HardyLittlewood1923 in
/-- LEAF. Class MEDIUM. P0014 page 41, displays 4.33 to 4.35.
Under pointwise decay at rate three tenths, the Mellin mass of finite high strip zeros
fits in the exponential integral budget. No low zero check is needed. -/
theorem tail_finite_mass_of_three_tenths {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ) (hT : 100 ≤ T) (S : Finset ℂ)
    (hS : ∀ z ∈ S, U1479.IsNTZero χ z ∧ T < |z.im|)
    (hdec : ∀ z ∈ S, ‖gaussianMellin δ z‖ ≤ exp (-3*|z.im|/10)) :
    ∑ z ∈ S, mellinMassTerm χ δ z ≤ 4.226 * TailIntegral123.expTailIntegral q T := by
  classical
  let L := log ((q:ℝ)*T/(2*π))
  let A := 10000 * exp (-3*T/10) * L
  let k := fun z : ℂ => ⌊|z.im|-T⌋₊
  let J := S.image k
  let W := fun j : ℕ => S.filter (fun z => k z = j)
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hL : 0 ≤ L := by
    apply log_nonneg
    rw [le_div_iff₀ (by positivity),one_mul]
    nlinarith [pi_lt_four,mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ T by linarith)]
  have hwindow (j : ℕ) (z : ℂ) (hz : z ∈ W j) :
      U1479.IsNTZero χ z ∧ T+j ≤ |z.im| ∧ |z.im| ≤ T+j+1 := by
    obtain ⟨hm,hk⟩ := Finset.mem_filter.mp hz
    obtain ⟨hr,ht⟩ := hS z hm
    have lo := Nat.floor_le (sub_nonneg.mpr ht.le)
    have hi := Nat.lt_floor_add_one (|z.im|-T)
    change ⌊|z.im|-T⌋₊ = j at hk
    rw [hk] at lo hi
    exact ⟨hr,by linarith,by linarith⟩
  have hrate (j : ℕ) : ((j:ℝ)+1)*exp (-3*(j:ℝ)/10) ≤ 10*(5/6:ℝ)^j := by
    have hj := add_one_le_exp ((j:ℝ)/10)
    have h1 : (j:ℝ)+1 ≤ 10*exp ((j:ℝ)/10) := by linarith
    have h2 : exp (-(1:ℝ)/5) ≤ 5/6 := by
      rw [show -(1:ℝ)/5 = -(1/5) by ring, exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
      linarith [add_one_le_exp (1/5:ℝ)]
    calc
      _ ≤ (10*exp ((j:ℝ)/10))*exp (-3*(j:ℝ)/10) := mul_le_mul_of_nonneg_right h1 (exp_nonneg _)
      _ = 10*(exp (-(1:ℝ)/5))^j := by rw [mul_assoc,← exp_add,← exp_nat_mul]; congr 2 <;> ring
      _ ≤ _ := by gcongr
  have hbound (j : ℕ) : ∑ z ∈ W j, mellinMassTerm χ δ z ≤ A*(5/6:ℝ)^j := by
    have hs := tail_shifted_unit_count χ hχ T hT j (W j) (hwindow j)
    change _ ≤ 1000*((j:ℝ)+1)*L at hs
    let m := fun z : ℂ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) z : ℝ)
    calc
      _ ≤ ∑ z ∈ W j, m z * exp (-3*(T+j)/10) := by
        apply Finset.sum_le_sum
        intro z hz
        obtain ⟨_,ht,_⟩ := hwindow j z hz
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        refine (hdec z (Finset.mem_filter.mp hz).1).trans ?_
        exact exp_le_exp.mpr (by linarith)
      _ = (∑ z ∈ W j, m z)*exp (-3*(T+j)/10) := (Finset.sum_mul ..).symm
      _ ≤ (1000*((j:ℝ)+1)*L)*exp (-3*(T+j)/10) := mul_le_mul_of_nonneg_right hs (exp_nonneg _)
      _ = 1000*exp (-3*T/10)*L*(((j:ℝ)+1)*exp (-3*(j:ℝ)/10)) := by
        rw [show -3*(T+(j:ℝ))/10 = -3*T/10 + -3*(j:ℝ)/10 by ring,exp_add]; ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (hrate j) (show 0 ≤ 1000*exp (-3*T/10)*L by positivity)
        dsimp [A]; linarith only [h]
  have hsum : ∑ z ∈ S, mellinMassTerm χ δ z ≤ 60000 * exp (-3*T/10)*L := by
    rw [← Finset.sum_fiberwise_of_maps_to (t:=J) (fun _ => Finset.mem_image_of_mem k) (mellinMassTerm χ δ)]
    apply (Finset.sum_le_sum (fun j _ => hbound j)).trans
    rw [← Finset.mul_sum]
    have hg := (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (5/6:ℝ)) (by norm_num)).summable.sum_le_tsum J
      (fun j _ => pow_nonneg (by norm_num : 0 ≤ (5/6:ℝ)) j)
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hg
    norm_num at hg
    have h := mul_le_mul_of_nonneg_left hg (show 0 ≤ A by dsimp [A]; positivity)
    dsimp [A] at h ⊢
    linarith only [h]
  have hexp : 60000 * exp (-3*T/10) ≤ exp (-0.1598*T) := by
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/2)
      (by linarith [exp_one_gt_d9] : (5/2:ℝ) ≤ exp 1) 13
    rw [exp_one_pow] at he
    norm_num at he
    calc
      _ ≤ exp 13 * exp (-3*T/10) := mul_le_mul_of_nonneg_right (by linarith) (exp_nonneg _)
      _ = exp (13-3*T/10) := by rw [← exp_add]; congr 1; ring
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  have hlower := tail_exp_integral_lower_at_cutoff q T hT
  change exp (-0.1598*T)*L/(0.1598*(2*π)) ≤ _ at hlower
  apply (hsum.trans (mul_le_mul_of_nonneg_right hexp hL)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hlower (by norm_num : (0:ℝ) ≤ 4.226))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left (by linarith [pi_lt_four] : 0.1598*(2*π) ≤ 4.226)
    (mul_nonneg (exp_nonneg (-0.1598*T)) hL)
  linarith only [this]

open LeanLab.HardyLittlewood1923 in
/-- LEAF. Class MEDIUM. P0014 page 41, displays 4.33 to 4.35.
At zero shift the actual Mellin mass of any finite set of high strip zeros
fits in the exponential integral budget. No low zero check is needed. -/
theorem tail_finite_mass_zero_shift {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (T : ℝ) (hT : 100 ≤ T) (S : Finset ℂ)
    (hS : ∀ z ∈ S, U1479.IsNTZero χ z ∧ T < |z.im|) :
    ∑ z ∈ S, mellinMassTerm χ 0 z ≤ 4.226 * TailIntegral123.expTailIntegral q T := by
  apply tail_finite_mass_of_three_tenths χ hχ 0 T hT S hS
  intro z hz
  obtain ⟨hr, ht⟩ := hS z hz
  refine (tail_zero_shift_half_rate z hr.2.1.le hr.2.2.le (hT.trans ht.le)).trans ?_
  apply exp_le_exp.mpr
  linarith [abs_nonneg z.im]

open MeasureTheory Filter Set in
/-- LEAF. Class EASY. P0014 page 26 before display 3.66 and page 41 display 4.33.
On the sector from zero to pi over six the quadratic Gaussian absorbs
the linear phase for either sign of the shift. -/
theorem tail_sector_majorant (δ x φ : ℝ) (s : ℂ) (hφ : φ ∈ Icc 0 (π/6)) :
    ‖Ray640.logKernel δ s (x + (φ : ℂ) * Complex.I)‖ ≤
      exp (-s.im*φ + 2*(π*δ)^2) *
        (exp (s.re*x) * exp (-(1/8:ℝ)*(exp x)^2)) := by
  rw [Ray640.logKernel_norm, ← exp_add, ← exp_add]
  apply exp_le_exp.mpr
  have hc : 1/2 ≤ cos (2*φ) := by
    rw [← cos_pi_div_three]
    apply cos_le_cos_of_nonneg_of_le_pi <;> linarith [hφ.1,hφ.2,pi_pos]
  have hs : |sin φ| ≤ 1/2 := by
    rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2,pi_pos])), ← sin_pi_div_six]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [hφ.1,pi_pos]) (by linarith [pi_pos]) hφ.2
  have hd : -(δ * sin φ) ≤ |δ| * (1/2) := by
    calc
      _ ≤ |δ * sin φ| := neg_le_abs _
      _ = |δ| * |sin φ| := abs_mul ..
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
  have hp := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*π*exp x by positivity)
  have hsq := sq_nonneg (exp x - 4*(π*|δ|))
  rw [show exp (2*x) = (exp x)^2 by rw [two_mul,exp_add,pow_two]]
  nlinarith only [hp,mul_le_mul_of_nonneg_right hc (sq_nonneg (exp x)),hsq,
    show (π*|δ|)^2 = (π*δ)^2 by simp only [mul_pow,sq_abs]]

open MeasureTheory Filter Set in
open scoped Topology in
/-- LEAF. Class MEDIUM. P0014 page 26 before display 3.66 and page 41 display 4.33.
The Mellin integral on the ray at pi over six has an explicit Gaussian
moment bound for either sign of the shift and positive height. -/
theorem tail_fixed_ray_moment (δ : ℝ) (s : ℂ) (hσ : 0 < s.re) (ht : 0 ≤ s.im) :
    ‖gaussianMellin δ s‖ ≤ exp (-s.im*(π/6) + 2*(π*δ)^2) *
      ((1/2:ℝ) * 8 ^ (s.re/2) * Gamma (s.re/2)) := by
  let θ := π/6
  let K := 2*(π*δ)^2
  let f := fun x : ℝ => exp (s.re*x) * exp (-(1/8:ℝ)*(exp x)^2)
  let g := fun r : ℝ => r^(s.re-1) * exp (-(1/8:ℝ)*r^2)
  have hg : IntegrableOn g (Ioi 0) := by
    apply (integrableOn_rpow_mul_exp_neg_mul_sq (b := (1/8:ℝ)) (by norm_num)
      (s := s.re-1) (by linarith)).congr_fun _ measurableSet_Ioi
    intro x _; rfl
  have hfg : f = fun x : ℝ => exp x • g (exp x) := by
    funext x; dsimp [f,g]; rw [← mul_assoc, ← exp_mul]
    congr 1
    rw [← exp_add]
    congr 1
    ring
  have hf : Integrable f := by rw [hfg]; exact (integrable_comp_exp _).mpr hg
  have hI : (∫ x, f x) = 1/2 * 8^(s.re/2) * Gamma (s.re/2) := by
    rw [hfg,integral_comp_exp]
    convert Decomp511b.gaussian_power_moment s.re (1/8) hσ (by norm_num) using 1 <;> try with_reducible_and_instances rfl
    · congr 1; funext x; dsimp [g]; congr 2 <;> ring
    · norm_num
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hmajor (x φ : ℝ) (hφ : φ ∈ Icc 0 θ) :
      ‖Ray640.logKernel δ s (x + (φ : ℂ)*Complex.I)‖ ≤ exp K * f x := by
    refine (tail_sector_majorant δ x φ s hφ).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply exp_le_exp.mpr; dsimp [K]; nlinarith only [mul_nonneg ht hφ.1]
  have hrot : Integrable (fun x : ℝ => Ray640.logKernel δ s (x + (θ:ℂ)*Complex.I)) :=
    (hf.const_mul (exp K)).mono' (by unfold Ray640.logKernel; fun_prop) (ae_of_all _ fun x => hmajor x θ ⟨hθ, le_rfl⟩)
  have hreal : Integrable (fun x : ℝ => Ray640.logKernel δ s x) := by
    simp_rw [Ray640.logarithmic_real_pullback]
    exact (integrable_comp_exp _).mpr (Decomp511b.twisted_mellin_integrable δ s hσ)
  have hf_top : Tendsto f atTop (𝓝 0) := by
    have he : Tendsto (fun t : ℝ => exp (-(1/2:ℝ)*t)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    have hh := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (by norm_num : (0:ℝ)<1/8) s.re).tendsto_zero_of_tendsto he
    convert hh.comp tendsto_exp_atTop using 1 <;> try with_reducible_and_instances rfl
    funext x; dsimp [f]; rw [← exp_mul]; congr 2 <;> ring
  have hf_bot : Tendsto f atBot (𝓝 0) := by
    apply squeeze_zero (fun x => by dsimp [f]; positivity) (fun x => ?_)
      (tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atBot hσ tendsto_id))
    exact mul_le_of_le_one_right (exp_nonneg _) (exp_le_one_iff.mpr (by nlinarith [sq_nonneg (exp x)]))
  let arc := fun x : ℝ => ∫ φ : ℝ in 0..θ, Ray640.logKernel δ s (x+(φ:ℂ)*Complex.I)
  have harc (l : Filter ℝ) (hh : Tendsto f l (𝓝 0)) : Tendsto arc l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun x => norm_nonneg _) _ (by simpa using (hh.const_mul (exp K)).mul_const θ)
    intro x
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=θ) (C:=exp K*f x)
      (fun φ hh => hmajor x φ ⟨(uIoc_of_le hθ ▸ hh).1.le, (uIoc_of_le hθ ▸ hh).2⟩)
    simpa [arc, abs_of_nonneg hθ] using h
  have hl := (intervalIntegral_tendsto_integral hreal tendsto_neg_atTop_atBot tendsto_id).sub
    (intervalIntegral_tendsto_integral hrot tendsto_neg_atTop_atBot tendsto_id)
  have hr := (((harc atBot hf_bot).comp tendsto_neg_atTop_atBot).const_mul Complex.I).sub
    ((harc atTop hf_top).const_mul Complex.I)
  have heq (R : ℝ) := Ray640.logarithmic_rectangle δ θ (-R) R s
  simp only [Function.comp_def, arc, Complex.ofReal_neg] at hr
  simp only [Complex.ofReal_neg] at heq
  simp_rw [← heq] at hr
  have hh := tendsto_nhds_unique hl hr
  simp only [mul_zero,sub_zero,sub_eq_zero] at hh
  simp_rw [Ray640.logarithmic_real_pullback] at hh
  rw [integral_comp_exp (fun t : ℝ => (t : ℂ)^(s-1) • ((exp (-t^2/2):ℂ)*LeanLab.HelfgottArcs.e (δ*t)))] at hh
  change (∫ t in Ioi 0, _) = _ at hh
  rw [show gaussianMellin δ s = _ from hh]
  have hb := norm_integral_le_of_norm_le (hf.const_mul (exp (-s.im*θ + K)))
    (ae_of_all _ fun x => tail_sector_majorant δ x θ s ⟨hθ,le_rfl⟩)
  rw [integral_const_mul,hI] at hb
  exact hb

/-- LEAF. Class MEDIUM. P0014 pages 26 and 41, displays 3.66 to 3.67 and 4.33.
At heights at least one hundred and at least one hundred times the shift squared, the
actual Mellin transform in the open strip decays at rate three tenths. -/
theorem tail_small_shift_three_tenths (δ : ℝ) (s : ℂ) (h0 : 0 < s.re) (h1 : s.re ≤ 1)
    (ht : 100 ≤ |s.im|) (hδ : 100*δ^2 ≤ |s.im|) :
    ‖gaussianMellin δ s‖ ≤ exp (-3*|s.im|/10) := by
  have pos (d : ℝ) (z : ℂ) (hr : 0 < z.re) (hr' : z.re ≤ 1) (ht' : 100 ≤ z.im)
      (hd : 100*d^2 ≤ z.im) : ‖gaussianMellin d z‖ ≤ exp (-3*z.im/10) := by
    let a := 2*π*|d|
    let K := 2*(π*d)^2
    let E := exp (-z.im*(π/6)+K)
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hK : K ≤ 0.2*z.im := by
      have hp := mul_le_mul_of_nonneg_right (show π^2 ≤ 10 by nlinarith [pi_lt_d2,pi_pos]) (sq_nonneg d)
      dsimp [K]; nlinarith only [hp,hd,sq_nonneg d]
    have hz : z.im ≤ ‖z‖ := Complex.im_le_norm _
    have hscale : 64*(1+a) ≤ 8*z.im := by
      have ha' : a ≤ 8*|d| := by dsimp [a]; gcongr; linarith [pi_lt_four]
      have he := sq_nonneg (10*|d|-10)
      rw [show (10*|d|-10)^2 = 100*d^2 - 200*|d| + 100 by ring_nf; rw [sq_abs]] at he
      linarith
    have hE : 0 ≤ E := exp_nonneg _
    have raised (w : ℂ) (hw : w.im = z.im) (hl : 1 ≤ w.re) (hu : w.re ≤ 3) :
        ‖gaussianMellin d w‖ ≤ 64*E := by
      have hm := tail_fixed_ray_moment d w (by linarith) (by linarith)
      rw [hw] at hm
      have hG := convexOn_Gamma.le_max_of_mem_Icc
        (by norm_num : (1/2:ℝ) ∈ Set.Ioi 0) (by norm_num : (2:ℝ) ∈ Set.Ioi 0)
        (show w.re/2 ∈ Set.Icc (1/2:ℝ) 2 from ⟨by linarith,by linarith⟩)
      have hΓ : Gamma (w.re/2) ≤ 2 := by
        rw [Gamma_one_half_eq,Gamma_two] at hG
        exact hG.trans (max_le (sqrt_le_iff.mpr ⟨by norm_num, by linarith [pi_lt_four]⟩) (by norm_num))
      have hp : (8:ℝ)^(w.re/2) ≤ 64 := by
        calc _ ≤ (8:ℝ)^(2:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
             _ = _ := by norm_num
      have hc : 1/2*(8:ℝ)^(w.re/2)*Gamma (w.re/2) ≤ 64 := by
        calc _ ≤ (1/2:ℝ)*64*2 := by gcongr
             _ = _ := by norm_num
      apply hm.trans
      change E*_ ≤ 64*E
      rw [mul_comm 64 E]
      exact mul_le_mul_of_nonneg_left hc hE
    have h2 := raised (z+2) (by simp) (by simp; linarith) (by simp; linarith)
    have h1' := raised (z+1) (by simp) (by simp; linarith) (by simp; linarith)
    have he := Decomp511b.twisted_recurrence_norm d z hr
    have hb : ‖gaussianMellin d z‖ ≤ 8*E := by
      apply he.trans
      apply (div_le_iff₀ (by linarith : 0 < ‖z‖)).mpr
      change ‖gaussianMellin d (z+2)‖ + a * ‖gaussianMellin d (z+1)‖ ≤ _
      nlinarith only [h2,mul_le_mul_of_nonneg_left h1' ha,mul_le_mul_of_nonneg_right hscale hE,
        mul_le_mul_of_nonneg_right hz hE]
    apply hb.trans
    calc
      _ ≤ exp (2.1)*E := by
        apply mul_le_mul_of_nonneg_right _ hE
        have hx := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7) (by linarith [exp_one_gt_d9] : 2.7 ≤ exp 1) 2
        rw [exp_one_pow] at hx
        rw [show (2.1:ℝ) = 2 + 0.1 by norm_num, exp_add]
        norm_num at hx
        nlinarith only [mul_le_mul_of_nonneg_right (add_one_le_exp (0.1:ℝ)) (exp_nonneg 2),hx]
      _ = exp (2.1-z.im*(π/6)+K) := by dsimp [E]; rw [← exp_add]; congr 1; ring
      _ ≤ _ := by
        apply exp_le_exp.mpr
        nlinarith only [hK,ht',mul_le_mul_of_nonneg_right pi_gt_d2.le (show 0 ≤ z.im by linarith)]
  rcases le_total 0 s.im with hp | hn
  · rw [abs_of_nonneg hp] at ht hδ ⊢
    exact pos δ s h0 h1 ht hδ
  · have h := pos (-δ) (starRingEnd ℂ s) (by simpa) (by simpa) (by simpa [abs_of_nonpos hn] using ht)
      (by simpa [abs_of_nonpos hn] using hδ)
    rw [← Decomp511b.twisted_mellin_conjugate] at h
    simpa [abs_of_nonpos hn] using h

open Classical in
/-- LEAF. Class MEDIUM. P0014 page 41 displays 4.33 to 4.35.
Above the maximum of one hundred and one hundred times the shift squared, the total
Mellin mass fits into the exponential integral alone. -/
theorem tail_mass_small_shift {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ) (hT : 100 ≤ T) (hd : 100*δ^2 ≤ T) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} => mellinMassTerm χ δ ρ.val) ∧
      (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}, mellinMassTerm χ δ ρ.val) ≤
          4.226 * TailIntegral123.expTailIntegral q T := by
  apply (tail_mass_iff_height_windows χ δ T _).mpr
  intro n
  let S := (ZeroCount1623.stripZeros_finite χ n).toFinset.filter (fun z => T < |z.im|)
  have hm (z : ℂ) (hz : z ∈ S) : LeanLab.HardyLittlewood1923.U1479.IsNTZero χ z ∧ T < |z.im| := by
    obtain ⟨h0, h1⟩ := Finset.mem_filter.mp hz
    have h := (ZeroCount1623.stripZeros_finite χ n).mem_toFinset.mp h0
    exact ⟨⟨h.1,h.2.1,h.2.2.1⟩,h1⟩
  apply tail_finite_mass_of_three_tenths χ hχ δ T hT S hm
  intro z hz
  obtain ⟨hr, ht⟩ := hm z hz
  exact tail_small_shift_three_tenths δ z hr.2.1 hr.2.2.le (hT.trans ht.le) (hd.trans ht.le)

set_option maxHeartbeats 900000 in
open Classical in
/-- LEAF. Class EASY. P0014 page 41 display 4.33.
For every cutoff and shift the sum of the absolute Mellin values over
the zeros with analytic multiplicities is summable. -/
theorem tail_mass_summable_all_shifts {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} => mellinMassTerm χ δ ρ.val) := by
  let U := max 100 (100*δ^2)
  let n := ⌈U⌉₊
  have hu : U ≤ n := Nat.le_ceil _
  have hsum := (tail_mass_small_shift χ hχ δ U (le_max_left ..) (le_max_right ..)).1
  let F := (ZeroCount1623.stripZeros_finite χ n).toFinset
  let I := {z : ℂ // DirichletCharacter.LFunction χ z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ T < |z.im|}
  let J := {z : ℂ // DirichletCharacter.LFunction χ z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ U < |z.im|}
  change Summable (fun z : J => mellinMassTerm χ δ z.val) at hsum
  let f := fun z : I => mellinMassTerm χ δ z.val
  let low := {z : I | |z.val.im| ≤ U}
  apply (summable_subtype_and_compl (f := f) (s := low)).mp
  constructor
  · let e : low ↪ F := ⟨fun z => ⟨z.val.val,
        (ZeroCount1623.stripZeros_finite χ n).mem_toFinset.mpr
          ⟨z.val.property.1,z.val.property.2.1,z.val.property.2.2.1,z.property.trans hu⟩⟩,
      fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : F => (z : ℂ)) h))⟩
    have := Finite.of_injective _ e.injective
    exact Summable.of_finite
  · let e : (lowᶜ : Set I) ↪ J := ⟨fun z =>
        ⟨z.val.val,z.val.property.1,z.val.property.2.1,z.val.property.2.2.1,lt_of_not_ge z.property⟩,
      fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : J => (z : ℂ)) h))⟩
    change Summable ((fun z : J => mellinMassTerm χ δ z.val) ∘ e)
    exact hsum.comp_injective e.injective

open Classical MeasureTheory Filter Set in
open scoped Topology in
/-- LEAF. Class MEDIUM. P0014 page 41 displays 4.33 to 4.36.
A closed tail budget holds exactly when every positive relaxation has a
finite height certificate including the proved upper bound for its remainder. -/
theorem tail_mass_iff_finite_enclosures {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T B : ℝ) :
    (Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} => mellinMassTerm χ δ ρ.val) ∧
      (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}, mellinMassTerm χ δ ρ.val) ≤ B) ↔
      ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, max 100 (100*δ^2) ≤ (n:ℝ) ∧
        (∑ ρ ∈ (ZeroCount1623.stripZeros_finite χ n).toFinset.filter
          (fun ρ => T < |ρ.im|), mellinMassTerm χ δ ρ) +
            4.329 * log ((q:ℝ)*n/(2*π)) * exp (-0.1598*(n:ℝ)) < B+ε := by
  rw [tail_mass_iff_height_windows]
  let W (t : ℝ) (n : ℕ) := (ZeroCount1623.stripZeros_finite χ n).toFinset.filter
    (fun z => t < |z.im|)
  have hm (t : ℝ) (n : ℕ) (z : ℂ) : z ∈ W t n ↔
      (DirichletCharacter.LFunction χ z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ n) ∧
      t < |z.im| := by simp [W, ZeroCount1623.stripZeros]
  have hnon (z : ℂ) : 0 ≤ mellinMassTerm χ δ z := by unfold mellinMassTerm; positivity
  have hlog (n : ℕ) (hn : 100 ≤ (n:ℝ)) :
      0 ≤ log ((q:ℝ)*n/(2*π)) ∧ log ((q:ℝ)*n/(2*π)) ≤ (q:ℝ)*n := by
    have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    have hqn : 0 ≤ (q:ℝ)*n := by positivity
    have hpos : 0 < (q:ℝ)*n/(2*π) := by positivity
    constructor
    · apply log_nonneg
      rw [le_div_iff₀ (by positivity),one_mul]
      nlinarith [pi_lt_four,mul_nonneg (sub_nonneg.mpr hq) (Nat.cast_nonneg (α:=ℝ) n)]
    · have hdiv : (q:ℝ)*n/(2*π) ≤ (q:ℝ)*n :=
        div_le_self hqn (by linarith [pi_gt_three])
      linarith [log_le_sub_one_of_pos hpos]
  constructor
  · intro h ε he
    have ht : Tendsto (fun n : ℕ => (n:ℝ)*exp (-0.1598*(n:ℝ))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 0.1598 (by norm_num)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
    have hu := ht.const_mul (4.329*(q:ℝ))
    rw [mul_zero] at hu
    obtain ⟨n, hn, hd⟩ := ((hu.eventually_lt_const he).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop (max 100 (100*δ^2)))).exists
    refine ⟨n, hd, add_lt_add_of_le_of_lt (h n) ?_⟩
    have hl := (hlog n ((le_max_left ..).trans hd)).2
    apply lt_of_le_of_lt _ hn
    calc
      _ ≤ 4.329 * ((q:ℝ)*n) * exp (-0.1598*(n:ℝ)) := by gcongr
      _ = _ := by ring
  · intro h m
    apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨n,hn,hc⟩ := h ε he
    let p := fun z : ℂ => |z.im| ≤ n
    have hlo : (W T m).filter p ⊆ W T n := by
      intro z hz
      obtain ⟨hz,hp⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz,ht⟩ := (hm T m z).mp hz
      exact (hm T n z).mpr ⟨⟨hz.1,hz.2.1,hz.2.2.1,hp⟩,ht⟩
    have hhi : (W T m).filter (fun z => ¬p z) ⊆ W n m := by
      intro z hz
      obtain ⟨hz,hp⟩ := Finset.mem_filter.mp hz
      exact (hm n m z).mpr ⟨((hm T m z).mp hz).1,lt_of_not_ge hp⟩
    have hl := Finset.sum_le_sum_of_subset_of_nonneg hlo (fun z _ _ => hnon z)
    have hh := Finset.sum_le_sum_of_subset_of_nonneg hhi (fun z _ _ => hnon z)
    have hr := (tail_mass_iff_height_windows χ δ n _).mp (tail_mass_small_shift χ hχ δ n
      ((le_max_left ..).trans hn) ((le_max_right ..).trans hn)) m
    change (∑ z ∈ W T m, mellinMassTerm χ δ z) ≤ _
    rw [← Finset.sum_filter_add_sum_filter_not (W T m) p]
    have hexp := TailIntegral123.exp_integral_bound q n ((le_max_left ..).trans hn)
    have hnum : 4.226 * TailIntegral123.expTailIntegral q n ≤
        4.329 * log ((q:ℝ)*n/(2*π)) * exp (-0.1598*(n:ℝ)) := by
      have hp := mul_nonneg (hlog n ((le_max_left ..).trans hn)).1 (exp_nonneg (-0.1598*(n:ℝ)))
      nlinarith only [hexp,hp]
    exact (add_le_add hl ((hh.trans hr).trans hnum)).trans hc.le

open LeanLab.HardyLittlewood1923 in
/-- PROVED. P0014 page 10 display 3.3 and page 41 displays 4.33 to 4.35.
At positive shift the upper half-plane zero window contributes at most
10 to the minus 6 times the exponential tail integral. -/
theorem tail_window_same_sign_mass_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ) (hδ : 0 < δ) (hT : max (4 * π ^ 2 * δ) 100 ≤ T)
    (S : Finset ℂ) (hS : ∀ z ∈ S, U1479.IsNTZero χ z ∧ T < |z.im| ∧ 0 ≤ z.im) :
    ∑ z ∈ S, mellinMassTerm χ δ z ≤ (1 / 10 ^ 6 : ℝ) * TailIntegral123.expTailIntegral q T := by
  classical
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hTd : 4 * π ^ 2 * δ ≤ T := (le_max_left _ _).trans hT
  let L := log ((q : ℝ) * T / (2 * π))
  let A := 10000 * exp (-3 * T / 10) * L
  let k := fun z : ℂ => ⌊|z.im| - T⌋₊
  let J := S.image k
  let W := fun j : ℕ => S.filter (fun z => k z = j)
  let m := fun z : ℂ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) z : ℝ)
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hL : 0 ≤ L := by
    apply log_nonneg
    rw [le_div_iff₀ (by positivity), one_mul]
    nlinarith [pi_lt_four, mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ T by linarith)]
  have hwindow (j : ℕ) (z : ℂ) (hz : z ∈ W j) :
      U1479.IsNTZero χ z ∧ T + j ≤ |z.im| ∧ |z.im| ≤ T + j + 1 := by
    obtain ⟨hm, hk⟩ := Finset.mem_filter.mp hz
    obtain ⟨hr, ht, _⟩ := hS z hm
    have lo := Nat.floor_le (sub_nonneg.mpr ht.le)
    have hi := Nat.lt_floor_add_one (|z.im| - T)
    change ⌊|z.im| - T⌋₊ = j at hk
    rw [hk] at lo hi
    exact ⟨hr, by linarith, by linarith⟩
  have hrate (j : ℕ) : ((j : ℝ) + 1) * exp (-3 * (j : ℝ) / 10) ≤ 10 * (5 / 6 : ℝ) ^ j := by
    have hj := add_one_le_exp ((j : ℝ) / 10)
    have h1 : (j : ℝ) + 1 ≤ 10 * exp ((j : ℝ) / 10) := by linarith
    have h2 : exp (-(1 : ℝ) / 5) ≤ 5 / 6 := by
      rw [show -(1 : ℝ) / 5 = -(1 / 5) by ring, exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
      linarith [add_one_le_exp (1 / 5 : ℝ)]
    calc
      _ ≤ (10 * exp ((j : ℝ) / 10)) * exp (-3 * (j : ℝ) / 10) :=
        mul_le_mul_of_nonneg_right h1 (exp_nonneg _)
      _ = 10 * (exp (-(1 : ℝ) / 5)) ^ j := by
        rw [mul_assoc, ← exp_add, ← exp_nat_mul]; congr 2 <;> ring
      _ ≤ _ := by gcongr
  have hbound (j : ℕ) : ∑ z ∈ W j, m z * exp (-3 * |z.im| / 10) ≤ A * (5 / 6 : ℝ) ^ j := by
    have hs := tail_shifted_unit_count χ hχ T hT100 j (W j) (hwindow j)
    change _ ≤ 1000 * ((j : ℝ) + 1) * L at hs
    calc
      _ ≤ ∑ z ∈ W j, m z * exp (-3 * (T + j) / 10) := by
        apply Finset.sum_le_sum
        intro z hz
        obtain ⟨_, ht, _⟩ := hwindow j z hz
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg _)
      _ = (∑ z ∈ W j, m z) * exp (-3 * (T + j) / 10) := (Finset.sum_mul ..).symm
      _ ≤ (1000 * ((j : ℝ) + 1) * L) * exp (-3 * (T + j) / 10) :=
        mul_le_mul_of_nonneg_right hs (exp_nonneg _)
      _ = 1000 * exp (-3 * T / 10) * L * (((j : ℝ) + 1) * exp (-3 * (j : ℝ) / 10)) := by
        rw [show -3 * (T + (j : ℝ)) / 10 = -3 * T / 10 + -3 * (j : ℝ) / 10 by ring, exp_add]; ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (hrate j) (show 0 ≤ 1000 * exp (-3 * T / 10) * L by positivity)
        dsimp [A]; linarith only [h]
  have hsum : ∑ z ∈ S, m z * exp (-3 * |z.im| / 10) ≤ 60000 * exp (-3 * T / 10) * L := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := J) (fun _ => Finset.mem_image_of_mem k)
      (fun z => m z * exp (-3 * |z.im| / 10))]
    apply (Finset.sum_le_sum (fun j _ => hbound j)).trans
    rw [← Finset.mul_sum]
    have hg := (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (5 / 6 : ℝ)) (by norm_num)).summable.sum_le_tsum J
      (fun j _ => pow_nonneg (by norm_num : 0 ≤ (5 / 6 : ℝ)) j)
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hg
    norm_num at hg
    have h := mul_le_mul_of_nonneg_left hg (show 0 ≤ A by dsimp [A]; positivity)
    dsimp [A] at h ⊢
    linarith only [h]
  have hexp : 60000 * exp (-3 * T / 10) ≤ exp (-0.1598 * T) := by
    have he := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 2)
      (by linarith [exp_one_gt_d9] : (5 / 2 : ℝ) ≤ exp 1) 13
    rw [exp_one_pow] at he
    norm_num at he
    calc
      _ ≤ exp 13 * exp (-3 * T / 10) := mul_le_mul_of_nonneg_right (by linarith) (exp_nonneg _)
      _ = exp (13 - 3 * T / 10) := by rw [← exp_add]; congr 1; ring
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  have hlower := tail_exp_integral_lower_at_cutoff q T hT100
  change exp (-0.1598 * T) * L / (0.1598 * (2 * π)) ≤ _ at hlower
  have hbase : ∑ z ∈ S, m z * exp (-3 * |z.im| / 10) ≤ 4.226 * TailIntegral123.expTailIntegral q T := by
    apply (hsum.trans (mul_le_mul_of_nonneg_right hexp hL)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hlower (by norm_num : (0 : ℝ) ≤ 4.226))
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left (by linarith [pi_lt_four] : 0.1598 * (2 * π) ≤ 4.226)
      (mul_nonneg (exp_nonneg (-0.1598 * T)) hL)
    linarith only [this]
  have hpt : ∑ z ∈ S, mellinMassTerm χ δ z ≤
      (1 / 10 ^ 7 : ℝ) * ∑ z ∈ S, m z * exp (-3 * |z.im| / 10) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z hz
    obtain ⟨hr, ht, hnn⟩ := hS z hz
    have him : 0 < z.im := by
      have habs : z.im = |z.im| := (abs_of_nonneg hnn).symm
      linarith
    have hdec := tail_window_same_sign_pointwise δ z hr.2.1.le hr.2.2.le hδ him
      (hT100.trans ht.le) (hTd.trans ht.le)
    have hm := mul_le_mul_of_nonneg_left hdec (Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt (DirichletCharacter.LFunction χ) z))
    change m z * ‖gaussianMellin δ z‖ ≤ _
    linarith only [hm]
  have hI0 : 0 ≤ TailIntegral123.expTailIntegral q T :=
    (div_nonneg (mul_nonneg (exp_nonneg _) hL) (by positivity)).trans hlower
  calc
    ∑ z ∈ S, mellinMassTerm χ δ z
        ≤ (1 / 10 ^ 7 : ℝ) * ∑ z ∈ S, m z * exp (-3 * |z.im| / 10) := hpt
    _ ≤ (1 / 10 ^ 7 : ℝ) * (4.226 * TailIntegral123.expTailIntegral q T) :=
        mul_le_mul_of_nonneg_left hbase (by norm_num)
    _ ≤ (1 / 10 ^ 6 : ℝ) * TailIntegral123.expTailIntegral q T := by nlinarith only [hI0]

end LeanLab.HelfgottMajor.SplitGaussian123
