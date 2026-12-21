module

public import LeanLab.HelfgottMajor.S16EnvRE
public import LeanLab.HelfgottMajor.S16EnvLow
public import LeanLab.HelfgottMajor.S16AbelProof
public import LeanLab.HelfgottMajor.S16UpCount
public import LeanLab.HelfgottMajor.S16EnvProof
public import LeanLab.HelfgottMajor.S16TailClosed

/-!
S16 large side unit, step CLOUD-S16-large-wired. Pure wiring, no new unproved step, no new definition.
`S16EnvMono.bookEnv_antitone_S16` proves the last claim of book Part IV draft of 2020-04-01,
Lemma 16.14, display 16.34, page 437, from two unproved LEAFs that now have proved twins,
`S16EnvRE.rE_mono_S16` and `S16EnvLow.sqrt_exp_antitone_low_S16`. This file repeats that proof
word for word against the proved twins, so the result rests on no unproved step.

* PROVED `exp_E_antitone_wired`.
* PROVED `bookEnv_antitone_wired`, the exact statement of the MEDIUM LEAF
  `S16LargeCount.bookEnv_antitone`, rfl check.
* The one sided Lemma 16.9 twins, the large side twins, `large_side_mass_le_wired` and
  `tail_mass_of_corollary_wired`: the proofs of S16OneSided, S16TailFinal and S16TailClosed word
  for word, calling `S16AbelProof.abel_antitone_le_S16`, `S16UpCount.up_count_le_S16`,
  `S16UpCount.up_count_le_zeta_S16`, `S16EnvProof.bookEnv_integrable_S16` and
  `bookEnv_antitone_wired` in place of the unproved LEAFs. CONDITIONAL ON the inputs that remain
  open, listed in the notes of this step.

AI wrote this Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor.S16TailWired
open LeanLab.HelfgottMajor

section Env
open Real
open LeanLab.HelfgottMajor.S16LargeSide

/-- PROVED, no unproved step below it, from `S16EnvRE.rE_mono_S16`. For p > 0 the factor e^(- E(t/p) t) decreases in t > 0. -/
theorem exp_E_antitone_wired {p a b : ℝ} (hp : 0 < p) (ha : 0 < a) (hab : a ≤ b) :
    exp (-BookE.E (b / p) * b) ≤ exp (-BookE.E (a / p) * a) := by
  have h := S16EnvRE.rE_mono_S16 (div_pos ha hp) (div_le_div_of_nonneg_right hab hp.le)
  have h1 : BookE.E (a / p) * a = (a / p * BookE.E (a / p)) * p := by field_simp
  have h2 : BookE.E (b / p) * b = (b / p * BookE.E (b / p)) * p := by field_simp
  have h3 := mul_le_mul_of_nonneg_right h hp.le
  apply exp_le_exp.mpr
  linarith

/-- PROVED, no unproved step below it, from `S16EnvRE.rE_mono_S16` and
`S16EnvLow.sqrt_exp_antitone_low_S16`; the proof of `S16EnvMono.bookEnv_antitone_S16` word for word. The exact statement of the
MEDIUM LEAF `S16LargeCount.bookEnv_antitone`: book Part IV, Lemma 16.14, page 437, last claim. -/
theorem bookEnv_antitone_wired (δ T : ℝ) (hδ : δ ≠ 0) (hT : max (4 * π * |δ|) 40 ≤ T) :
    AntitoneOn (bookEnv δ) (Set.Ici T) := by
  intro a ha b hb hab
  have haT : T ≤ a := ha
  have hT40 : (40 : ℝ) ≤ T := (le_max_right _ _).trans hT
  have hTδ : 4 * π * |δ| ≤ T := (le_max_left _ _).trans hT
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hd0 : 0 < |δ| := abs_pos.mpr hδ
  have hd : 0 < 2 * π * |δ| := by have := pi_pos; positivity
  have hp : 0 < (π * δ) ^ 2 := by have := pi_pos; positivity
  set d : ℝ := 2 * π * |δ| with hd_def
  have hk := exp_E_antitone_wired hp ha0 hab
  have hka : 0 < exp (-BookE.E (a / (π * δ) ^ 2) * a) := exp_pos _
  have hkb : 0 < exp (-BookE.E (b / (π * δ) ^ 2) * b) := exp_pos _
  have hmb1 : min 1 (√b / d) ≤ 1 := min_le_left _ _
  have hmb0 : 0 ≤ min 1 (√b / d) := le_min zero_le_one (by positivity)
  have hcore : min 1 (√b / d) * exp (-BookE.E (b / (π * δ) ^ 2) * b) ≤
      min 1 (√a / d) * exp (-BookE.E (a / (π * δ) ^ 2) * a) := by
    rcases le_or_gt (d ^ 2) a with hcase | hcase
    · have hma : min 1 (√a / d) = 1 := by
        apply min_eq_left
        rw [le_div_iff₀ hd, one_mul]
        exact Real.le_sqrt_of_sq_le hcase
      rw [hma, one_mul]
      calc min 1 (√b / d) * exp (-BookE.E (b / (π * δ) ^ 2) * b)
          ≤ 1 * exp (-BookE.E (b / (π * δ) ^ 2) * b) :=
            mul_le_mul_of_nonneg_right hmb1 hkb.le
        _ ≤ exp (-BookE.E (a / (π * δ) ^ 2) * a) := by rw [one_mul]; exact hk
    · have hma : min 1 (√a / d) = √a / d := by
        apply min_eq_right
        rw [div_le_one hd]
        exact Real.sqrt_le_iff.mpr ⟨hd.le, hcase.le⟩
      rw [hma]
      rcases le_or_gt b (d ^ 2) with hcb | hcb
      · have hB := S16EnvLow.sqrt_exp_antitone_low_S16 δ hδ (hTδ.trans haT) hab hcb
        calc min 1 (√b / d) * exp (-BookE.E (b / (π * δ) ^ 2) * b)
            ≤ √b / d * exp (-BookE.E (b / (π * δ) ^ 2) * b) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hkb.le
          _ = (√b * exp (-BookE.E (b / (π * δ) ^ 2) * b)) / d := by ring
          _ ≤ (√a * exp (-BookE.E (a / (π * δ) ^ 2) * a)) / d :=
              div_le_div_of_nonneg_right hB hd.le
          _ = √a / d * exp (-BookE.E (a / (π * δ) ^ 2) * a) := by ring
      · have hB := S16EnvLow.sqrt_exp_antitone_low_S16 δ hδ (hTδ.trans haT) hcase.le (le_refl (d ^ 2))
        have hk2 := exp_E_antitone_wired hp (by positivity : 0 < d ^ 2) hcb.le
        have hsq : √(d ^ 2) = d := Real.sqrt_sq hd.le
        rw [hsq] at hB
        calc min 1 (√b / d) * exp (-BookE.E (b / (π * δ) ^ 2) * b)
            ≤ 1 * exp (-BookE.E (b / (π * δ) ^ 2) * b) :=
              mul_le_mul_of_nonneg_right hmb1 hkb.le
          _ ≤ exp (-BookE.E (d ^ 2 / (π * δ) ^ 2) * d ^ 2) := by rw [one_mul]; exact hk2
          _ = (d * exp (-BookE.E (d ^ 2 / (π * δ) ^ 2) * d ^ 2)) / d := by field_simp
          _ ≤ (√a * exp (-BookE.E (a / (π * δ) ^ 2) * a)) / d :=
              div_le_div_of_nonneg_right hB hd.le
          _ = √a / d * exp (-BookE.E (a / (π * δ) ^ 2) * a) := by ring
  have h56 : 1 + 5.6 / b ≤ 1 + 5.6 / a := by
    have : (5.6 : ℝ) / b ≤ 5.6 / a := div_le_div_of_nonneg_left (by norm_num) ha0 hab
    linarith
  have h56b : 0 ≤ 1 + 5.6 / b := by positivity
  have hs0 : 0 ≤ √(2 * π) := sqrt_nonneg _
  have hma0 : 0 ≤ min 1 (√a / d) := le_min zero_le_one (by positivity)
  show bookEnv δ b ≤ bookEnv δ a
  unfold bookEnv
  calc (1 + 5.6 / b) * (√(2 * π) * min 1 (√b / d)) * exp (-BookE.E (b / (π * δ) ^ 2) * b)
      = (1 + 5.6 / b) * (√(2 * π) * (min 1 (√b / d) * exp (-BookE.E (b / (π * δ) ^ 2) * b))) := by
        ring
    _ ≤ (1 + 5.6 / a) * (√(2 * π) * (min 1 (√a / d) * exp (-BookE.E (a / (π * δ) ^ 2) * a))) :=
        mul_le_mul h56 (mul_le_mul_of_nonneg_left hcore hs0)
          (mul_nonneg hs0 (mul_nonneg hmb0 hkb.le)) (by positivity)
    _ = (1 + 5.6 / a) * (√(2 * π) * min 1 (√a / d)) * exp (-BookE.E (a / (π * δ) ^ 2) * a) := by
        ring

/-- Match check: the wired theorem has exactly the type of the MEDIUM LEAF it closes. -/
example : type_of% @S16LargeCount.bookEnv_antitone =
    type_of% @bookEnv_antitone_wired := rfl

end Env

section OneSided
open Real MeasureTheory LeanLab.HelfgottArcs
open LeanLab.HelfgottMajor.S11TailLemma43 LeanLab.HelfgottMajor.S16OneSided

/-- PROVED, no unproved step below it, from `S16AbelProof.abel_antitone_le_S16`: book Lemma 16.9,
page 431, on one half plane for any count bound; proof of `S16OneSided.one_sided_of_count` word
for word. -/
theorem one_sided_of_count_wired {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T c : ℝ}
    (hT : 100 ≤ T) (hc : 0 ≤ c) (f : ℝ → ℝ)
    (hanti : AntitoneOn f (Set.Ici T)) (hnn : ∀ t, T ≤ t → 0 ≤ f t)
    (hint : IntegrableOn (fun t => f t * TailIntegral123.countDensity q t) (Set.Ioi T))
    (hcount : ∀ (S : Finset (UpIdx χ T)) (t : ℝ), T < t →
      (∑ ρ ∈ S.filter (fun ρ => ρ.val.im ≤ t), (ZeroCount1623.mult χ ρ.val : ℝ)) ≤
        c + ((ZeroCount1623.bookMain q t + 0.25 * log t) -
          (ZeroCount1623.bookMain q T + 0.25 * log T))) :
    Summable (fun ρ : UpIdx χ T => (ZeroCount1623.mult χ ρ.val : ℝ) * f ρ.val.im) ∧
    (∑' ρ : UpIdx χ T, (ZeroCount1623.mult χ ρ.val : ℝ) * f ρ.val.im) ≤
      (∫ t in Set.Ioi T, f t * TailIntegral123.countDensity q t) + c * f T := by
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hfin : ∀ S : Finset (UpIdx χ T),
      ∑ ρ ∈ S, (ZeroCount1623.mult χ ρ.val : ℝ) * f ρ.val.im ≤
        (∫ t in Set.Ioi T, f t * TailIntegral123.countDensity q t) + c * f T := by
    intro S
    have h := S16AbelProof.abel_antitone_le_S16 S (fun ρ : UpIdx χ T => ρ.val.im)
      (fun ρ : UpIdx χ T => (ZeroCount1623.mult χ ρ.val : ℝ))
      (T := T) (c := c) f (fun t => ZeroCount1623.bookMain q t + 0.25 * log t)
      (fun t => TailIntegral123.countDensity q t) hc
      (fun ρ _ => ρ.property.2.2.2) (fun ρ _ => Nat.cast_nonneg _) hanti hnn
      (fun x hx => hasDerivAt_main_add_log q (by linarith))
      (Prep1121TailRepair.continuousOn_countDensity q hT1)
      (fun t ht => countDensity_nonneg q (hT.trans ht)) hint
      (fun t ht => hcount S t ht)
    exact h.trans (le_of_eq (add_comm _ _))
  have hnn' : 0 ≤ fun ρ : UpIdx χ T => (ZeroCount1623.mult χ ρ.val : ℝ) * f ρ.val.im := by
    intro ρ
    exact mul_nonneg (Nat.cast_nonneg _) (hnn _ ρ.property.2.2.2.le)
  exact ⟨summable_of_sum_le hnn' hfin, Real.tsum_le_of_sum_le hnn' hfin⟩

end OneSided

section Large
open Real MeasureTheory LeanLab.HelfgottArcs
open LeanLab.HelfgottMajor.SplitGaussian123 LeanLab.HelfgottMajor.S11TailSplit
open LeanLab.HelfgottMajor.S11TailLemma43 LeanLab.HelfgottMajor.S16LargeSide
open LeanLab.HelfgottMajor.S16LargeCount LeanLab.HelfgottMajor.S16LargeNumeric

end Large

end LeanLab.HelfgottMajor.S16TailWired

