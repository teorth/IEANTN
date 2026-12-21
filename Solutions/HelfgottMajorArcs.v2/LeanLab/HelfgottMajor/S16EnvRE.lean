module

public import LeanLab.HelfgottMajor.S16EnvMono

/-!
S16 large side unit, step CLOUD-S16-large-envre, built on branch large-envmono-p10. Proof of the
MEDIUM LEAF `S16EnvMono.rE_mono`: r E(r) is nondecreasing on r > 0, E of book Part IV draft of
2020-04-01, display 15.2, the content of "E is increasing" used in the proof of Lemma 16.14,
page 438.

Route, AI written: with u = upsilon(r), s = sqrt(u^2 - 1) and x = arctan s one has r = 2 u s,
cos x = 1/u, sin x = s/u, arccos(1/u) = x, so r E(r) = u s x - u + 1 = g(x) + 1 with
g(x) = (x sin x - cos x) / cos^2 x. The derivative of g is
x cos x (cos^2 x + 2 sin^2 x) / cos^4 x >= 0 on [0, pi/2), and x is monotone in r.

AI wrote this Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor.S16EnvRE
open Real

/-- Auxiliary, private: g(x) = (x sin x - cos x) / cos^2 x, the function with
r E(r) = g(arctan sqrt(upsilon(r)^2 - 1)) + 1 for E and upsilon of book displays 15.2 and 15.3. -/
private noncomputable def g (x : ℝ) : ℝ := (x * sin x - cos x) / cos x ^ 2

private theorem g_hasDeriv {x : ℝ} (hc : 0 < cos x) :
    HasDerivAt g (((1 * sin x + x * cos x - -sin x) * cos x ^ 2 -
      (x * sin x - cos x) * (2 * cos x ^ (2 - 1) * -sin x)) / (cos x ^ 2) ^ 2) x := by
  unfold g
  exact ((((hasDerivAt_id x).mul (hasDerivAt_sin x)).sub (hasDerivAt_cos x)).div
    ((hasDerivAt_cos x).pow 2) (by positivity))

private theorem g_mono : MonotoneOn g (Set.Ico 0 (π / 2)) := by
  have hcos : ∀ x ∈ Set.Ico (0 : ℝ) (π / 2), 0 < cos x := fun x hx =>
    cos_pos_of_mem_Ioo ⟨by have := pi_pos; linarith [hx.1], hx.2⟩
  apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
  · intro x hx
    exact (g_hasDeriv (hcos x hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    exact (g_hasDeriv (hcos x ⟨hx.1.le, hx.2⟩)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    have hc := hcos x ⟨hx.1.le, hx.2⟩
    rw [(g_hasDeriv hc).deriv]
    apply div_nonneg _ (by positivity)
    have h1 : (1 * sin x + x * cos x - -sin x) * cos x ^ 2 -
        (x * sin x - cos x) * (2 * cos x ^ (2 - 1) * -sin x) =
        x * cos x * (cos x ^ 2 + 2 * sin x ^ 2) := by
      norm_num
      ring
    rw [h1]
    have := hx.1
    positivity

/-- r E(r) in the angle form: with x = arctan sqrt(upsilon^2 - 1), r E(r) = g(x) + 1. -/
private theorem rE_eq {r : ℝ} (hr : 0 < r) :
    r * BookE.E r = g (arctan √(BookE.ups r ^ 2 - 1)) + 1 := by
  have hu : 1 < BookE.ups r := by
    unfold BookE.ups
    have hw : 1 < √(1 + r ^ 2) := by
      rw [lt_sqrt (by norm_num)]
      nlinarith
    rw [lt_sqrt (by norm_num)]
    linarith
  have hE : BookE.E r = arccos (1 / BookE.ups r) / 2 - (BookE.ups r - 1) / r := rfl
  have hw0 : (0 : ℝ) ≤ √(1 + r ^ 2) := sqrt_nonneg _
  have hw2 : √(1 + r ^ 2) ^ 2 = 1 + r ^ 2 := sq_sqrt (by positivity)
  have hu2 : BookE.ups r ^ 2 = (1 + √(1 + r ^ 2)) / 2 := by
    unfold BookE.ups
    exact sq_sqrt (by positivity)
  generalize BookE.ups r = u at *
  generalize √(1 + r ^ 2) = w at *
  have hs2 : √(u ^ 2 - 1) ^ 2 = u ^ 2 - 1 := sq_sqrt (by nlinarith)
  have hs0 : 0 < √(u ^ 2 - 1) := sqrt_pos.mpr (by nlinarith)
  have hacos : arccos (1 / u) = arctan √(u ^ 2 - 1) := BookE.arccos_inv hu.le
  have hsqu : √(1 + √(u ^ 2 - 1) ^ 2) = u := by
    rw [hs2]
    have : 1 + (u ^ 2 - 1) = u ^ 2 := by ring
    rw [this]
    exact sqrt_sq (by linarith)
  have hsin := Real.sin_arctan √(u ^ 2 - 1)
  have hcos := Real.cos_arctan √(u ^ 2 - 1)
  rw [hsqu] at hsin hcos
  unfold g
  rw [hE, hacos, hsin, hcos]
  generalize arctan √(u ^ 2 - 1) = θ at *
  generalize √(u ^ 2 - 1) = s at *
  have hw : w = 2 * u ^ 2 - 1 := by linarith
  have hrus : r = 2 * u * s := by
    have h1 : r ^ 2 = (2 * u * s) ^ 2 := by
      have : r ^ 2 = w ^ 2 - 1 := by linarith
      rw [this, hw]
      have : (2 * u * s) ^ 2 = 4 * u ^ 2 * s ^ 2 := by ring
      rw [this, hs2]
      ring
    exact (sq_eq_sq₀ hr.le (by positivity)).mp h1
  have hu_pos : 0 < u := by linarith
  rw [hrus]
  field_simp
  ring

/-- PROVED. The exact statement of the MEDIUM LEAF `S16EnvMono.rE_mono`: r E(r) is
nondecreasing on r > 0, book Part IV, display 15.2, used on page 438. -/
theorem rE_mono_S16 {r1 r2 : ℝ} (h1 : 0 < r1) (h : r1 ≤ r2) :
    r1 * BookE.E r1 ≤ r2 * BookE.E r2 := by
  have h2 : 0 < r2 := lt_of_lt_of_le h1 h
  rw [rE_eq h1, rE_eq h2]
  have hmem : ∀ r : ℝ, arctan √(BookE.ups r ^ 2 - 1) ∈ Set.Ico (0 : ℝ) (π / 2) := fun r =>
    ⟨Real.arctan_nonneg.mpr (sqrt_nonneg _), Real.arctan_lt_pi_div_two _⟩
  have hups : BookE.ups r1 ≤ BookE.ups r2 := by
    unfold BookE.ups
    have h2 : r1 ^ 2 ≤ r2 ^ 2 := pow_le_pow_left₀ h1.le h 2
    apply sqrt_le_sqrt
    have h3 : √(1 + r1 ^ 2) ≤ √(1 + r2 ^ 2) := sqrt_le_sqrt (by linarith)
    linarith
  have hu0 : 0 ≤ BookE.ups r1 := sqrt_nonneg _
  have hle : arctan √(BookE.ups r1 ^ 2 - 1) ≤ arctan √(BookE.ups r2 ^ 2 - 1) := by
    apply Real.arctan_strictMono.monotone
    apply sqrt_le_sqrt
    have := pow_le_pow_left₀ hu0 hups 2
    linarith
  have := g_mono (hmem r1) (hmem r2) hle
  linarith

/-- Match check: the proof has exactly the type of the MEDIUM LEAF it proves. -/
example : type_of% @S16EnvMono.rE_mono = type_of% @rE_mono_S16 := rfl

end LeanLab.HelfgottMajor.S16EnvRE

