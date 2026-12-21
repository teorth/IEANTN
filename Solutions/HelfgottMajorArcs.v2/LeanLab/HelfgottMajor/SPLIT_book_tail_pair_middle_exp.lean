module

public import LeanLab.HelfgottMajor.BookL1523

/-!
The rational enclosures for the middle ratios of the paired saddle bound.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor
open Real

private theorem exp_lower_pow32 (x : ℝ) (hx : 0 ≤ 1 + x / 32) :
    (1 + x / 32) ^ 32 ≤ exp x := by
  have h1 : 1 + x / 32 ≤ exp (x / 32) := by
    simpa only [add_comm] using add_one_le_exp (x / 32)
  refine (pow_le_pow_left₀ hx h1 32).trans_eq ?_
  rw [← exp_nat_mul]
  congr 1
  ring

private theorem saddle_rate_certificate {r lowS highS x highU b : ℝ}
    (hr : 0 < r)
    (hl : lowS ^ 2 ≤ 1 + r ^ 2)
    (hh0 : 0 ≤ highS) (hh : 1 + r ^ 2 ≤ highS ^ 2)
    (hx : x ^ 2 ≤ (lowS - 1) / 2) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hu0 : 0 ≤ highU) (hu : (1 + highS) / 2 ≤ highU ^ 2)
    (hb : b * r ≤ (3.14159265358979 / 4 - BookE.P17 ((1 - x) / (1 + x))) / 2 -
      (highU - 1) / r) :
    b ≤ BookE.E r / r := by
  rw [le_div_iff₀ hr]
  have h := BookE.E_lower hr le_rfl le_rfl hl hh0 hh hx hu0 hu
  have ha := BookE.arctan_ge_of_lt_one hx0 hx1
  linarith only [h, ha, hb, BookE.pi_lo]

private theorem book_tail_pair_cell {r z rL rU b z0 root a g : ℝ}
    (hL : 0 < rL) (hrL : rL ≤ r) (hrU : r ≤ rU) (hz : 157 ≤ z)
    (hrate : b ≤ BookE.E rU / rU)
    (hroot0 : 0 ≤ root) (hroot : rU ≤ root ^ 2)
    (ha0 : 0 ≤ a) (hg0 : 0 ≤ g)
    (heshape : 0 ≤ 1 + (b - 0.1598 / rL) * z0 / 32)
    (hgshape : 0 ≤ 1 + (b - 0.1065) * z0 / 32)
    (he : a ≤ 4.2 * (1 + (b - 0.1598 / rL) * z0 / 32) ^ 32)
    (hg : g ≤ (3.04 / rU) * (1 + (b - 0.1065) * z0 / 32) ^ 32)
    (hbound : 3 * root ≤ a + g)
    (hslope : (z0 ≤ 157 ∧ 0 ≤ a * (b - 0.1598 / rL) + g * (b - 0.1065)) ∨
      a * (b - 0.1598 / rL) + g * (b - 0.1065) = 0) :
    3 * √r ≤ 4.2 * exp ((BookE.E r / r - 0.1598 / r) * z) +
      (3.04 / r) * exp ((BookE.E r / r - 0.1065) * z) := by
  have hr0 := hL.trans_le hrL
  have hU0 := hr0.trans_le hrU
  have hb := hrate.trans (BookL1523.lemma_15_23 (show r ∈ Set.Ioi 0 from hr0)
    (show rU ∈ Set.Ioi 0 from hU0) hrU)
  let y := b - 0.1598 / rL
  let p := b - 0.1065
  have hyy : y ≤ BookE.E r / r - 0.1598 / r := by
    have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 0.1598) hL hrL
    dsimp [y]
    linarith
  have hpp : p ≤ BookE.E r / r - 0.1065 := by dsimp [p]; linarith
  have hz0 : 0 ≤ z := by linarith
  have hae : a ≤ 4.2 * exp (y * z0) := he.trans
    (mul_le_mul_of_nonneg_left (exp_lower_pow32 _ heshape) (by norm_num))
  have hge : g ≤ (3.04 / rU) * exp (p * z0) := hg.trans
    (mul_le_mul_of_nonneg_left (exp_lower_pow32 _ hgshape) (by positivity))
  have hgap : 0 ≤ (a * y + g * p) * (z - z0) := by
    rcases hslope with ⟨ht, hd⟩ | hzero
    · exact mul_nonneg hd (sub_nonneg.mpr (ht.trans hz))
    · change a * y + g * p = 0 at hzero
      rw [hzero, zero_mul]
  have h1 : a * exp (y * (z - z0)) ≤ 4.2 * exp (y * z) := by
    have h := mul_le_mul_of_nonneg_right hae (exp_nonneg (y * (z - z0)))
    rw [mul_assoc, ← exp_add, show y * z0 + y * (z - z0) = y * z by ring] at h
    exact h
  have h2 : g * exp (p * (z - z0)) ≤ (3.04 / rU) * exp (p * z) := by
    have h := mul_le_mul_of_nonneg_right hge (exp_nonneg (p * (z - z0)))
    rw [mul_assoc, ← exp_add, show p * z0 + p * (z - z0) = p * z by ring] at h
    exact h
  have hcoef : 3.04 / rU ≤ 3.04 / r :=
    div_le_div_of_nonneg_left (by norm_num) hr0 hrU
  have hupperE : exp (y * z) ≤ exp ((BookE.E r / r - 0.1598 / r) * z) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right hyy hz0)
  have hupperG : exp (p * z) ≤ exp ((BookE.E r / r - 0.1065) * z) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right hpp hz0)
  have hsqrt : √r ≤ root := sqrt_le_iff.mpr ⟨hroot0, hrU.trans hroot⟩
  calc
    _ ≤ 3 * root := by linarith
    _ ≤ a + g := hbound
    _ ≤ a * (y * (z - z0) + 1) + g * (p * (z - z0) + 1) := by linarith only [hgap]
    _ ≤ a * exp (y * (z - z0)) + g * exp (p * (z - z0)) :=
      add_le_add (mul_le_mul_of_nonneg_left (add_one_le_exp _) ha0)
        (mul_le_mul_of_nonneg_left (add_one_le_exp _) hg0)
    _ ≤ 4.2 * exp (y * z) + (3.04 / rU) * exp (p * z) := add_le_add h1 h2
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hupperE (by norm_num))
      (mul_le_mul hcoef hupperG (exp_nonneg _) (by positivity))

/-- LEAF. Class MEDIUM. Helfgott Part IV pages 437 to 439, Lemma 16.14,
and P0014 page 41, display 4.35. The sum of the two normalized budget
exponentials covers the paired envelope coefficient throughout the middle
ratios below three halves. Each interval uses a rational saddle rate and
two exponential tangents. -/
theorem book_tail_pair_middle_exp {r z : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 1.5)
    (hz : 157 ≤ z) :
    3 * √r ≤ 4.2 * exp ((BookE.E r / r - 0.1598 / r) * z) +
      (3.04 / r) * exp ((BookE.E r / r - 0.1065) * z) := by
  by_cases h1 : r ≤ 1.22
  · refine book_tail_pair_cell (rL := 1) (rU := 1.22)
      (b := 0.11122633) (z0 := 157) (root := 1.10454)
      (a := 0) (g := 5.18913) (by norm_num) hr1 h1 hz
      ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    · exact saddle_rate_certificate (lowS := 1.57746632293) (highS := 1.57746632294)
        (x := 0.53733896328) (highU := 1.13522383761)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [BookE.P17])
    · exact Or.inl ⟨by norm_num, by norm_num⟩
  by_cases h2 : r ≤ 1.32
  · refine book_tail_pair_cell (rL := 1.22) (rU := 1.32)
      (b := 0.10955361) (z0 := 157) (root := 1.14892)
      (a := 0) (g := 3.70649) (by norm_num) (lt_of_not_ge h1).le h2 hz
      ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    · exact saddle_rate_certificate (lowS := 1.65601932355) (highS := 1.65601932356)
        (x := 0.57272127756) (highU := 1.15239301533)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [BookE.P17])
    · exact Or.inl ⟨by norm_num, by norm_num⟩
  by_cases h3 : r ≤ 1.36
  · refine book_tail_pair_cell (rL := 1.32) (rU := 1.36)
      (b := 0.10888437) (z0 := 157) (root := 1.1662)
      (a := 0.58504) (g := 3.24315) (by norm_num) (lt_of_not_ge h2).le h3 hz
      ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    · exact saddle_rate_certificate (lowS := 1.68807582768) (highS := 1.68807582769)
        (x := 0.58654745233) (highU := 1.15932649148)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [BookE.P17])
    · exact Or.inl ⟨by norm_num, by norm_num⟩
  by_cases h4 : r ≤ 1.39
  · refine book_tail_pair_cell (rL := 1.36) (rU := 1.39)
      (b := 0.10838295) (z0 := 203) (root := 1.17899)
      (a := 0.62415) (g := (758720901 / 251060000)) (by norm_num) (lt_of_not_ge h3).le h4 hz
      ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    · exact saddle_rate_certificate (lowS := 1.71233758353) (highS := 1.71233758354)
        (x := 0.59679878666) (highU := 1.16454660353)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [BookE.P17])
    · exact Or.inr (by norm_num)
  by_cases h5 : r ≤ 1.41
  · refine book_tail_pair_cell (rL := 1.39) (rU := 1.41)
      (b := 0.10804904) (z0 := 256) (root := 1.18744)
      (a := 0.67976) (g := (102089696121 / 33643212500)) (by norm_num) (lt_of_not_ge h4).le h5 hz
      ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    · exact saddle_rate_certificate (lowS := 1.72861216008) (highS := 1.72861216009)
        (x := 0.60357773322) (highU := 1.16803513648)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [BookE.P17])
    · exact Or.inr (by norm_num)
  by_cases h6 : r ≤ 1.425
  · refine book_tail_pair_cell (rL := 1.41) (rU := 1.425)
      (b := 0.10779884) (z0 := 312) (root := 1.19374)
      (a := 0.71176) (g := (3693029039 / 1217662500)) (by norm_num) (lt_of_not_ge h5).le h6 hz
      ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    · exact saddle_rate_certificate (lowS := 1.74086903585) (highS := 1.74086903586)
        (x := 0.60863331976) (highU := 1.17065559322)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [BookE.P17])
    · exact Or.inr (by norm_num)
  by_cases h7 : r ≤ 1.44
  · refine book_tail_pair_cell (rL := 1.425) (rU := 1.44)
      (b := 0.10754888) (z0 := 384) (root := 1.2)
      (a := 0.6849) (g := (7468658709 / 2491090000)) (by norm_num) (lt_of_not_ge h6).le h7 hz
      ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    · exact saddle_rate_certificate (lowS := 1.75316856006) (highS := 1.75316856007)
        (x := 0.61366463156) (highU := 1.17327928476)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [BookE.P17])
    · exact Or.inr (by norm_num)
  by_cases h8 : r ≤ 1.45
  · refine book_tail_pair_cell (rL := 1.44) (rU := 1.45)
      (b := 0.10738238) (z0 := 470) (root := 1.20416)
      (a := 0.74211) (g := (39960867173 / 13235700000)) (by norm_num) (lt_of_not_ge h7).le h8 hz
      ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    · exact saddle_rate_certificate (lowS := 1.76139149538) (highS := 1.76139149539)
        (x := 0.61700546812) (highU := 1.17503010502)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [BookE.P17])
    · exact Or.inr (by norm_num)
  by_cases h9 : r ≤ 1.46
  · refine book_tail_pair_cell (rL := 1.45) (rU := 1.46)
      (b := 0.107216) (z0 := 575) (root := 1.20831)
      (a := 0.71704) (g := (48588423 / 16221875)) (by norm_num) (lt_of_not_ge h8).le h9 hz
      ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    · exact saddle_rate_certificate (lowS := 1.76963273025) (highS := 1.76963273026)
        (x := 0.62033568745) (highU := 1.17678220803)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [BookE.P17])
    · exact Or.inr (by norm_num)
  by_cases h10 : r ≤ 1.468
  · refine book_tail_pair_cell (rL := 1.46) (rU := 1.468)
      (b := 0.10708299) (z0 := 715) (root := 1.21162)
      (a := 0.73691) (g := (1274424902543 / 425582700000)) (by norm_num) (lt_of_not_ge h9).le h10 hz
      ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    · exact saddle_rate_certificate (lowS := 1.77623872269) (highS := 1.7762387227)
        (x := 0.62299226427) (highU := 1.17818477386)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [BookE.P17])
    · exact Or.inr (by norm_num)
  by_cases h11 : r ≤ 1.474
  · refine book_tail_pair_cell (rL := 1.468) (rU := 1.474)
      (b := 0.10698329) (z0 := 877) (root := 1.21409)
      (a := 0.77837) (g := (5348433785109 / 1773674300000)) (by norm_num) (lt_of_not_ge h10).le h11 hz
      ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    · exact saddle_rate_certificate (lowS := 1.78120071861) (highS := 1.78120071862)
        (x := 0.62498028713) (highU := 1.17923719383)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [BookE.P17])
    · exact Or.inr (by norm_num)
  by_cases h12 : r ≤ 1.48
  · refine book_tail_pair_cell (rL := 1.474) (rU := 1.48)
      (b := 0.10688364) (z0 := 1097) (root := 1.21656)
      (a := 0.75005) (g := (422562163933 / 141371340000)) (by norm_num) (lt_of_not_ge h11).le h12 hz
      ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    · exact saddle_rate_certificate (lowS := 1.78616908494) (highS := 1.78616908495)
        (x := 0.62696454642) (highU := 1.18029002473)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [BookE.P17])
    · exact Or.inr (by norm_num)
  by_cases h13 : r ≤ 1.485
  · refine book_tail_pair_cell (rL := 1.48) (rU := 1.485)
      (b := 0.10680063) (z0 := 1412) (root := 1.21861)
      (a := 0.7675) (g := (1331664383 / 444932400)) (by norm_num) (lt_of_not_ge h12).le h13 hz
      ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    · exact saddle_rate_certificate (lowS := 1.79031421823) (highS := 1.79031421824)
        (x := 0.62861523137) (highU := 1.18116768883)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [BookE.P17])
    · exact Or.inr (by norm_num)
  by_cases h14 : r ≤ 1.489
  · refine book_tail_pair_cell (rL := 1.485) (rU := 1.489)
      (b := 0.10673426) (z0 := 1839) (root := 1.22025)
      (a := 0.80554) (g := (523449518203 / 173938050000)) (by norm_num) (lt_of_not_ge h13).le h14 hz
      ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    · exact saddle_rate_certificate (lowS := 1.79363346311) (highS := 1.79363346312)
        (x := 0.62993391046) (highU := 1.18187001467)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [BookE.P17])
    · exact Or.inr (by norm_num)
  by_cases h15 : r ≤ 1.493
  · refine book_tail_pair_cell (rL := 1.489) (rU := 1.493)
      (b := 0.1066679) (z0 := 2538) (root := 1.22189)
      (a := 0.76704) (g := (23286780693 / 7812596875)) (by norm_num) (lt_of_not_ge h14).le h15 hz
      ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    · exact saddle_rate_certificate (lowS := 1.7969554808) (highS := 1.79695548081)
        (x := 0.63125093298) (highU := 1.18257250958)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [BookE.P17])
    · exact Or.inr (by norm_num)
  by_cases h16 : r ≤ 1.496
  · refine book_tail_pair_cell (rL := 1.493) (rU := 1.496)
      (b := 0.10661815) (z0 := 3719) (root := 1.22312)
      (a := 0.86461) (g := (1070563646901 / 352795900000)) (by norm_num) (lt_of_not_ge h15).le h16 hz
      ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    · exact saddle_rate_certificate (lowS := 1.79944880449) (highS := 1.7994488045)
        (x := 0.63223761533) (highU := 1.18309948959)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [BookE.P17])
    · exact Or.inr (by norm_num)
  by_cases h17 : r ≤ 1.499
  · refine book_tail_pair_cell (rL := 1.496) (rU := 1.499)
      (b := 0.10656842) (z0 := 6358) (root := 1.22434)
      (a := 0.82394) (g := (5659190693 / 1881550000)) (by norm_num) (lt_of_not_ge h16).le h17 hz
      ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    · exact saddle_rate_certificate (lowS := 1.80194367281) (highS := 1.80194367282)
        (x := 0.63322337007) (highU := 1.18362656122)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [BookE.P17])
    · exact Or.inr (by norm_num)
  refine book_tail_pair_cell (rL := 1.499) (rU := 1.5)
    (b := 0.10655184) (z0 := 7113) (root := 1.22475)
    (a := 2.88349) (g := (141997176701 / 48567600000)) (by norm_num) (lt_of_not_ge h17).le hr2 hz
    ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  · exact saddle_rate_certificate (lowS := 1.80277563773) (highS := 1.80277563774)
      (x := 0.63355174916) (highU := 1.18380227187)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [BookE.P17])
  · exact Or.inr (by norm_num)

end LeanLab.HelfgottMajor
