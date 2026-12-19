/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import HeadArithmetic
import IEANTN.Nodes.ZetaZeroLocations.v1.Conclusions
open Set Complex Finset
namespace LowZeroReciprocal
abbrev Z := IEANTN.zetaZeroesIn univ (Ioc (0:ℝ) 1000)
lemma locate (hL : ZetaZeroLocations.v1.located_0_1000) (z : Z) :
    ∃ i : Idx, |(z:ℂ).im-(ordinates.get i:ℝ)/10^24| ≤ 1/10^20 := by
  obtain ⟨m,hm,hb⟩ := (hL z z.property).2.2
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm
  refine ⟨i,?_⟩
  simpa only [ordinates,hi] using hb
noncomputable def index (hL : ZetaZeroLocations.v1.located_0_1000) (z : Z) : Idx :=
  Classical.choose (locate hL z)
lemma index_spec (hL : ZetaZeroLocations.v1.located_0_1000) (z : Z) :
    |(z:ℂ).im-(ordinates.get (index hL z):ℝ)/10^24| ≤ 1/10^20 :=
  Classical.choose_spec (locate hL z)
lemma index_injective (hL : ZetaZeroLocations.v1.located_0_1000)
    (hU : ZetaZeroLocations.v1.unique_0_1000) : Function.Injective (index hL) := by
  intro z w he
  apply Subtype.ext
  have hu := hU (ordinates.get (index hL w)) (List.get_mem _ _)
  exact hu.unique ⟨z.property.2.2,by simpa only [he] using index_spec hL z⟩
    ⟨w.property.2.2,index_spec hL w⟩
lemma lower_bound {m : ℕ} (hm : m ∈ ordinates) :
    (lower m:ℝ)/1000 ≤ (m:ℝ)/10^24-1/10^20 := by
  have hd := Nat.div_mul_le_self (m-10000) (10^21)
  have hc : ((m-10000:ℕ):ℝ)=(m:ℝ)-10000 := by
    rw [Nat.cast_sub (checked.1 m hm).1]; norm_num
  have hd' : (lower m:ℝ)*10^21 ≤ (m:ℝ)-10000 := by
    rw [← hc]
    exact_mod_cast hd
  norm_num at hd' ⊢
  linarith
lemma reciprocal_bound {m : ℕ} {g : ℝ} (hm : m ∈ ordinates)
    (hg : 0 < g) (hb : |g-(m:ℝ)/10^24| ≤ 1/10^20) :
    1/g ≤ (upperWeight m:ℝ)/10^8 := by
  have hl : 0 < lower m := (checked.1 m hm).2
  have hgl : (lower m:ℝ)/1000 ≤ g := by
    have := lower_bound hm
    have := (abs_le.mp hb).1
    linarith
  have hd := Nat.lt_mul_div_succ (10^11) hl
  have hd' : (10^11:ℝ) < (upperWeight m:ℝ)*(lower m:ℝ) := by
    have hnat : 10^11 < upperWeight m*lower m := by simpa only [upperWeight,mul_comm] using hd
    exact_mod_cast hnat
  have hgl' : (lower m:ℝ) ≤ 1000*g := by linarith
  have hmul := mul_le_mul_of_nonneg_left hgl' (Nat.cast_nonneg (upperWeight m): (0:ℝ)≤_)
  apply (div_le_div_iff₀ hg (by norm_num : (0:ℝ)<10^8)).mpr
  nlinarith
lemma actual_sum (hL : ZetaZeroLocations.v1.located_0_1000)
    (hU : ZetaZeroLocations.v1.unique_0_1000) :
    Summable (fun z : Z => 1/(z:ℂ).im) ∧
    (∑' z : Z, 1/(z:ℂ).im) < 2.03 := by
  classical
  letI : Finite Z := Finite.of_injective (index hL) (index_injective hL hU)
  letI : Fintype Z := Fintype.ofFinite Z
  let e : Z ↪ Idx := ⟨index hL,index_injective hL hU⟩
  constructor
  · exact (hasSum_fintype _).summable
  · rw [tsum_fintype]
    calc
      (∑ z : Z, 1/(z:ℂ).im) ≤ ∑ z : Z, (upperWeight (ordinates.get (e z)):ℝ)/10^8 := by
        apply Finset.sum_le_sum
        intro z _
        exact reciprocal_bound (List.get_mem _ _) z.property.2.1.1 (index_spec hL z)
      _ = ∑ i ∈ Finset.univ.map e, (upperWeight (ordinates.get i):ℝ)/10^8 := by
        rw [Finset.sum_map]
      _ ≤ ∑ i : Idx, (upperWeight (ordinates.get i):ℝ)/10^8 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro i _ _
        positivity
      _ < 2.03 := sum_upper
lemma weighted_sum (hL : ZetaZeroLocations.v1.located_0_1000)
    (hU : ZetaZeroLocations.v1.unique_0_1000) :
    Summable (fun z : Z => (1/(z:ℂ).im)*(IEANTN.zetaOrder z:ℝ)) ∧
    IEANTN.zetaZeroesSum univ (Ioc (0:ℝ) 1000) (fun z : ℂ => 1/z.im) < (2.03:ℝ) := by
  have hfun : (fun z : Z => (1/(z:ℂ).im)*(IEANTN.zetaOrder z:ℝ)) =
      (fun z : Z => 1/(z:ℂ).im) := by
    funext z
    rw [(hL z z.property).2.1]
    norm_num
  simpa only [IEANTN.zetaZeroesSum,hfun] using actual_sum hL hU
end LowZeroReciprocal
