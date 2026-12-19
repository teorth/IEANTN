/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import IEANTN.Nodes.ZetaZeroLocations.v1.Tables
import Mathlib.Tactic
open Finset
namespace LowZeroReciprocal
abbrev ordinates : List ℕ := ZetaZeroLocations.v1.ordinates_0_1000
abbrev Idx := Fin ordinates.length
def lower (m : ℕ) : ℕ := (m-10000)/10^21
def upperWeight (m : ℕ) : ℕ := 10^11/lower m+1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
lemma checked :
    (∀ m ∈ ordinates, 10000 ≤ m ∧ 0 < lower m) ∧
    (ordinates.map upperWeight).sum < 203000000 := by
  decide +kernel
lemma sum_get (l : List ℕ) (f : ℕ → ℕ) :
    ∑ i : Fin l.length, f (l.get i) = (l.map f).sum := by
  rw [← List.sum_ofFn]
  apply congrArg List.sum
  have hh := congrArg (List.map f) (List.ofFn_get l)
  rw [List.map_ofFn] at hh
  exact hh
lemma sum_upper : (∑ i : Idx, (upperWeight (ordinates.get i):ℝ)/10^8) < 2.03 := by
  have hn := checked.2
  have he := sum_get ordinates upperWeight
  have hr : (∑ i : Idx, (upperWeight (ordinates.get i):ℝ)) < 203000000 := by
    exact_mod_cast (show (∑ i : Idx, upperWeight (ordinates.get i)) < 203000000 by rwa [he])
  rw [← Finset.sum_div]
  linarith
end LowZeroReciprocal
