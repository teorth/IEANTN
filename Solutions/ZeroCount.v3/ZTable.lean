/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard, Teddy Tennant
-/
import ZRow
import IEANTN.Nodes.ZetaZeroLocations.v1.Conclusions
import IEANTN.Nodes.ZetaZeroLocations.v2.Conclusions
import IEANTN.Nodes.ZetaZeroLocations.v3.Conclusions
import IEANTN.Nodes.ZetaZeroLocations.v4.Conclusions
import IEANTN.Nodes.ZetaZeroLocations.v5.Conclusions
import IEANTN.Nodes.ZetaZeroLocations.v6.Conclusions

/-!
# Row bounds and separation for the 5598 ordinates up to height 6000

Adapted from the certificate in `Solutions/ZeroCount.v2`. The checker runs on
the concatenation so separation also covers adjacent entries in different tables.
-/

namespace ZC
open Real ZeroCount.v1

def ords : List ℕ :=
  ZetaZeroLocations.v1.ordinates_0_1000 ++
    ZetaZeroLocations.v2.ordinates_1000_2000 ++
    ZetaZeroLocations.v3.ordinates_2000_3000 ++
    ZetaZeroLocations.v4.ordinates_3000_4000 ++
    ZetaZeroLocations.v5.ordinates_4000_5000 ++
    ZetaZeroLocations.v6.ordinates_5000_6000

set_option maxRecDepth 32000 in
lemma ords_length : ords.length = 5598 := by decide +kernel

def ordAt (k : Fin 5598) : ℕ := ords[k.val]'(by rw [ords_length]; exact k.isLt)

lemma ordAt_mem (k : Fin 5598) : ordAt k ∈ ords := List.getElem_mem _

lemma ordAt_surj {m : ℕ} (hm : m ∈ ords) : ∃ k : Fin 5598, ordAt k = m := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
  exact ⟨⟨i, ords_length ▸ hi⟩, rfl⟩

def checkRowsAux (k : ℕ) : List ℕ → Bool
  | [] => true
  | m :: ms => checkRow k m && checkRowsAux (k + 1) ms

def checkSepAux : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a + 10 ^ 21 < b) && checkSepAux (b :: rest)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32000 in
lemma checkRowsAux_eq_true : checkRowsAux 0 ords = true := by decide +kernel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 32000 in
lemma checkSepAux_eq_true : checkSepAux ords = true := by decide +kernel

private lemma checkRowsAux_getElem {k : ℕ} {L : List ℕ}
    (h : checkRowsAux k L = true) {i : ℕ} (hi : i < L.length) :
    checkRow (k + i) L[i] = true := by
  induction L generalizing k i with
  | nil => simp at hi
  | cons m ms ih =>
    unfold checkRowsAux at h
    simp only [Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ j =>
      have hj : j < ms.length := by simpa using hi
      have := ih h.2 hj
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

private lemma checkSepAux_getElem {L : List ℕ} (h : checkSepAux L = true)
    {i : ℕ} (hi : i + 1 < L.length) :
    L[i] + 10 ^ 21 < L[i + 1] := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases rest with
    | nil => simp at hi
    | cons b rest' =>
      unfold checkSepAux at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      cases i with
      | zero => simpa using h.1
      | succ j =>
        have hj : j + 1 < (b :: rest').length := by simpa using hi
        exact ih h.2 hj

/-- Every entry `k : Fin 5598` of `ords` satisfies all four `checkRow` conclusions. -/
lemma ords_bounds (k : Fin 5598) :
    2 * π ≤ (ordAt k : ℝ) / 10 ^ 24 - 1 / 10 ^ 20 ∧
    (ordAt k : ℝ) / 10 ^ 24 + 1 / 10 ^ 20 ≤ 6000 ∧
    (k.val : ℝ) - 1 < rvmMain ((ordAt k : ℝ) / 10 ^ 24 - 1 / 10 ^ 20) ∧
    rvmMain ((ordAt k : ℝ) / 10 ^ 24 + 1 / 10 ^ 20) < (k.val : ℝ) + 2 := by
  have hk : k.val < ords.length := by rw [ords_length]; exact k.isLt
  have hc := checkRowsAux_getElem checkRowsAux_eq_true (i := k.val) hk
  simpa [ordAt] using checkRow_sound hc

/-- Consecutive entries of `ords` are separated by more than `10^21` (i.e. `10^-3` in ordinate). -/
lemma ords_step {i : ℕ} (hi : i + 1 < 5598) :
    ordAt ⟨i, Nat.lt_of_succ_lt hi⟩ + 10 ^ 21 < ordAt ⟨i + 1, hi⟩ := by
  have hi' : i + 1 < ords.length := by rw [ords_length]; exact hi
  exact checkSepAux_getElem checkSepAux_eq_true hi'

/-- Strict separation for any `i < j < 5598`. -/
lemma ords_sep {i j : Fin 5598} (hij : i < j) :
    ordAt i + 10 ^ 21 < ordAt j := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  change i < j at hij
  induction j with
  | zero => omega
  | succ j' ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt | rfl
    · have h1 := ih (Nat.lt_of_succ_lt hj) hlt
      have h2 := ords_step hj
      omega
    · exact ords_step hj

end ZC
