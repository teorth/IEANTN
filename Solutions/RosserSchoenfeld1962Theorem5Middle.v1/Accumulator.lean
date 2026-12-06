/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import Elementary
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic
namespace RSMiddle
def primeCheck (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range (Nat.sqrt n+1)).all (fun d => decide (d < 2 ∨ n % d ≠ 0))
lemma primeCheck_correct (n : ℕ) : primeCheck n = true ↔ n.Prime := by
  simp only [primeCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  rw [Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨hn,hd⟩
    refine ⟨hn,fun d hd2 hds => ?_⟩
    have h := hd d (by omega)
    rw [Nat.dvd_iff_mod_eq_zero]
    exact h.resolve_left (by omega)
  · rintro ⟨hn,hd⟩
    refine ⟨hn,fun d hds => ?_⟩
    by_cases h : d < 2
    · exact Or.inl h
    · exact Or.inr (by simpa only [Nat.dvd_iff_mod_eq_zero] using hd d (by omega) (by omega))
@[irreducible] def sumFloor (D n : ℕ) : ℕ :=
  ((List.range (n+1)).map (fun p => if primeCheck p then D/p else 0)).sum
def sumCeil (D n : ℕ) : ℕ :=
  ((List.range (n+1)).map (fun p => if primeCheck p then D/p+1 else 0)).sum
lemma sumFloor_eq (D n : ℕ) : sumFloor D n =
    ∑ p ∈ Finset.filter Nat.Prime (Finset.Iic n), D/p := by
  rw [sumFloor, ← List.sum_toFinset _ List.nodup_range,List.toFinset_range,
    ← Nat.range_succ_eq_Iic,Finset.sum_filter]
  simp only [primeCheck_correct]
lemma sumCeil_eq (D n : ℕ) : sumCeil D n =
    ∑ p ∈ Finset.filter Nat.Prime (Finset.Iic n), (D/p+1) := by
  rw [sumCeil, ← List.sum_toFinset _ List.nodup_range,List.toFinset_range,
    ← Nat.range_succ_eq_Iic,Finset.sum_filter]
  simp only [primeCheck_correct]
@[irreducible] def blockFloor (D a len : ℕ) : ℕ :=
  ((List.range' a len).map (fun p => if primeCheck p then D/p else 0)).sum
lemma sumFloor_add (D a len : ℕ) :
    sumFloor D (a+len) = sumFloor D a+blockFloor D (a+1) len := by
  have h : List.range (a+len+1) = List.range (a+1) ++ List.range' (a+1) len := by
    simp only [List.range_eq_range']
    simpa only [Nat.one_mul,Nat.zero_add,Nat.add_right_comm a len 1] using
      (List.range'_append (s:=0) (m:=a+1) (n:=len) (step:=1)).symm
  simp only [sumFloor,blockFloor,h,List.map_append,List.sum_append]
lemma prefix_step (D a start len n prev block cur : ℕ)
    (hStart : a+1=start) (hEnd : a+len=n) (hSum : prev+block=cur)
    (hp : sumFloor D a=prev) (hb : blockFloor D start len=block) :
    sumFloor D n=cur := by
  rw [← hEnd,sumFloor_add,hStart,hp,hb,hSum]
open RosserSchoenfeld1962Theorem5.v1 (primeReciprocalSum)
lemma floor_lower (D n : ℕ) (hD : 0 < D) :
    (sumFloor D n:ℝ)/D ≤ primeReciprocalSum n := by
  rw [sumFloor_eq]
  have hDR : (0:ℝ)<D := by exact_mod_cast hD
  calc
    ((∑ p ∈ Finset.filter Nat.Prime (Finset.Iic n), D/p):ℕ)/ (D:ℝ) =
        ∑ p ∈ Finset.filter Nat.Prime (Finset.Iic n), ((D/p:ℕ):ℝ)/D := by
      push_cast; rw [Finset.sum_div]
    _ ≤ primeReciprocalSum n := by
      simp only [primeReciprocalSum,Nat.floor_natCast]
      apply Finset.sum_le_sum
      intro p hp
      have hp0 : (0:ℝ)<p := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
      apply (div_le_div_iff₀ hDR hp0).mpr
      simpa using (show ((D/p:ℕ):ℝ)*p ≤ D by exact_mod_cast Nat.div_mul_le_self D p)
lemma floor_upper (D n : ℕ) (hD : 0 < D) :
    primeReciprocalSum n ≤ ((sumFloor D n+n+1:ℕ):ℝ)/D := by
  apply RS1962Finite.primeReciprocalSum_le_scaled D n _ hD
  have he : RS1962Finite.reciprocalSumCeil D n = sumFloor D n+
      (Finset.filter Nat.Prime (Finset.Iic n)).card := by
    simp [RS1962Finite.reciprocalSumCeil,sumFloor_eq,Finset.sum_add_distrib]
  have hc := Finset.card_filter_le (Finset.Iic n) Nat.Prime
  simp only [Nat.card_Iic] at hc
  omega
#print axioms sumFloor_eq
#print axioms sumCeil_eq
end RSMiddle
