/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# Pocklington primality certificates and von Mangoldt entries

Kernel-checked, axiom-free (`by decide`) Pocklington primality certificate verifier and
soundness proof, plus prime-power entry support for `ArithmeticFunction.vonMangoldt`.
-/

namespace Schoenfeld1976PsiLog.Pocklington

/-- Structurally recursive modular exponentiation `a ^ e % m` (zero `WellFounded.fix` overhead). -/
def powModAux (a e m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | fuel + 1 =>
    if e == 0 then 1 % m
    else
      let h := powModAux a (e / 2) m fuel
      let sq := (h * h) % m
      if e % 2 == 0 then sq else (sq * (a % m)) % m

def powMod (a e m : ℕ) : ℕ := powModAux a e m 20

theorem powModAux_eq (a m : ℕ) :
    ∀ (fuel e : ℕ), e < 2 ^ fuel → powModAux a e m fuel = a ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have he0 : e = 0 := by simp at he; omega
    subst he0
    simp [powModAux]
  | succ fuel ih =>
    intro e he
    unfold powModAux
    by_cases he0 : e = 0
    · subst he0; simp
    · have hbe0 : (e == 0) = false := beq_false_of_ne he0
      simp only [hbe0, Bool.false_eq_true, ↓reduceIte]
      have hdiv_lt : e / 2 < 2 ^ fuel := by
        have h2 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      rw [ih (e / 2) hdiv_lt]
      by_cases hev : e % 2 = 0
      · have hbev : (e % 2 == 0) = true := beq_iff_eq.mpr hev
        simp only [hbev, ↓reduceIte]
        have he_eq : e = e / 2 + e / 2 := by omega
        conv_rhs => rw [he_eq, pow_add]
        rw [← Nat.mul_mod]
      · have hbev : (e % 2 == 0) = false := beq_false_of_ne hev
        simp only [hbev, Bool.false_eq_true, ↓reduceIte]
        have he_eq : e = e / 2 + e / 2 + 1 := by omega
        conv_rhs => rw [he_eq, pow_add, pow_add, pow_one]
        rw [← Nat.mul_mod (a ^ (e / 2)), ← Nat.mul_mod]

theorem powMod_eq {a e m : ℕ} (he : e < 1048576) : powMod a e m = a ^ e % m :=
  powModAux_eq a m 20 e (by omega)

/-- Checks that `p` has no odd divisor `d' ≥ d` with `d' * d' ≤ p`, bounded by `fuel`. -/
def noOddDiv (p d : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if p < d * d then true
    else if p % d == 0 then false
    else noOddDiv p (d + 2) fuel

theorem noOddDiv_sound :
    ∀ (fuel p d : ℕ), noOddDiv p d fuel = true →
      p % 2 = 1 → 3 ≤ d → d % 2 = 1 →
      (∀ k, 2 ≤ k → k < d → ¬ k ∣ p) →
      ∀ k, 2 ≤ k → k * k ≤ p → ¬ k ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; simp [noOddDiv] at h
  | succ fuel ih =>
    intro p d h hodd hd3 hdodd hprev k hk2 hk2p
    unfold noOddDiv at h
    by_cases hlt : p < d * d
    · by_cases hkd : k < d
      · exact hprev k hk2 hkd
      · have hdk : d ≤ k := by omega
        have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
        omega
    · simp only [hlt, ↓reduceIte] at h
      by_cases hdiv : (p % d == 0) = true
      · simp [hdiv] at h
      · simp [hdiv] at h
        have hnd : ¬ d ∣ p := by
          intro hdvd
          have : p % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
          exact hdiv (by simp [this])
        have hnd1 : ¬ (d + 1) ∣ p := by
          intro hdvd
          have h2d : 2 ∣ d + 1 := by omega
          have h2p : 2 ∣ p := dvd_trans h2d hdvd
          omega
        refine ih p (d + 2) h hodd (by omega) (by omega) ?_ k hk2 hk2p
        intro j hj2 hjd2
        by_cases hjd : j < d
        · exact hprev j hj2 hjd
        · have : j = d ∨ j = d + 1 := by omega
          rcases this with rfl | rfl
          · exact hnd
          · exact hnd1

/-- Trial-division primality check for small primes (works up to `p ≤ 4224` with fuel `32`). -/
def checkSmall (p : ℕ) : Bool :=
  p == 2 || (3 ≤ p && p % 2 == 1 && noOddDiv p 3 32)

theorem prime_of_checkSmall {p : ℕ} (h : checkSmall p = true) : Nat.Prime p := by
  unfold checkSmall at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with rfl | ⟨⟨hp3, hodd⟩, hnod⟩
  · exact Nat.prime_two
  · have hno : ∀ k, 2 ≤ k → k * k ≤ p → ¬ k ∣ p :=
      noOddDiv_sound 32 p 3 hnod hodd le_rfl rfl (by
        intro k hk2 hk3
        have : k = 2 := by omega
        subst this
        omega)
    by_contra hnp
    have hmf_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_ge2 : 2 ≤ p.minFac := hmf_prime.two_le
    have hmf_sq : p.minFac * p.minFac ≤ p := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    exact hno p.minFac hmf_ge2 hmf_sq (Nat.minFac_dvd p)

/-- Recursive Pocklington primality certificate with trial-division leaves. -/
inductive PrimeCert where
  | small (p : ℕ)
  | pock (p a : ℕ) (facs : List (PrimeCert × ℕ × ℕ))

/-- The candidate prime certified by a `PrimeCert`. -/
def PrimeCert.val : PrimeCert → ℕ
  | .small p => p
  | .pock p _ _ => p

/-- Product `∏ q^e` of the factor list in a Pocklington node. -/
def facsProd : List (PrimeCert × ℕ × ℕ) → ℕ
  | [] => 1
  | (qc, e, _) :: rest => qc.val ^ e * facsProd rest

/-- Structurally recursive checker for a Pocklington certificate tree (bounded by `fuel`). -/
def checkFacsAux (chk : PrimeCert → Bool) (p a : ℕ) : List (PrimeCert × ℕ × ℕ) → Bool
  | [] => true
  | (qc, e, u) :: rest =>
    let q := qc.val
    decide (1 ≤ e) && decide (2 ≤ q) &&
      ((p - 1) % q == 0) &&
      (let x := powMod a ((p - 1) / q) p
       decide (1 < x) && ((u * (x - 1)) % p == 1)) &&
      chk qc &&
      checkFacsAux chk p a rest

def checkCertAux : ℕ → PrimeCert → Bool
  | 0, _ => false
  | _, .small p => checkSmall p
  | fuel + 1, .pock p a facs =>
    let F := facsProd facs
    decide (3 ≤ p) && decide (p < 1048576) && decide (1 < F) && decide (p < F * F) &&
      ((p - 1) % F == 0) && (powMod a (p - 1) p == 1) &&
      checkFacsAux (checkCertAux fuel) p a facs

def checkCert (c : PrimeCert) : Bool := checkCertAux 8 c

private theorem dvd_facsProd_mem {r : ℕ} (hr : Nat.Prime r) :
    ∀ facs : List (PrimeCert × ℕ × ℕ),
      (∀ t ∈ facs, Nat.Prime t.1.val) →
      r ∣ facsProd facs →
      ∃ t ∈ facs, t.1.val = r := by
  intro facs
  induction facs with
  | nil =>
    intro _ hdvd
    simp only [facsProd] at hdvd
    exact absurd hdvd (Nat.Prime.not_dvd_one hr)
  | cons hd tl ih =>
    rcases hd with ⟨qc, e, u⟩
    intro hpr hdvd
    simp only [facsProd] at hdvd
    rcases hr.dvd_mul.mp hdvd with h1 | h2
    · have hrq : r ∣ qc.val := hr.dvd_of_dvd_pow h1
      have hqp : Nat.Prime qc.val := hpr (qc, e, u) (by simp)
      have heq : qc.val = r := ((Nat.prime_dvd_prime_iff_eq hr hqp).mp hrq).symm
      exact ⟨(qc, e, u), by simp, heq⟩
    · obtain ⟨t, ht, htr⟩ := ih (fun t ht' ↦ hpr t (by simp [ht'])) h2
      exact ⟨t, by simp [ht], htr⟩

private theorem pocklington_step {p a F : ℕ}
    (hp3 : 3 ≤ p) (hF1 : 1 < F) (hFsq : p < F * F)
    (hFdvd : F ∣ p - 1) (hpow1 : a ^ (p - 1) % p = 1)
    (hfacs : ∀ q : ℕ, Nat.Prime q → q ∣ F →
      ∃ u : ℕ, 1 < a ^ ((p - 1) / q) % p ∧
        (u * (a ^ ((p - 1) / q) % p - 1)) % p = 1) :
    Nat.Prime p := by
  by_contra hnp
  set r := p.minFac
  have hr_prime : Nat.Prime r := Nat.minFac_prime (by omega)
  have hr_dvd_p : r ∣ p := Nat.minFac_dvd p
  have hr_sq : r * r ≤ p := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have : Fact (Nat.Prime r) := ⟨hr_prime⟩
  have ha_pow_r : ((a : ZMod r) ^ (p - 1)) = 1 := by
    have hmod : a ^ (p - 1) % r = 1 % r := by
      have h1 := Nat.mod_mod_of_dvd (a ^ (p - 1)) hr_dvd_p
      rw [hpow1] at h1
      exact h1.symm
    have hcast : ((a ^ (p - 1) : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hmod
    simpa [Nat.cast_pow] using hcast
  have ha_ne0 : (a : ZMod r) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : p - 1 ≠ 0)] at ha_pow_r
    exact zero_ne_one ha_pow_r
  set d := orderOf (a : ZMod r)
  have hd_dvd_pm1 : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one ha_pow_r
  have hd_dvd_rm1 : d ∣ r - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha_ne0)
  have hF_dvd_d : F ∣ d := by
    have hF0 : F ≠ 0 := by omega
    have hd0 : d ≠ 0 := by
      intro hd0
      rw [hd0, zero_dvd_iff] at hd_dvd_pm1
      omega
    rw [← Nat.factorization_le_iff_dvd hF0 hd0]
    intro q
    by_cases hqF : q ∈ F.primeFactors
    · have hq_prime : Nat.Prime q := Nat.prime_of_mem_primeFactors hqF
      have hq_dvd_F : q ∣ F := Nat.dvd_of_mem_primeFactors hqF
      obtain ⟨u, hx1, hu1⟩ := hfacs q hq_prime hq_dvd_F
      have ha_sub_ne : (a : ZMod r) ^ ((p - 1) / q) ≠ 1 := by
        intro heq1
        set x := a ^ ((p - 1) / q) % p
        have hx_mod_r : x % r = 1 % r := by
          have h1 : x % r = a ^ ((p - 1) / q) % r := Nat.mod_mod_of_dvd _ hr_dvd_p
          have h2 : ((a ^ ((p - 1) / q) : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) := by
            simpa [Nat.cast_pow] using heq1
          rw [h1]
          exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h2
        have hr_dvd_xsub1 : r ∣ x - 1 :=
          (Nat.modEq_iff_dvd' (by omega : 1 ≤ x)).mp hx_mod_r.symm
        have hr_dvd_prod : r ∣ u * (x - 1) := dvd_mul_of_dvd_right hr_dvd_xsub1 u
        have hprod_mod_r : (u * (x - 1)) % r = 1 % r := by
          have h1 := Nat.mod_mod_of_dvd (u * (x - 1)) hr_dvd_p
          rw [hu1] at h1
          exact h1.symm
        have h0 : (u * (x - 1)) % r = 0 := Nat.mod_eq_zero_of_dvd hr_dvd_prod
        have h1mod : 1 % r = 1 := Nat.mod_eq_of_lt hr_prime.one_lt
        omega
      have hndvd : ¬ d ∣ (p - 1) / q := by
        intro hdq
        exact ha_sub_ne (orderOf_dvd_iff_pow_eq_one.mp hdq)
      have hpm1_0 : p - 1 ≠ 0 := by omega
      have hq_dvd_pm1 : q ∣ p - 1 := dvd_trans hq_dvd_F hFdvd
      have hF_le_pm1 : F.factorization q ≤ (p - 1).factorization q :=
        (Nat.factorization_le_iff_dvd hF0 hpm1_0).mpr hFdvd q
      have hd_le_pm1 : d.factorization q ≤ (p - 1).factorization q :=
        (Nat.factorization_le_iff_dvd hd0 hpm1_0).mpr hd_dvd_pm1 q
      have hd_eq_pm1 : d.factorization q = (p - 1).factorization q := by
        by_contra hne
        have hlt : d.factorization q < (p - 1).factorization q := lt_of_le_of_ne hd_le_pm1 hne
        have hdiv0 : (p - 1) / q ≠ 0 := by
          have := Nat.le_of_dvd (by omega) hq_dvd_pm1
          exact Nat.div_ne_zero_iff.mpr ⟨hq_prime.ne_zero, this⟩
        have hle_div : d ∣ (p - 1) / q := by
          rw [← Nat.factorization_le_iff_dvd hd0 hdiv0]
          intro l
          rw [Nat.factorization_div hq_dvd_pm1, Finsupp.tsub_apply, hq_prime.factorization]
          by_cases hlq : l = q
          · subst hlq
            simp only [Finsupp.single_eq_same]
            omega
          · rw [Finsupp.single_eq_of_ne hlq, tsub_zero]
            exact (Nat.factorization_le_iff_dvd hd0 hpm1_0).mpr hd_dvd_pm1 l
        exact hndvd hle_div
      omega
    · have h0 : F.factorization q = 0 := Finsupp.notMem_support_iff.mp hqF
      omega
  have hF_dvd_rm1 : F ∣ r - 1 := dvd_trans hF_dvd_d hd_dvd_rm1
  have hF_le_rm1 : F ≤ r - 1 := Nat.le_of_dvd (by have := hr_prime.two_le; omega) hF_dvd_rm1
  have hFr : F < r := by have := hr_prime.two_le; omega
  have : F * F < r * r := Nat.mul_lt_mul'' hFr hFr
  omega

/-- Full soundness of structurally recursive Pocklington certificates. -/
theorem prime_of_checkCertAux : ∀ (fuel : ℕ) (c : PrimeCert), checkCertAux fuel c = true → Nat.Prime c.val := by
  intro fuel
  induction fuel with
  | zero =>
    intro c h
    simp [checkCertAux] at h
  | succ fuel ih =>
    intro c h
    cases c with
    | small p =>
      exact prime_of_checkSmall h
    | pock p a facs =>
      unfold checkCertAux at h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨hp3, hp_lt⟩, hF1⟩, hFsq⟩, hFdvd_mod⟩, hpow⟩, hfacs⟩
      rw [powMod_eq (by omega)] at hpow
      have hFdvd : facsProd facs ∣ p - 1 := Nat.dvd_of_mod_eq_zero hFdvd_mod
      have hfac_prop : ∀ t ∈ facs, Nat.Prime t.1.val ∧
          1 < a ^ ((p - 1) / t.1.val) % p ∧
          (t.2.2 * (a ^ ((p - 1) / t.1.val) % p - 1)) % p = 1 := by
        have aux : ∀ l : List (PrimeCert × ℕ × ℕ),
            checkFacsAux (checkCertAux fuel) p a l = true →
            ∀ t ∈ l, Nat.Prime t.1.val ∧
              1 < a ^ ((p - 1) / t.1.val) % p ∧
              (t.2.2 * (a ^ ((p - 1) / t.1.val) % p - 1)) % p = 1 := by
          intro l
          induction l with
          | nil => intro _ _ ht; simp at ht
          | cons hd tl ihtl =>
            rcases hd with ⟨qc, e, u⟩
            intro hl t ht
            unfold checkFacsAux at hl
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
            rcases hl with ⟨⟨⟨⟨⟨_, hq2⟩, _⟩, ⟨hx1, hu1⟩⟩, hqc⟩, htl⟩
            have hdiv_lt : (p - 1) / qc.val < 1048576 :=
              lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
            rw [powMod_eq hdiv_lt] at hx1 hu1
            rcases List.mem_cons.mp ht with rfl | hmem
            · exact ⟨ih qc hqc, hx1, hu1⟩
            · exact ihtl htl t hmem
        exact aux facs hfacs
      refine pocklington_step hp3 hF1 hFsq hFdvd hpow (fun q hq hqF ↦ ?_)
      obtain ⟨t, ht_mem, ht_eq⟩ :=
        dvd_facsProd_mem hq facs (fun t ht ↦ (hfac_prop t ht).1) hqF
      have htp := hfac_prop t ht_mem
      rw [ht_eq] at htp
      exact ⟨t.2.2, htp.2.1, htp.2.2⟩

theorem prime_of_checkCert (c : PrimeCert) (h : checkCert c = true) : Nat.Prime c.val :=
  prime_of_checkCertAux 8 c h

/-- A certified prime or prime-power entry contributing `log base` to `Chebyshev.psi` at `val`,
together with `k` such that `2 ^ k ≤ base` for the `log` lower bound. -/
inductive PsiEntry where
  | prime (c : PrimeCert) (k : ℕ)
  | ppow (p e k : ℕ)

def PsiEntry.val : PsiEntry → ℕ
  | .prime c _ => c.val
  | .ppow p e _ => p ^ e

def PsiEntry.base : PsiEntry → ℕ
  | .prime c _ => c.val
  | .ppow p _ _ => p

def PsiEntry.k : PsiEntry → ℕ
  | .prime _ k => k
  | .ppow _ _ k => k

def checkEntry : PsiEntry → Bool
  | .prime c k => checkCert c && decide (2 ^ k ≤ c.val)
  | .ppow p e k => decide (1 ≤ e) && checkSmall p && decide (2 ^ k ≤ p)

theorem vonMangoldt_of_checkEntry {e : PsiEntry} (h : checkEntry e = true) :
    ArithmeticFunction.vonMangoldt e.val = Real.log (e.base : ℝ) ∧ 2 ^ e.k ≤ e.base := by
  cases e with
  | prime c k =>
    unfold checkEntry at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hp : Nat.Prime c.val := prime_of_checkCert c h.1
    exact ⟨ArithmeticFunction.vonMangoldt_apply_prime hp, h.2⟩
  | ppow p r k =>
    unfold checkEntry at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hp : Nat.Prime p := prime_of_checkSmall h.1.2
    have hvm : ArithmeticFunction.vonMangoldt (p ^ r) = Real.log (p : ℝ) := by
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega : r ≠ 0),
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    exact ⟨hvm, h.2⟩

end Schoenfeld1976PsiLog.Pocklington
