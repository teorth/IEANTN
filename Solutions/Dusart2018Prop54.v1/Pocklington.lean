/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import IEANTN.Vocabulary.PrimeGaps

/-!
# Pocklington prime ladder verifier for `Dusart2018Prop54.v1`

Kernel-checked, axiom-free (`by decide +kernel`) flat depth-1 Pocklington primality certificate
and prime-ladder verifier for `IEANTN.HasPrimeInInterval x (x / (Real.log x) ^ (3 : ℝ))`.

Every prime `p` in the ladder is verified either by trial division (`p < 265000`) or by a flat
depth-1 Pocklington witness `F = q`, `F = 2^e * q`, or `F = 2^e * q₁ * q₂` with `q, q₁, q₂ ≤ 16384`
checked in `O(1)` against a kernel-certified 16384-bit prime bitmask `smallPrimeMask`.
The step inequality `p_{i+1} - p_i ≤ p_i / (log p_i)^3` is certified using an exact 64-bucket
piecewise harmonic upper bound `logHi` proved sound from `Real.log_two_lt_d9` and
`Real.log_le_sub_one_of_pos`.
-/

namespace Dusart2018Prop54.Pocklington

/-! ### Call-by-value helpers for fast kernel reduction -/

def forceNat (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

theorem forceNat_eq (n : ℕ) (f : ℕ → ℕ) : forceNat n f = f n := by
  cases n <;> rfl

def forceNatBool (n : ℕ) (f : ℕ → Bool) : Bool :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

theorem forceNatBool_eq (n : ℕ) (f : ℕ → Bool) : forceNatBool n f = f n := by
  cases n <;> rfl

/-! ### Structurally recursive modular exponentiation -/

def powModAux (a e m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | fuel + 1 =>
    if e == 0 then 1 % m
    else
      forceNat (powModAux a (e / 2) m fuel) fun h =>
        let sq := (h * h) % m
        if e % 2 == 0 then sq else (sq * (a % m)) % m

def powMod (a e m : ℕ) : ℕ := powModAux a e m 27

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
      simp only [hbe0, Bool.false_eq_true, ↓reduceIte, forceNat_eq]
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

theorem powMod_eq {a e m : ℕ} (he : e < 134217728) : powMod a e m = a ^ e % m :=
  powModAux_eq a m 27 e (by omega)

/-! ### Trial division and O(1) bitmask for small primes `q ≤ 16384` -/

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

def checkSmallFuel (fuel p : ℕ) : Bool :=
  p == 2 || (3 ≤ p && p % 2 == 1 && noOddDiv p 3 fuel)

theorem prime_of_checkSmallFuel {fuel p : ℕ} (h : checkSmallFuel fuel p = true) : Nat.Prime p := by
  unfold checkSmallFuel at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with rfl | ⟨⟨hp3, hodd⟩, hnod⟩
  · exact Nat.prime_two
  · have hno : ∀ k, 2 ≤ k → k * k ≤ p → ¬ k ∣ p :=
      noOddDiv_sound fuel p 3 hnod hodd le_rfl rfl (by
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

/-- 256-word (64-bit) bitmask of all primes `q < 16384`, verified once in the kernel below.
Uses only GMP-accelerated `Nat.div`/`Nat.mod`/`Nat.pow` (avoiding `Nat.shiftRight`/`brecOn`). -/
def smallPrimeWord (w : ℕ) : ℕ :=
  if w < 128 then
    if w < 64 then
      if w < 32 then
        if w < 16 then
          if w < 8 then
            if w < 4 then
              if w < 2 then
                (if w < 1 then 0x28208a20a08a28ac else 0x800228a202088288)
              else
                (if w < 3 then 0x8028208820a00a08 else 0x08028228800800a2)
            else
              if w < 6 then
                (if w < 5 then 0x228800200a20a082 else 0x8820808228020800)
              else
                (if w < 7 then 0x0882802802022020 else 0x208808808008a202)
          else
            if w < 12 then
              if w < 10 then
                (if w < 9 then 0x0a08200820000a00 else 0x00800a2082820802)
              else
                (if w < 11 then 0x200808220028208a else 0x0220808820808020)
            else
              if w < 14 then
                (if w < 13 then 0x28a00a0020080022 else 0x008a20008a200080)
              else
                (if w < 15 then 0x0208220200808800 else 0x2822002080820880)
        else
          if w < 24 then
            if w < 20 then
              if w < 18 then
                (if w < 17 then 0x800020a00a008280 else 0x8000020820208228)
              else
                (if w < 19 then 0x2002020820080802 else 0xa00008020020a082)
            else
              if w < 22 then
                (if w < 21 then 0x0000828008a20a08 else 0x0080002020820000)
              else
                (if w < 23 then 0x8008288082288002 else 0x0808008008228a00)
          else
            if w < 28 then
              if w < 26 then
                (if w < 25 then 0x2000880880822080 else 0x8200002008282282)
              else
                (if w < 27 then 0x0a00200a20000028 else 0x2882000082082020)
            else
              if w < 30 then
                (if w < 29 then 0x0080008080080200 else 0x0208200200a28820)
              else
                (if w < 31 then 0x08200000a0002800 else 0x008028020808a208)
      else
        if w < 48 then
          if w < 40 then
            if w < 36 then
              if w < 34 then
                (if w < 33 then 0x8008028a00208020 else 0x00020200a20a0002)
              else
                (if w < 35 then 0xa000202088000008 else 0x0220820228000808)
            else
              if w < 38 then
                (if w < 37 then 0x00208828200000a0 else 0x008208008220a208)
              else
                (if w < 39 then 0x0000220808008220 else 0x20a0880802000080)
          else
            if w < 44 then
              if w < 42 then
                (if w < 41 then 0x2202000280080000 else 0x8820808a00800200)
              else
                (if w < 43 then 0x20200a0082880822 else 0x000a20a002008002)
            else
              if w < 46 then
                (if w < 45 then 0x8000220808220008 else 0x0800802020820080)
              else
                (if w < 47 then 0x028000000a082200 else 0x0820020220008808)
        else
          if w < 56 then
            if w < 52 then
              if w < 50 then
                (if w < 49 then 0x0002802000020880 else 0x0088200288000002)
              else
                (if w < 51 then 0x0a28000020220208 else 0x0882082800000080)
            else
              if w < 54 then
                (if w < 53 then 0xa00028028008800a else 0x0200020000208000)
              else
                (if w < 55 then 0x20800808000028a2 else 0xa00800a008282280)
          else
            if w < 60 then
              if w < 58 then
                (if w < 57 then 0x0820808220800200 else 0x2022080022800800)
              else
                (if w < 59 then 0x0282000008208080 else 0x0200a00008220008)
            else
              if w < 62 then
                (if w < 61 then 0x0002022000802880 else 0x800008800a08a088)
              else
                (if w < 63 then 0x0828208a00200000 else 0x28008200020a0000)
    else
      if w < 96 then
        if w < 80 then
          if w < 72 then
            if w < 68 then
              if w < 66 then
                (if w < 65 then 0xa200082280008008 else 0x0a08020000020000)
              else
                (if w < 67 then 0x08028028200a00a0 else 0x200a008000000202)
            else
              if w < 70 then
                (if w < 69 then 0x0200208000200820 else 0x00008208820000a0)
              else
                (if w < 71 then 0x000008a20800200a else 0x0820808000820028)
          else
            if w < 76 then
              if w < 74 then
                (if w < 73 then 0x00820a08a0002000 else 0x220a000080080082)
              else
                (if w < 75 then 0x8228800000808000 else 0x2000000080022002)
            else
              if w < 78 then
                (if w < 77 then 0x0080208002002080 else 0x0800228020808228)
              else
                (if w < 79 then 0x08008000a00a0882 else 0x8208280082200008)
        else
          if w < 88 then
            if w < 84 then
              if w < 82 then
                (if w < 81 then 0x0808800208000000 else 0x0022880002002020)
              else
                (if w < 83 then 0x2082000282002000 else 0x0000008800200800)
            else
              if w < 86 then
                (if w < 85 then 0x20800a2080820820 else 0xa00008a08000020a)
              else
                (if w < 87 then 0x0820000008828008 else 0x0080000000802022)
          else
            if w < 92 then
              if w < 90 then
                (if w < 89 then 0x220800200a288280 else 0x0020a20000208020)
              else
                (if w < 91 then 0x2020820080880000 else 0x028028220a088008)
            else
              if w < 94 then
                (if w < 93 then 0x0008008800008200 else 0x0880000820000002)
              else
                (if w < 95 then 0x8208002088202000 else 0x8028020200200a00)
      else
        if w < 112 then
          if w < 104 then
            if w < 100 then
              if w < 98 then
                (if w < 97 then 0x08a0000020080080 else 0xa082008000202208)
              else
                (if w < 99 then 0x0208208028008020 else 0x2020082082820082)
            else
              if w < 102 then
                (if w < 101 then 0x000a000008200000 else 0x0200000008020220)
              else
                (if w < 103 then 0x00220a0802880002 else 0x2000200008008080)
          else
            if w < 108 then
              if w < 106 then
                (if w < 105 then 0x8020a00a00820028 else 0x28000a0000022000)
              else
                (if w < 107 then 0x0202288000080280 else 0x8808000800a08200)
            else
              if w < 110 then
                (if w < 109 then 0x0882802800000020 else 0x8008082002208082)
              else
                (if w < 111 then 0x8000008020020008 else 0x0080800002820020)
        else
          if w < 120 then
            if w < 116 then
              if w < 114 then
                (if w < 113 then 0x2008288002080200 else 0x0008000000208820)
              else
                (if w < 115 then 0x00a0002802002802 else 0x0208000200000200)
            else
              if w < 118 then
                (if w < 117 then 0x8220000a08000200 else 0x2822020820080802)
              else
                (if w < 119 then 0x008800a082200280 else 0x0220000208800020)
          else
            if w < 124 then
              if w < 122 then
                (if w < 121 then 0x2000882000880882 else 0x000220000000a200)
              else
                (if w < 123 then 0x0800200200208200 else 0x20808008200008a2)
            else
              if w < 126 then
                (if w < 125 then 0x020000000800a002 else 0x0820008000020a00)
              else
                (if w < 127 then 0x0820802022820020 else 0x8008088200080000)
  else
    if w < 192 then
      if w < 160 then
        if w < 144 then
          if w < 136 then
            if w < 132 then
              if w < 130 then
                (if w < 129 then 0x0008228028020000 else 0x2080022880022080)
              else
                (if w < 131 then 0x0202080200000200 else 0x8800a08800000028)
            else
              if w < 134 then
                (if w < 133 then 0x0020000000082000 else 0x200800008a008202)
              else
                (if w < 135 then 0x0028800200a00020 else 0x0822022020800082)
          else
            if w < 140 then
              if w < 138 then
                (if w < 137 then 0x0202082208008208 else 0x8028008800008800)
              else
                (if w < 139 then 0x20800008a00200a0 else 0x0080202208000000)
            else
              if w < 142 then
                (if w < 141 then 0x0028828000000a08 else 0x00000808020a0020)
              else
                (if w < 143 then 0x8002208000208008 else 0x0208800820200220)
        else
          if w < 152 then
            if w < 148 then
              if w < 146 then
                (if w < 145 then 0x2000020002800820 else 0xa20008808000200a)
              else
                (if w < 147 then 0x0820800208000020 else 0x08a00000a2802820)
            else
              if w < 150 then
                (if w < 149 then 0x2002008002080082 else 0x0008000000008808)
              else
                (if w < 151 then 0x20020800a0882002 else 0x028000020200a000)
          else
            if w < 156 then
              if w < 154 then
                (if w < 153 then 0x8820028000208820 else 0x0800822002080800)
              else
                (if w < 155 then 0x000820008800800a else 0x0020800020200a08)
            else
              if w < 158 then
                (if w < 157 then 0x00a0000002800000 else 0x8088280080282000)
              else
                (if w < 159 then 0x0208808028200000 else 0x0000800800020022)
      else
        if w < 176 then
          if w < 168 then
            if w < 164 then
              if w < 162 then
                (if w < 161 then 0xa002000288082088 else 0x0020008228020200)
              else
                (if w < 163 then 0x2800000080800002 else 0x008020008a200002)
            else
              if w < 166 then
                (if w < 165 then 0x8000000a00020028 else 0x0020822020000080)
              else
                (if w < 167 then 0x8000088208008088 else 0x0008220800a00008)
          else
            if w < 172 then
              if w < 170 then
                (if w < 169 then 0x0000802020080002 else 0x0008282080208000)
              else
                (if w < 171 then 0x0a00000020800a08 else 0x0802080820002020)
            else
              if w < 174 then
                (if w < 173 then 0xa00a008000080000 else 0x0800a20000208800)
              else
                (if w < 175 then 0x2000022802802000 else 0x2208088000002000)
        else
          if w < 184 then
            if w < 180 then
              if w < 178 then
                (if w < 177 then 0x0220800800808200 else 0x0080020002800002)
              else
                (if w < 179 then 0x0088200080080082 else 0x8000820a08008800)
            else
              if w < 182 then
                (if w < 181 then 0x08000000a0000080 else 0x0002002200002208)
              else
                (if w < 183 then 0x0028020220000200 else 0x00000000800800a0)
          else
            if w < 188 then
              if w < 186 then
                (if w < 185 then 0x828820208200208a else 0x8200800008800000)
              else
                (if w < 187 then 0x0082002820880020 else 0x000008800008200a)
            else
              if w < 190 then
                (if w < 189 then 0x0000028000020a20 else 0x2020800000822822)
              else
                (if w < 191 then 0x000808200000000a else 0x0220208028028008)
    else
      if w < 224 then
        if w < 208 then
          if w < 200 then
            if w < 196 then
              if w < 194 then
                (if w < 193 then 0x0880020800002002 else 0x220200800a200000)
              else
                (if w < 195 then 0x8200020800220020 else 0x2800802080820880)
            else
              if w < 198 then
                (if w < 197 then 0x0200208202000208 else 0x8008208220000828)
              else
                (if w < 199 then 0x0002020082020000 else 0x8080200008200088)
          else
            if w < 204 then
              if w < 202 then
                (if w < 201 then 0x0020020020a00200 else 0x08a0880822000000)
              else
                (if w < 203 then 0x0088208082002000 else 0x0208220000028a00)
            else
              if w < 206 then
                (if w < 205 then 0x0020882000000080 else 0x8208088088000082)
              else
                (if w < 207 then 0x0200200a00000008 else 0x2002080000080802)
        else
          if w < 216 then
            if w < 212 then
              if w < 210 then
                (if w < 209 then 0x008000000a088002 else 0x0000220800a00020)
              else
                (if w < 211 then 0x0800802020820802 else 0x8002000200080200)
            else
              if w < 214 then
                (if w < 213 then 0x0808200020800200 else 0x2882802000020002)
              else
                (if w < 215 then 0xa08000020a00a002 else 0x0000808020200008)
          else
            if w < 220 then
              if w < 218 then
                (if w < 217 then 0x08a20008000200a0 else 0x000028020208a000)
              else
                (if w < 219 then 0x0a00a00000008800 else 0x0080020800022000)
            else
              if w < 222 then
                (if w < 221 then 0x800000000800008a else 0x8020000220008220)
              else
                (if w < 223 then 0x00000a0800002000 else 0x008a000080200200)
      else
        if w < 240 then
          if w < 232 then
            if w < 228 then
              if w < 226 then
                (if w < 225 then 0x0028000200000820 else 0x2002802080880882)
              else
                (if w < 227 then 0x0080008002008000 else 0x8000000a20a08220)
            else
              if w < 230 then
                (if w < 229 then 0x2000822820000002 else 0x2200080008002002)
              else
                (if w < 231 then 0x8808808208220808 else 0x0800882020002000)
          else
            if w < 236 then
              if w < 234 then
                (if w < 233 then 0x0002088080280008 else 0x0200208808020800)
              else
                (if w < 235 then 0x0080022000000080 else 0x2008082200202000)
            else
              if w < 238 then
                (if w < 237 then 0x0200200a08020008 else 0x0802000082080020)
              else
                (if w < 239 then 0x028020a088000202 else 0x8020000a00820808)
        else
          if w < 248 then
            if w < 244 then
              if w < 242 then
                (if w < 241 then 0x0020020080822002 else 0x0002082008088008)
              else
                (if w < 243 then 0x8020008000800220 else 0x00820000a0020080)
            else
              if w < 246 then
                (if w < 245 then 0x808820028a002008 else 0x0a28800000000008)
              else
                (if w < 247 then 0x0820880020820020 else 0x0008000000008202)
          else
            if w < 252 then
              if w < 250 then
                (if w < 249 then 0x0008820820028220 else 0x0080002800800002)
              else
                (if w < 251 then 0xa200000200000082 else 0x8000808208800228)
            else
              if w < 254 then
                (if w < 253 then 0x2880000000002800 else 0x220000a082000002)
              else
                (if w < 255 then 0x8000200000020800 else 0x20020a0020082000)

def checkWordBits (base val : ℕ) : ℕ → Bool
  | 0 => true
  | b + 1 =>
    (if (val / 2 ^ b) % 2 == 1 then checkSmallFuel 64 (base + b) else true) &&
      checkWordBits base val b

private theorem checkWordBits_sound (base val : ℕ) :
    ∀ k : ℕ, checkWordBits base val k = true →
      ∀ b < k, (val / 2 ^ b) % 2 = 1 → Nat.Prime (base + b) := by
  intro k
  induction k with
  | zero => intro _ b hb; omega
  | succ k ih =>
    intro h b hb hbit
    unfold checkWordBits at h
    simp only [Bool.and_eq_true] at h
    by_cases hbk : b = k
    · subst hbk
      have hchk := h.1
      simp only [hbit, beq_self_eq_true, ↓reduceIte] at hchk
      exact prime_of_checkSmallFuel hchk
    · exact ih h.2 b (by omega) hbit

def checkAllWords : ℕ → Bool
  | 0 => true
  | w + 1 => checkWordBits (w * 64) (smallPrimeWord w) 64 && checkAllWords w

private theorem checkAllWords_sound :
    ∀ n : ℕ, checkAllWords n = true →
      ∀ w < n, ∀ b < 64, (smallPrimeWord w / 2 ^ b) % 2 = 1 → Nat.Prime (w * 64 + b) := by
  intro n
  induction n with
  | zero => intro _ w hw; omega
  | succ n ih =>
    intro h w hw b hb hbit
    unfold checkAllWords at h
    simp only [Bool.and_eq_true] at h
    by_cases hwn : w = n
    · subst hwn
      exact checkWordBits_sound (w * 64) (smallPrimeWord w) 64 h.1 b hb hbit
    · exact ih h.2 w (by omega) b hb hbit

private theorem smallPrimeWords_ok : checkAllWords 256 = true := by
  decide +kernel

def isSmallPrime (q : ℕ) : Bool :=
  decide (q < 16384) && ((smallPrimeWord (q / 64) / 2 ^ (q % 64)) % 2 == 1)

theorem prime_of_isSmallPrime {q : ℕ} (h : isSmallPrime q = true) : Nat.Prime q := by
  unfold isSmallPrime at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hpr := checkAllWords_sound 256 smallPrimeWords_ok (q / 64) (by omega) (q % 64) (by omega) h.2
  have hq : q / 64 * 64 + q % 64 = q := by omega
  rwa [hq] at hpr

/-! ### Flat depth-1 Pocklington primality certificates -/

inductive PrimeCert where
  | small (p : ℕ)
  | pock1 (p a q u : ℕ)
  | pock2 (p a e2 u2 q uq : ℕ)
  | pock3 (p a e2 u2 q1 u1 q2 uq2 : ℕ)

def PrimeCert.val : PrimeCert → ℕ
  | .small p => p
  | .pock1 p _ _ _ => p
  | .pock2 p _ _ _ _ _ => p
  | .pock3 p _ _ _ _ _ _ _ => p

def checkFac (p a q u : ℕ) : Bool :=
  forceNatBool (powMod a ((p - 1) / q) p) fun x =>
    decide (1 < x) && ((u * (x - 1)) % p == 1)

def checkCert : PrimeCert → Bool
  | .small p => checkSmallFuel 256 p
  | .pock1 p a q u =>
    decide (3 ≤ p) && decide (p < 134217728) && isSmallPrime q &&
      decide (p < q * q) && ((p - 1) % q == 0) && (powMod a (p - 1) p == 1) &&
      checkFac p a q u
  | .pock2 p a e2 u2 q uq =>
    let F := 2 ^ e2 * q
    decide (3 ≤ p) && decide (p < 134217728) && decide (1 ≤ e2) &&
      decide (p < F * F) && ((p - 1) % F == 0) && (powMod a (p - 1) p == 1) &&
      checkFac p a 2 u2 &&
      (q == 1 || (isSmallPrime q && checkFac p a q uq))
  | .pock3 p a e2 u2 q1 u1 q2 uq2 =>
    let F := 2 ^ e2 * q1 * q2
    decide (3 ≤ p) && decide (p < 134217728) && decide (1 ≤ e2) &&
      isSmallPrime q1 && isSmallPrime q2 &&
      decide (p < F * F) && ((p - 1) % F == 0) && (powMod a (p - 1) p == 1) &&
      checkFac p a 2 u2 && checkFac p a q1 u1 && checkFac p a q2 uq2

private theorem checkFac_sound {p a q u : ℕ} (hp_lt : p < 134217728) (h : checkFac p a q u = true) :
    1 < a ^ ((p - 1) / q) % p ∧ (u * (a ^ ((p - 1) / q) % p - 1)) % p = 1 := by
  unfold checkFac at h
  rw [forceNatBool_eq] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hdiv_lt : (p - 1) / q < 134217728 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  rwa [powMod_eq hdiv_lt] at h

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

theorem prime_of_checkCert {c : PrimeCert} (h : checkCert c = true) : Nat.Prime c.val := by
  cases c with
  | small p =>
    exact prime_of_checkSmallFuel h
  | pock1 p a q u =>
    unfold checkCert at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨hp3, hp_lt⟩, hq_sp⟩, hsq⟩, hdvd_mod⟩, hpow⟩, hfac⟩
    have hq_pr : Nat.Prime q := prime_of_isSmallPrime hq_sp
    rw [powMod_eq (by omega)] at hpow
    refine pocklington_step hp3 hq_pr.one_lt hsq (Nat.dvd_of_mod_eq_zero hdvd_mod) hpow ?_
    intro r hr hrdvd
    have hrq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq_pr).mp hrdvd
    subst hrq
    exact ⟨u, checkFac_sound hp_lt hfac⟩
  | pock2 p a e2 u2 q uq =>
    unfold checkCert at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨hp3, hp_lt⟩, he2⟩, hsq⟩, hdvd_mod⟩, hpow⟩, hfac2⟩, hq_case⟩
    rw [powMod_eq (by omega)] at hpow
    have h2e : 2 ≤ 2 ^ e2 := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ e2 := Nat.pow_le_pow_right (by omega) he2
    rcases hq_case with rfl | ⟨hq_sp, hfacq⟩
    · refine pocklington_step hp3 (by omega) hsq (Nat.dvd_of_mod_eq_zero hdvd_mod) hpow ?_
      intro r hr hrdvd
      rw [mul_one] at hrdvd
      have hr2 : r ∣ 2 := hr.dvd_of_dvd_pow hrdvd
      have : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr2
      subst this
      exact ⟨u2, checkFac_sound hp_lt hfac2⟩
    · have hq_pr : Nat.Prime q := prime_of_isSmallPrime hq_sp
      have hF1 : 1 < 2 ^ e2 * q := by nlinarith [hq_pr.two_le]
      refine pocklington_step hp3 hF1 hsq (Nat.dvd_of_mod_eq_zero hdvd_mod) hpow ?_
      intro r hr hrdvd
      rcases hr.dvd_mul.mp hrdvd with h1 | h2
      · have hr2 : r ∣ 2 := hr.dvd_of_dvd_pow h1
        have : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr2
        subst this
        exact ⟨u2, checkFac_sound hp_lt hfac2⟩
      · have : r = q := (Nat.prime_dvd_prime_iff_eq hr hq_pr).mp h2
        subst this
        exact ⟨uq, checkFac_sound hp_lt hfacq⟩
  | pock3 p a e2 u2 q1 u1 q2 uq2 =>
    unfold checkCert at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp3, hp_lt⟩, he2⟩, hq1_sp⟩, hq2_sp⟩, hsq⟩, hdvd_mod⟩, hpow⟩,
      hfac2⟩, hfac1⟩, hfacq2⟩
    rw [powMod_eq (by omega)] at hpow
    have hq1_pr : Nat.Prime q1 := prime_of_isSmallPrime hq1_sp
    have hq2_pr : Nat.Prime q2 := prime_of_isSmallPrime hq2_sp
    have h2e : 2 ≤ 2 ^ e2 := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ e2 := Nat.pow_le_pow_right (by omega) he2
    have hF1 : 1 < 2 ^ e2 * q1 * q2 := by
      have h12 : 2 ≤ 2 ^ e2 * q1 := by nlinarith [hq1_pr.two_le]
      nlinarith [hq2_pr.two_le]
    refine pocklington_step hp3 hF1 hsq (Nat.dvd_of_mod_eq_zero hdvd_mod) hpow ?_
    intro r hr hrdvd
    rcases hr.dvd_mul.mp hrdvd with h12 | h3
    · rcases hr.dvd_mul.mp h12 with h1 | h2
      · have hr2 : r ∣ 2 := hr.dvd_of_dvd_pow h1
        have : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr2
        subst this
        exact ⟨u2, checkFac_sound hp_lt hfac2⟩
      · have : r = q1 := (Nat.prime_dvd_prime_iff_eq hr hq1_pr).mp h2
        subst this
        exact ⟨u1, checkFac_sound hp_lt hfac1⟩
    · have : r = q2 := (Nat.prime_dvd_prime_iff_eq hr hq2_pr).mp h3
      subst this
      exact ⟨uq2, checkFac_sound hp_lt hfacq2⟩

/-! ### 64-bucket piecewise harmonic upper bound `logHi` on `Real.log` -/

def SCALE : ℕ := 100000
def LOG2_HI : ℕ := 69315

def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

def harmSpec : ℕ → ℕ
  | 0 => 0
  | d + 1 => harmSpec d + ceilDiv SCALE (64 + d)

def harmFast (d : ℕ) : ℕ :=
  if d < 32 then
    if d < 16 then
      if d < 8 then
        if d < 4 then
          if d < 2 then
            (if d < 1 then 0 else 1563)
          else
            (if d < 3 then 3102 else 4618)
        else
          if d < 6 then
            (if d < 5 then 6111 else 7582)
          else
            (if d < 7 then 9032 else 10461)
      else
        if d < 12 then
          if d < 10 then
            (if d < 9 then 11870 else 13259)
          else
            (if d < 11 then 14629 else 15981)
        else
          if d < 14 then
            (if d < 13 then 17315 else 18631)
          else
            (if d < 15 then 19930 else 21213)
    else
      if d < 24 then
        if d < 20 then
          if d < 18 then
            (if d < 17 then 22479 else 23729)
          else
            (if d < 19 then 24964 else 26184)
        else
          if d < 22 then
            (if d < 21 then 27389 else 28580)
          else
            (if d < 23 then 29757 else 30920)
      else
        if d < 28 then
          if d < 26 then
            (if d < 25 then 32070 else 33207)
          else
            (if d < 27 then 34331 else 35443)
        else
          if d < 30 then
            (if d < 29 then 36542 else 37629)
          else
            (if d < 31 then 38705 else 39769)
  else
    if d < 48 then
      if d < 40 then
        if d < 36 then
          if d < 34 then
            (if d < 33 then 40822 else 41864)
          else
            (if d < 35 then 42895 else 43916)
        else
          if d < 38 then
            (if d < 37 then 44927 else 45927)
          else
            (if d < 39 then 46918 else 47899)
      else
        if d < 44 then
          if d < 42 then
            (if d < 41 then 48870 else 49832)
          else
            (if d < 43 then 50785 else 51729)
        else
          if d < 46 then
            (if d < 45 then 52664 else 53590)
          else
            (if d < 47 then 54508 else 55418)
    else
      if d < 56 then
        if d < 52 then
          if d < 50 then
            (if d < 49 then 56319 else 57212)
          else
            (if d < 51 then 58097 else 58975)
        else
          if d < 54 then
            (if d < 53 then 59845 else 60708)
          else
            (if d < 55 then 61563 else 62411)
      else
        if d < 60 then
          if d < 58 then
            (if d < 57 then 63252 else 64086)
          else
            (if d < 59 then 64913 else 65733)
        else
          if d < 62 then
            (if d < 61 then 66547 else 67354)
          else
            if d < 63 then
              68154
            else
              (if d < 64 then 68948 else 69736)

private def checkHarmAux : ℕ → Bool
  | 0 => true
  | n + 1 => (harmFast n == harmSpec n) && checkHarmAux n

private theorem checkHarmAux_sound :
    ∀ n : ℕ, checkHarmAux n = true → ∀ d < n, harmFast d = harmSpec d := by
  intro n
  induction n with
  | zero => intro _ d hd; omega
  | succ n ih =>
    intro h d hd
    unfold checkHarmAux at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    by_cases hdn : d = n
    · subst hdn; exact h.1
    · exact ih h.2 d (by omega)

private theorem harmFast_ok : checkHarmAux 65 = true := by
  decide +kernel

theorem harmFast_eq {d : ℕ} (hd : d ≤ 64) : harmFast d = harmSpec d :=
  checkHarmAux_sound 65 harmFast_ok d (by omega)

private theorem log_div_64_le (d : ℕ) :
    Real.log (((64 + d : ℕ) : ℝ) / 64) ≤ (harmSpec d : ℝ) / (SCALE : ℝ) := by
  induction d with
  | zero =>
    simp [harmSpec]
  | succ d ih =>
    have hd_pos : (0 : ℝ) < (64 + d : ℕ) := by positivity
    have hd1_pos : (0 : ℝ) < (64 + (d + 1) : ℕ) := by positivity
    have hsplit : (((64 + (d + 1) : ℕ) : ℝ) / 64) =
        (((64 + d : ℕ) : ℝ) / 64) * (((64 + (d + 1) : ℕ) : ℝ) / ((64 + d : ℕ) : ℝ)) := by
      field_simp
    rw [hsplit, Real.log_mul (by positivity) (by positivity)]
    have hstep : Real.log (((64 + (d + 1) : ℕ) : ℝ) / ((64 + d : ℕ) : ℝ)) ≤
        1 / ((64 + d : ℕ) : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hd1_pos hd_pos)
      have hsub : ((64 + (d + 1) : ℕ) : ℝ) / ((64 + d : ℕ) : ℝ) - 1 = 1 / ((64 + d : ℕ) : ℝ) := by
        push_cast
        field_simp
        ring
      linarith
    have hceil_nat : SCALE ≤ ceilDiv SCALE (64 + d) * (64 + d) := by
      unfold ceilDiv
      have hpos : 0 < 64 + d := by omega
      have hdm := Nat.div_add_mod (SCALE + (64 + d) - 1) (64 + d)
      have hmod : (SCALE + (64 + d) - 1) % (64 + d) < 64 + d := Nat.mod_lt _ hpos
      rw [mul_comm] at hdm
      omega
    have hceil : (1 : ℝ) / ((64 + d : ℕ) : ℝ) ≤ (ceilDiv SCALE (64 + d) : ℝ) / (SCALE : ℝ) := by
      rw [div_le_div_iff₀ hd_pos (by unfold SCALE; norm_num : (0 : ℝ) < (SCALE : ℝ))]
      have hcast : (SCALE : ℝ) ≤ (ceilDiv SCALE (64 + d) : ℝ) * ((64 + d : ℕ) : ℝ) := by
        exact_mod_cast hceil_nat
      linarith
    have hrhs : (harmSpec (d + 1) : ℝ) / (SCALE : ℝ) =
        (harmSpec d : ℝ) / (SCALE : ℝ) + (ceilDiv SCALE (64 + d) : ℝ) / (SCALE : ℝ) := by
      change ((harmSpec d + ceilDiv SCALE (64 + d) : ℕ) : ℝ) / (SCALE : ℝ) = _
      rw [Nat.cast_add, add_div]
    linarith

def bitLenAux (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | fuel + 1 => if n == 0 then 0 else 1 + bitLenAux (n / 2) fuel

def bitLen (n : ℕ) : ℕ := bitLenAux n 28

private theorem bitLenAux_spec :
    ∀ (fuel n : ℕ), 0 < n → n < 2 ^ fuel →
      2 ^ (bitLenAux n fuel - 1) ≤ n ∧ n < 2 ^ (bitLenAux n fuel) := by
  intro fuel
  induction fuel with
  | zero => intro n hn hlt; simp at hlt; omega
  | succ fuel ih =>
    intro n hn hlt
    unfold bitLenAux
    have hne : (n == 0) = false := beq_false_of_ne (by omega)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    by_cases hn1 : n = 1
    · subst hn1
      have h0 : bitLenAux 0 fuel = 0 := by cases fuel <;> rfl
      simp [h0]
    · have hd_pos : 0 < n / 2 := by omega
      have hd_lt : n / 2 < 2 ^ fuel := by
        have h2 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      obtain ⟨hlo, hhi⟩ := ih (n / 2) hd_pos hd_lt
      have hbl_pos : 1 ≤ bitLenAux (n / 2) fuel := by
        by_contra h0
        have : bitLenAux (n / 2) fuel = 0 := by omega
        rw [this, pow_zero] at hhi
        omega
      have hsub : 1 + bitLenAux (n / 2) fuel - 1 = (bitLenAux (n / 2) fuel - 1) + 1 := by omega
      constructor
      · rw [hsub, pow_succ']
        omega
      · rw [add_comm 1, pow_succ']
        omega

def logHi (n : ℕ) : ℕ :=
  let k := bitLen n - 7
  let m := n / 2 ^ k + 1
  (k + 6) * LOG2_HI + harmFast (m - 64)

theorem log_le_logHi {n : ℕ} (hn_lo : 64 ≤ n) (hn_hi : n < 134217728) :
    Real.log (n : ℝ) ≤ (logHi n : ℝ) / (SCALE : ℝ) := by
  have hbl := bitLenAux_spec 28 n (by omega) (by omega)
  change 2 ^ (bitLen n - 1) ≤ n ∧ n < 2 ^ bitLen n at hbl
  have hbl7 : 7 ≤ bitLen n := by
    by_contra hlt
    have hle : bitLen n ≤ 6 := by omega
    have hpow : 2 ^ bitLen n ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) hle
    omega
  set k := bitLen n - 7 with hk_def
  have hbl_eq : bitLen n = k + 7 := by omega
  have hbl_sub : bitLen n - 1 = k + 6 := by omega
  rcases hbl with ⟨hbl1, hbl2⟩
  have hlo : 2 ^ (k + 6) ≤ n := by rwa [hbl_sub] at hbl1
  have hhi : n < 2 ^ (k + 7) := by rwa [hbl_eq] at hbl2
  have h2k_pos : 0 < 2 ^ k := Nat.pos_of_ne_zero (by positivity)
  have hdiv_lo : 64 ≤ n / 2 ^ k := by
    have : 64 * 2 ^ k = 2 ^ (k + 6) := by rw [pow_add]; ring
    exact (Nat.le_div_iff_mul_le h2k_pos).mpr (by omega)
  have hdiv_hi : n / 2 ^ k < 128 := by
    have : 128 * 2 ^ k = 2 ^ (k + 7) := by rw [pow_add]; ring
    exact (Nat.div_lt_iff_lt_mul h2k_pos).mpr (by omega)
  set m := n / 2 ^ k + 1 with hm_def
  have hm_lo : 65 ≤ m := by omega
  have hm_hi : m ≤ 128 := by omega
  have hn_lt_m : n < m * 2 ^ k := by
    have hdm := Nat.div_add_mod n (2 ^ k)
    have hmod := Nat.mod_lt n h2k_pos
    rw [hm_def, add_mul, one_mul]
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hn_lt_real : (n : ℝ) ≤ ((m : ℝ) / 64) * (2 : ℝ) ^ (k + 6) := by
    have hcast : (n : ℝ) < (m : ℝ) * (2 : ℝ) ^ k := by exact_mod_cast hn_lt_m
    have hpow : ((m : ℝ) / 64) * (2 : ℝ) ^ (k + 6) = (m : ℝ) * (2 : ℝ) ^ k := by
      rw [pow_add]; norm_num; ring
    linarith
  have hlog_le : Real.log (n : ℝ) ≤ Real.log ((m : ℝ) / 64) + ((k + 6 : ℕ) : ℝ) * Real.log 2 := by
    calc Real.log (n : ℝ)
        ≤ Real.log (((m : ℝ) / 64) * (2 : ℝ) ^ (k + 6)) := Real.log_le_log hn_pos hn_lt_real
      _ = Real.log ((m : ℝ) / 64) + Real.log ((2 : ℝ) ^ (k + 6)) :=
          Real.log_mul (by positivity) (by positivity)
      _ = Real.log ((m : ℝ) / 64) + ((k + 6 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
  have hlog2 : Real.log 2 ≤ (LOG2_HI : ℝ) / (SCALE : ℝ) := by
    unfold LOG2_HI SCALE
    linarith [Real.log_two_lt_d9]
  have hm_eq : (m : ℝ) = ((64 + (m - 64) : ℕ) : ℝ) := by
    exact_mod_cast (show m = 64 + (m - 64) by omega)
  have hharm : Real.log ((m : ℝ) / 64) ≤ (harmFast (m - 64) : ℝ) / (SCALE : ℝ) := by
    rw [hm_eq, harmFast_eq (by omega)]
    exact log_div_64_le (m - 64)
  have hlogHi_eq : logHi n = (k + 6) * LOG2_HI + harmFast (m - 64) := rfl
  rw [hlogHi_eq]
  push_cast
  have hmul : ((k : ℝ) + 6) * Real.log 2 ≤ ((k : ℝ) + 6) * ((LOG2_HI : ℝ) / (SCALE : ℝ)) :=
    mul_le_mul_of_nonneg_left hlog2 (by positivity)
  have hadd : ((k : ℝ) + 6) * ((LOG2_HI : ℝ) / (SCALE : ℝ)) + (harmFast (m - 64) : ℝ) / (SCALE : ℝ) =
      (((k : ℝ) + 6) * (LOG2_HI : ℝ) + (harmFast (m - 64) : ℝ)) / (SCALE : ℝ) := by ring
  push_cast at hlog_le
  linarith

/-! ### Monotonicity of `x ↦ x + x / (log x)^3` and prime ladder soundness -/

theorem exp_three_lt_89693 : Real.exp 3 < (89693 : ℝ) := by
  have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  calc Real.exp 3 = Real.exp ((3 : ℕ) * (1 : ℝ)) := by norm_num
    _ = (Real.exp 1) ^ 3 := Real.exp_nat_mul 1 3
    _ < 3 ^ 3 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
    _ < 89693 := by norm_num

theorem add_div_log_cube_mono :
    MonotoneOn (fun x : ℝ => x + x / (Real.log x) ^ (3 : ℕ)) (Set.Ici (Real.exp 3)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici (Real.exp 3))
  · refine continuousOn_id.add (continuousOn_id.div ?_ ?_)
    · exact (Real.continuousOn_log.mono fun x hx =>
        ne_of_gt ((Real.exp_pos 3).trans_le hx)).pow 3
    · intro x hx
      have hlog3 : (3 : ℝ) ≤ Real.log x := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 3) hx
      positivity
  · intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := (Real.exp_pos 3).trans hx
    have hlog3 : (3 : ℝ) < Real.log x := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 3) hx
    have hlog_ne : (Real.log x) ^ (3 : ℕ) ≠ 0 := by positivity
    have hd_log : HasDerivAt (fun t => (Real.log t) ^ (3 : ℕ))
        (3 * (Real.log x) ^ (2 : ℕ) * x⁻¹) x := by
      have h := (Real.hasDerivAt_log hx_pos.ne').pow 3
      simpa [Pi.pow_def] using h
    exact ((hasDerivAt_id x).add ((hasDerivAt_id x).div hd_log hlog_ne)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := (Real.exp_pos 3).trans hx
    have hlog3 : (3 : ℝ) < Real.log x := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 3) hx
    have hlog_ne : (Real.log x) ^ (3 : ℕ) ≠ 0 := by positivity
    have hd_log : HasDerivAt (fun t => (Real.log t) ^ (3 : ℕ))
        (3 * (Real.log x) ^ (2 : ℕ) * x⁻¹) x := by
      have h := (Real.hasDerivAt_log hx_pos.ne').pow 3
      simpa [Pi.pow_def] using h
    have hd : HasDerivAt (fun t => t + t / (Real.log t) ^ (3 : ℕ))
        (1 + (1 * (Real.log x) ^ (3 : ℕ) - x * (3 * (Real.log x) ^ (2 : ℕ) * x⁻¹)) /
          ((Real.log x) ^ (3 : ℕ)) ^ 2) x :=
      (hasDerivAt_id x).add ((hasDerivAt_id x).div hd_log hlog_ne)
    rw [hd.deriv]
    have hnum : 0 ≤ 1 * (Real.log x) ^ (3 : ℕ) - x * (3 * (Real.log x) ^ (2 : ℕ) * x⁻¹) := by
      have hcancel : x * (3 * (Real.log x) ^ (2 : ℕ) * x⁻¹) = 3 * (Real.log x) ^ (2 : ℕ) := by
        field_simp [hx_pos.ne']
      rw [hcancel, one_mul]
      have hsq : 0 ≤ (Real.log x) ^ (2 : ℕ) := by positivity
      nlinarith
    have hfrac : 0 ≤ (1 * (Real.log x) ^ (3 : ℕ) - x * (3 * (Real.log x) ^ (2 : ℕ) * x⁻¹)) /
        ((Real.log x) ^ (3 : ℕ)) ^ 2 := div_nonneg hnum (by positivity)
    linarith

def checkStep (prev p : ℕ) : Bool :=
  decide (prev < p) && decide (prev < 134217728) &&
    forceNatBool (logHi prev) fun lh =>
      decide ((p - prev) * (lh * lh * lh) ≤ prev * 1000000000000000)

def checkLadderAux (prev last : ℕ) : List PrimeCert → Bool
  | [] => prev == last
  | c :: rest =>
    let p := c.val
    checkStep prev p && checkCert c && checkLadderAux p last rest

def checkLadder (start last : ℕ) (certs : List PrimeCert) : Bool :=
  checkLadderAux start last certs

theorem ladder_sound (start last : ℕ) (certs : List PrimeCert)
    (hok : checkLadder start last certs = true) (hstart : 89693 ≤ start) :
    ∀ x : ℝ, (start : ℝ) ≤ x → x < (last : ℝ) →
      IEANTN.HasPrimeInInterval x (x / (Real.log x) ^ (3 : ℝ)) := by
  induction certs generalizing start with
  | nil =>
    intro x hlo hhi
    unfold checkLadder checkLadderAux at hok
    simp only [beq_iff_eq] at hok
    subst hok
    linarith
  | cons c rest ih =>
    intro x hlo hhi
    unfold checkLadder checkLadderAux at hok
    simp only [Bool.and_eq_true] at hok
    rcases hok with ⟨⟨hstep, hcert⟩, hrest⟩
    set p := c.val
    unfold checkStep at hstep
    rw [forceNatBool_eq] at hstep
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep
    rcases hstep with ⟨⟨hlt, hprev_lt⟩, hgap⟩
    by_cases hxp : x < (p : ℝ)
    · have hp_prime : Nat.Prime p := prime_of_checkCert hcert
      refine ⟨p, hp_prime, hxp, ?_⟩
      have hstart_exp : Real.exp 3 ≤ (start : ℝ) := by
        have h1 : (89693 : ℝ) ≤ (start : ℝ) := by exact_mod_cast hstart
        linarith [exp_three_lt_89693]
      have hmono := add_div_log_cube_mono hstart_exp (hstart_exp.trans hlo) hlo
      have hlog_pos : 0 < Real.log (start : ℝ) := by
        have h1 : (1 : ℝ) < (start : ℝ) := by
          have : (89693 : ℝ) ≤ (start : ℝ) := by exact_mod_cast hstart
          linarith
        exact Real.log_pos h1
      have hlog_le : Real.log (start : ℝ) ≤ (logHi start : ℝ) / (SCALE : ℝ) :=
        log_le_logHi (by omega) hprev_lt
      have hlh_pos : (0 : ℝ) < (logHi start : ℝ) / (SCALE : ℝ) := lt_of_lt_of_le hlog_pos hlog_le
      have hgap_real : ((p : ℝ) - (start : ℝ)) * ((logHi start : ℝ) / (SCALE : ℝ)) ^ (3 : ℕ) ≤
          (start : ℝ) := by
        have hcast : ((p - start : ℕ) : ℝ) * ((logHi start : ℝ) * (logHi start : ℝ) * (logHi start : ℝ)) ≤
            (start : ℝ) * (1000000000000000 : ℝ) := by
          exact_mod_cast hgap
        rw [Nat.cast_sub hlt.le] at hcast
        have hscale_pos : (0 : ℝ) < (SCALE : ℝ) ^ (3 : ℕ) := by unfold SCALE; norm_num
        have hscale_eq : (SCALE : ℝ) ^ (3 : ℕ) = (1000000000000000 : ℝ) := by
          unfold SCALE; norm_num
        rw [div_pow, ← mul_div_assoc, div_le_iff₀ hscale_pos, hscale_eq]
        have hcube : (logHi start : ℝ) ^ (3 : ℕ) =
            (logHi start : ℝ) * (logHi start : ℝ) * (logHi start : ℝ) := by ring
        rwa [hcube]
      have hstep_lh : (p : ℝ) - (start : ℝ) ≤
          (start : ℝ) / ((logHi start : ℝ) / (SCALE : ℝ)) ^ (3 : ℕ) :=
        (le_div_iff₀ (pow_pos hlh_pos 3)).mpr hgap_real
      have hstep_log : (start : ℝ) / ((logHi start : ℝ) / (SCALE : ℝ)) ^ (3 : ℕ) ≤
          (start : ℝ) / (Real.log (start : ℝ)) ^ (3 : ℕ) := by
        apply div_le_div_of_nonneg_left (by positivity) (pow_pos hlog_pos 3)
        exact pow_le_pow_left₀ hlog_pos.le hlog_le 3
      have hrpow : (Real.log x) ^ (3 : ℝ) = (Real.log x) ^ (3 : ℕ) := by
        simp
      rw [hrpow]
      linarith
    · push Not at hxp
      exact ih p hrest (by omega) x hxp hhi


def checkChunks (prev last : ℕ) : List (ℕ × List PrimeCert) → Bool
  | [] => prev == last
  | (mid, cs) :: rest => checkLadderAux prev mid cs && checkChunks mid last rest

theorem chunks_sound (start last : ℕ) (chunks : List (ℕ × List PrimeCert))
    (hok : checkChunks start last chunks = true) (hstart : 89693 ≤ start) :
    ∀ x : ℝ, (start : ℝ) ≤ x → x < (last : ℝ) →
      IEANTN.HasPrimeInInterval x (x / (Real.log x) ^ (3 : ℝ)) := by
  induction chunks generalizing start with
  | nil =>
    intro x hlo hhi
    unfold checkChunks at hok
    simp only [beq_iff_eq] at hok
    subst hok
    linarith
  | cons ch rest ih =>
    rcases ch with ⟨mid, cs⟩
    intro x hlo hhi
    unfold checkChunks at hok
    simp only [Bool.and_eq_true] at hok
    have hmid_ge : start ≤ mid := by
      have aux : ∀ (a b : ℕ) (l : List PrimeCert), checkLadderAux a b l = true → a ≤ b := by
        intro a b l
        induction l generalizing a with
        | nil =>
          intro h
          unfold checkLadderAux at h
          simp only [beq_iff_eq] at h
          omega
        | cons c tl ihtl =>
          intro h
          unfold checkLadderAux at h
          simp only [Bool.and_eq_true] at h
          unfold checkStep at h
          rw [forceNatBool_eq] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          have hle := ihtl c.val h.2
          omega
      exact aux start mid cs hok.1
    by_cases hxm : x < (mid : ℝ)
    · exact ladder_sound start mid cs hok.1 hstart x hlo hxm
    · push Not at hxm
      exact ih mid hok.2 (hstart.trans hmid_ge) x hxm hhi

end Dusart2018Prop54.Pocklington
