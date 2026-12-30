/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Mathlib.NumberTheory.PrimeCounting
import IEANTN.Nodes.RamareSaouter2003.v2.Conclusions

/-!
# Examples for `RamareSaouter2003.v2`
-/

namespace RamareSaouter2003.v2.Examples

/-- For successive primes `p < q` with `q` strictly above the threshold, the gap is
strictly less than `q / 28314000`. Using real endpoints just below `q` avoids losing
one unit to the closed right endpoint. Equality would make `28314000` a divisor of `q`. -/
example (h : prime_in_short_interval) (n : ℕ) (hq : 10726905041 < Nat.nth Nat.Prime (n + 1)) :
    28314000 * (Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n) < Nat.nth Nat.Prime (n + 1) := by
  let p := Nat.nth Nat.Prime n
  let q := Nat.nth Nat.Prime (n + 1)
  have hne : 28314000 * (q - p) ≠ q := by
    intro heq
    have hd : 28314000 ∣ q := ⟨q - p, heq.symm⟩
    have := (Nat.prime_nth_prime (n + 1)).eq_one_or_self_of_dvd _ hd
    omega
  by_contra! hgap
  have hlt : 28314000 * p < 28313999 * q := by omega
  have hmax : max 10726905041 (28314000 * (p : ℝ) / 28313999) < q := by
    rw [max_lt_iff, div_lt_iff₀ (by norm_num), mul_comm (q : ℝ)]
    exact ⟨by exact_mod_cast hq, by exact_mod_cast hlt⟩
  obtain ⟨x, hx, hxq⟩ := exists_between hmax
  obtain ⟨hx₀, hpx⟩ := max_lt_iff.mp hx
  obtain ⟨r, hr, hlo, hhi⟩ := h x hx₀
  have hrq : r < q := by exact_mod_cast (show (r : ℝ) < q by linarith)
  have hrp : r ≤ p := Nat.le_nth_of_lt_nth_succ hrq hr
  linarith [show (r : ℝ) ≤ p by exact_mod_cast hrp]

end RamareSaouter2003.v2.Examples
