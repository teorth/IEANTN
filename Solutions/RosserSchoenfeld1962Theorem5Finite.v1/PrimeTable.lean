/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import Elementary
open Finset
namespace RS1962Finite
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def primes680 : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677}

lemma primes680_eq : Finset.filter Nat.Prime (Finset.Iic 680) = primes680 := by
  decide +kernel

lemma primes_le_eq_filter {n : ℕ} (hn : n ≤ 680) :
    Finset.filter Nat.Prime (Finset.Iic n) = primes680.filter (fun p => p ≤ n) := by
  rw [← primes680_eq]
  ext p
  simp only [mem_filter, mem_Iic]
  constructor
  · intro hp
    exact ⟨⟨hp.1.trans hn, hp.2⟩, hp.1⟩
  · intro hp
    exact ⟨hp.2, hp.1.2⟩

lemma primeReciprocalSum_le_table (D n c : ℕ) (hD : 0 < D) (hn : n ≤ 680)
    (h : (∑ p ∈ primes680.filter (fun p => p ≤ n), (D / p + 1)) ≤ c) :
    RosserSchoenfeld1962Theorem5.v1.primeReciprocalSum n ≤ (c : ℝ) / D := by
  apply primeReciprocalSum_le_scaled D n c hD
  simpa only [reciprocalSumCeil, primes_le_eq_filter hn] using h

end RS1962Finite
