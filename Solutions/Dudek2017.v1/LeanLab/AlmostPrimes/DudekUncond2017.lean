module

public import LeanLab.AlmostPrimes.DudekOdd12Rebuilt
public import LeanLab.AlmostPrimes.TwistedCheb12

/-!
# Dudek 2017 Theorem 1 for every `N ≥ 3`, run 20261205T1625Z-lean

AI wrote the Lean code. KNOWN mathematics, Dudek 2017 Theorem 1, arXiv 1410.7459. Binary Goldbach
is open.

`dudek_2017`: every `N ≥ 3` is a prime plus a positive square-free number. Even `N` by the PROVED
`U1497DudekAll.dudek_even_split`, odd `N` by the PROVED
`DudekOdd12Rebuilt.dudek_odd_from_ap12_013` fed with the class bound
`TwistedCheb12.ap12LowerFrom_013_1e9`. There is no cited hypothesis: the theorem depends on the
axioms `propext`, `Classical.choice` and `Quot.sound` only.
-/

@[expose] public section


namespace LeanLab.AlmostPrimes.DudekUncond2017

/-- **Dudek 2017 Theorem 1.** Every `N ≥ 3` is `p + m` with `p` prime and `m ≥ 1` square-free. -/
theorem dudek_2017 (N : ℕ) (h3 : 3 ≤ N) :
    ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ Squarefree m ∧ N = p + m := by
  rcases Nat.even_or_odd N with hE | hO
  · obtain ⟨k, hk⟩ := hE
    exact LeanLab.AlmostPrimes.U1497DudekAll.dudek_even_split N ⟨k, hk⟩ (by omega)
  · exact LeanLab.AlmostPrimes.DudekOdd12Rebuilt.dudek_odd_from_ap12_013
      LeanLab.AlmostPrimes.TwistedCheb12.ap12LowerFrom_013_1e9 N hO h3

end LeanLab.AlmostPrimes.DudekUncond2017
