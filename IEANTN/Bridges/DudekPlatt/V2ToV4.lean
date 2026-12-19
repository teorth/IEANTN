/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Nodes.DudekPlatt.v2.Conclusions
import IEANTN.Nodes.DudekPlatt.v4.Conclusions

/-!
# Bridge: `DudekPlatt.v2` to `.v4`

Connects the Comparator-verified PrimeNumberTheoremAnd-threshold conclusion
`DudekPlatt.v2.ramanujan_inequality_3915` (`x > exp 3915`, `lean-comparator` receipt run
`46359731920`) by threshold monotonicity to `DudekPlatt.v4.ramanujan_inequality_9401`
(`x > exp 9401`), via `exp 3915 < exp 9401 < x`.

## References

* Adrian W. Dudek and David J. Platt, *On solving a curious inequality of Ramanujan*,
  Exp. Math. **24** (2015), no. 3, 289–294 (`doi:10.1080/10586458.2014.990118`), footnote 1.
-/

namespace IEANTN.Bridges.DudekPlatt

/-- `DudekPlatt.v2.ramanujan_inequality_3915` implies `DudekPlatt.v4.ramanujan_inequality_9401`:
every `x > exp 9401` satisfies `exp 3915 < x` by monotonicity of `Real.exp`. -/
theorem ramanujan_inequality_9401_of_v2
    (h : DudekPlatt.v2.ramanujan_inequality_3915) :
    DudekPlatt.v4.ramanujan_inequality_9401 := by
  intro x hx
  have hlt : Real.exp 3915 < Real.exp 9401 := Real.exp_lt_exp.mpr (by norm_num)
  exact h x (hlt.trans hx)

end IEANTN.Bridges.DudekPlatt
