/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import Solution
import Lean.Util.CollectAxioms

open Lean Elab Command

set_option maxHeartbeats 4000000

run_elab do
  let env ← getEnv
  let wanted : Array Name := #[
    `SchoenfeldRH.Defs,
    `SchoenfeldRH.Lemmas.p6.Perron,
    `SchoenfeldRH.Explicit.Kernel,
    `SchoenfeldRH.Explicit.Weighted,
    `SchoenfeldRH.Lemmas.p4.DigammaAux,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Complex.LogBounds,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.Norm,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.WeierstrassFactor,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.CanonicalProduct,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Meromorphic.DivisorSupport,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorIndex,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.LocallyUniformLimit,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorConvergence,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorUnits,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorFiber,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorComplement,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorPartialProductFactor,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorQuotientConvergence,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorQuotientRemovable,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.Divisor,
    `PrimeNumberTheoremAnd.Mathlib.Topology.MetricSpace.Annulus,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Basic,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Log.PosLog,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Exp,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Log.ExpGrowth,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Growth,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Meromorphic.DivisorHolomorphic,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Log.Dyadic,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization.Summability,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.AbsMax,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.CartanBound,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.CartanInverseFactorBound,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.CartanMajorantBound,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.CartanProductBound,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.BorelCaratheodory,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.ExpPoly,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.ExpPoly.Growth,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization.Growth,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization.Order,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Calculus.Deriv.Polynomial,
    `PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.ZetaFunctionalEquation,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.CompletedXi,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.Basic,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.Trigonometric,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Gamma.IntegralBounds,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.GammaBounds,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Gamma.GammaStirlingAux,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Gamma.StripBounds,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Pow.Real,
    `PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.RiemannZeta,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.Convex,
    `PrimeNumberTheoremAnd.Mathlib.MeasureTheory.Integral.IntegrableOn,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.ImproperIntegrals,
    `PrimeNumberTheoremAnd.Mathlib.Algebra.Order.Floor.Ring,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Pow.Deriv,
    `PrimeNumberTheoremAnd.Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic,
    `PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.RiemannZetaAbelKernel,
    `PrimeNumberTheoremAnd.Mathlib.NumberTheory.AbelSummation,
    `PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.RiemannZetaPartialSum,
    `PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.RiemannZetaAbelContinuation,
    `PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.RiemannZetaConvexity,
    `PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.RiemannZetaStripBound,
    `PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.ZetaFiniteOrder,
    `PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.RiemannZetaValues,
    `PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.RiemannZetaHadamard,
    `SchoenfeldRH.Xi.Basic,
    `SchoenfeldRH.Xi.Hadamard,
    `SchoenfeldRH.Xi.LogDeriv,
    `SchoenfeldRH.Xi.Compat,
    `SchoenfeldRH.ZeroSum.Defs,
    `SchoenfeldRH.ZeroSum.Basic,
    `SchoenfeldRH.Explicit.LogDeriv,
    `SchoenfeldRH.Lemmas.p8.TsumIntegrable,
    `SchoenfeldRH.Explicit.Formula,
    `SchoenfeldRH.Explicit,
    `SchoenfeldRH.ZeroSum.RealAxis,
    `SchoenfeldRH.ZeroSum.Bound,
    `SchoenfeldRH.Large,
    `SchoenfeldRH.LargeRH,
    `SchoenfeldRH.Small.Check,
    `SchoenfeldRH.Small.Data,
    `SchoenfeldRH.Small,
    `SchoenfeldForward,
    `RS1962Assembly.SevenScalar,
    `RS1962Assembly.PrimePowerSeven,
    `RS1962Assembly.SevenEnvelope,
    `RS1962Assembly.TailAnalysis,
    `RS1962Assembly.ThetaTailSolution,
    `SchoenfeldConsequences,
    `Solution]
  let mut seen : Nat := 0
  let mut count : Nat := 0
  for idx in [:env.header.modules.size] do
    if wanted.contains env.header.modules[idx]!.module then
      seen := seen + 1
      for ci in env.header.moduleData[idx]!.constants do
        if ci.isTheorem then
          let axioms ← Lean.collectAxioms ci.name
          for axiomName in axioms do
            unless #[`propext, `Classical.choice, `Quot.sound].contains axiomName do
              throwError "Unexpected axiom {axiomName} in {ci.name}"
          logInfo m!"AXIOMS {ci.name} {axioms}"
          count := count + 1
  unless seen == wanted.size do
    throwError "Missing audited module: saw {seen}, expected {wanted.size}"
  let root := `RosserSchoenfeld1962Lemma13.v1.challenge_lemma13
  let some rootInfo := env.find? root | throwError "Missing solution theorem {root}"
  unless rootInfo.isTheorem do
    throwError "Root is not a theorem: {root}"
  let rootAxioms ← Lean.collectAxioms root
  for axiomName in rootAxioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains axiomName do
      throwError "Unexpected root axiom {axiomName}"
  logInfo m!"LEMMA13_ROOT {root} {rootAxioms}"
  logInfo m!"AUDITED_MODULES {seen}"
  logInfo m!"AUDITED_THEOREMS {count}"

/-- The conclusion is literally the established original Lemma 13 predicate. -/
example : RosserSchoenfeld1962Lemma13.v1.lemma13 =
    RosserSchoenfeld1962Theorem5.v1.lemma13
      RosserSchoenfeld1962MertensConstant.v1.seriesConstant := rfl

#print axioms RosserSchoenfeld1962Lemma13.v1.challenge_lemma13
