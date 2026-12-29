/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.BKLNW.v1.Conclusions
import IEANTN.Nodes.Buthe2016.v1.Conclusions
import IEANTN.Nodes.JohnstonYang.v1.Conclusions
import IEANTN.Nodes.JohnstonYang.v2.Conclusions
import IEANTN.Nodes.PlattTrudgian.v1.Conclusions
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The common exponential in Johnston and Yang (1.8) and (1.9), as a function of log x. -/
namespace JY

open Real

noncomputable def weight (L : ℝ) : ℝ :=
  exp (-0.1853 * L ^ ((3 : ℝ) / 5) / log L ^ ((1 : ℝ) / 5))

noncomputable def scale (x : ℝ) : ℝ := x * log x ^ (0.801 : ℝ) * weight (log x)

end JY
