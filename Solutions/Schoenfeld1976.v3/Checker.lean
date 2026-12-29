/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import LogBounds
import Pocklington

/-!
# Lower bound for θ from a certified increasing sequence of primes

Adapted from Joshua Pinckard's ψ checker in `Solutions/Schoenfeld1976PsiLog.v1`.
No completeness proof for the sequence is needed: omitted primes can only help.
At each new prime, test the bound with the *old* sum before adding its log.
-/

namespace Schoenfeld1976.v3

open LogBounds Pocklington Real Chebyshev

/-- Clear denominators using the tangent at 760000 for the logarithm. -/
def gap (p s : ℕ) : Bool :=
  decide (p * SCALE * (9531920 + p) < s * (9531920 + p) + 239922 * 76000 * p)

/-- The state contains the last prime and a lower bound on the scaled sum. -/
def check : ℕ × ℕ → List (PrimeCert × ℕ) → Option (ℕ × ℕ)
  | st, [] => some st
  | (p, s), (c, k) :: rest =>
    if p < c.val && checkCert c && 2 ^ k ≤ c.val && (c.val < 758711 ||
      gap c.val (if c.val = 758711 then s + logLbScaled k c.val else s)) then
      check (c.val, s + logLbScaled k c.val) rest
    else none

/-- The invariant includes coverage of every real argument up to the last prime. -/
def Good (st : ℕ × ℕ) : Prop :=
  (st.2 : ℝ) / SCALE ≤ theta st.1 ∧
  ∀ x : ℝ, 758711 ≤ x → x ≤ st.1 → x - 0.0239922 * x / log x < theta x

/-- Splitting the computation only involves states, not concatenating lists. -/
inductive Run : ℕ × ℕ → ℕ × ℕ → Prop where
  | block {a b cs} : check a cs = some b → Run a b
  | join {a b c} : Run a b → Run b c → Run a c

/-!
The generator packs a tree into a natural number, low digits first. A node has
seven digits for `p`, two for `a` and one for the number of factors; trial
leaves (`p < 4225`) omit the last two fields. Each factor has two digits for
`e`, seven for `u` and then its subtree. The outer two digits store `k`.
Unpacking is outside the trust boundary: `check` validates the decoded data.
-/

private def factors (readNode : ℕ → PrimeCert × ℕ) :
    ℕ → ℕ → List (PrimeCert × ℕ × ℕ) × ℕ
  | 0, z => ([], z)
  | n + 1, z =>
    let child := readNode (z / 1000000000)
    let rest := factors readNode n child.2
    ((child.1, z % 100, z / 100 % 10000000) :: rest.1, rest.2)

private def node : ℕ → ℕ → PrimeCert × ℕ
  | 0, z => (.small 0, z)
  | n + 1, z =>
    let p := z % 10000000
    if p < 4225 then (.small p, z / 10000000)
    else
      let fs := factors (node n) (z / 1000000000 % 10) (z / 10000000000)
      (.pock p (z / 10000000 % 100) fs.1, fs.2)

/-- One packed certificate and its logarithm scale parameter. -/
def unpack (z : ℕ) : PrimeCert × ℕ := ((node 8 (z / 100)).1, z % 100)

end Schoenfeld1976.v3
