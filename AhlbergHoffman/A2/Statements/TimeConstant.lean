/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import AhlbergHoffman.Statements.PassageTime

/-!
# The time constant

A2 statement-surface definition (D4). Source: AH-tex 445–448, equation (time constant)
`μ(z) := lim T(0, nz)/n = inf_{n ≥ 1} E[T(0, nz)]/n`; A2-tex 265 (`μ(q) := inf_{n≥1} E[T(0,nq)]/n`).
See `docs/A2-SHAPE-SURFACE.md`.

`timeConstant P z` is the infimum over `n ≥ 1` of `E[T(0, n z)] / n` (Fekete's form; under
translation invariance and integrability it is also the limit, and by Kingman the almost sure limit
of `T(0, n z)/n`). The expectation is the Bochner integral, which is `0` when `T(0, n z)` is not
integrable. **Junk value**: if `T(0, n z)` fails to be integrable for some `n`, that term is `0`
and the infimum is `0` (every term is `≥ 0`, so the infimum over the nonempty index set is a true
infimum). Every use of `timeConstant` in this development is under A2 (ii) (`HasMomentTwoPlus`),
which makes every passage time integrable, so the junk value never occurs there.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

/-- **The time constant** `μ(z) = inf_{n ≥ 1} E[T(0, n z)] / n` (AH-tex 447). -/
noncomputable def timeConstant (P : Measure Config) (z : ℤ × ℤ) : ℝ :=
  ⨅ n : ℕ, (∫ ω, (passageTime ω 0 ((n + 1) • z) : ℝ) ∂P) / (n + 1)

end AhlbergHoffman.A2
