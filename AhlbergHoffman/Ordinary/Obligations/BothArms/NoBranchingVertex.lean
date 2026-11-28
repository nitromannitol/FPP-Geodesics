/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.Ordinary.Obligations.BothArms.NoBranchingVertexAuxGeometry
public import AhlbergHoffman.Ordinary.Obligations.BothArms.NoBranchingVertexAuxProbability

/-!
# No branching: lines sharing an ordered tail coincide

Source: Part I, Section 10 (divide by (2n+1)^2, n → ∞, then R → ∞; count the sites; two lines sharing an ordered infinite tail coincide, since the first departure in reverse order would be a branch).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **No branching: lines sharing an ordered tail coincide** (Part I, Section 10). Under A1, almost surely there is no
branching vertex, and consequently any two injective bigeodesics `p`, `q` with `p (a + i) = q (b + i)` for all
`i ≥ 0` are the same line up to the index shift: `p i = q (i - a + b)` for all `i`. -/
theorem ae_eq_comp_add_of_tail_eq (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P) :
    ∀ᵐ ω ∂P, ∀ p q : ℤ → ℤ × ℤ, Function.Injective p → IsBigeodesic ω p → Function.Injective q →
      IsBigeodesic ω q → ∀ a b : ℤ, (∀ i : ℕ, p (a + i) = q (b + i)) → ∀ i : ℤ, p i = q (i - a + b) := by
  filter_upwards [NoBranchingVertexAux.ae_forall_not_branchAt P hP] with ω hω p q hp hpb hq hqb a b h i
  exact NoBranchingVertexAux.eq_comp_add_of_tail_eq hω hp hpb hq hqb a b h i

end AhlbergHoffman.Ordinary
