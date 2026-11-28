/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.PartE.Core
import AhlbergHoffman.A2.PartE.Route.VarParam

/-!
# The variation parametrization

Existential form: the data `VarData` with the specification `IsVarParam`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-- **Existence of variation-parametrization data** (existential form). Assume A2, let `J = (a, b)` be a component of `𝒮 \ D` with canonical families `G_a`, `G_b`, and suppose that `𝒪_J ≠ ∅` with positive probability. Then there are data `D = (𝔏, b, τ, σ)` satisfying `IsVarParam P G_a G_b D`: the measurable covariant family interface, almost surely the variation path (rays `σ n ∈ 𝒪_J` with parameters `τ n = V(σ n)`, cocycles `b_t` from `b_0 = B_a` to `b_𝔏 = B_b` with `b_{τ n} = B_{σ n}`), and the covariance of the ray family as a set. The argument: the countable covariant family `𝒯(ω)`, chain additivity and the Lipschitz variation parametrization, Borel measurability. -/
theorem exists_isVarParam (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    (hne : 0 < P {ω | ∃ x g, Interior Ga Gb ω x g}) :
    ∃ D : VarData, IsVarParam P Ga Gb D := by
  exact exists_isVarParam_of_gap P hP hab hGa hGb hne

end AhlbergHoffman.A2.PartE
