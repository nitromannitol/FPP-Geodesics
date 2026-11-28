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
import AhlbergHoffman.A2.PartE.Route.EventsOfGap

/-!
# Canonical excess and the divergence of the canonical rays

The excess `Φ_{x,P₁}` is `excessPhi`, the event `E_{x,P₁}` is `excessEvent`, the divergence statement is `CanonicalDiverge`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-- **Divergence of the canonical rays.** Assume A2, let `J = (a, b)` be a component of `𝒮 \ D` with canonical families `G_a`, `G_b`, and let `D` be variation data for `J` (`IsVarParam`). Then almost surely, for every root `x`, every ray `h ∈ 𝒪_J(x)` and every `u ∈ K(ω) ∩ (0, 𝔏(ω))`, `B_a(x, z) - B_h(x, z) → +∞` and `B_a(x, z) - b_u(x, z) → +∞` as `|z| → ∞` along `V(G_a(x))` (`CanonicalDiverge`, with `B_a = b_0`). The argument: the excess `Φ = +∞` almost surely on the cylinder events and four-ray nonalternation give the first limit; the choices `g_- ∈ 𝒯`, `h_m ∈ 𝒯` with `V(h_m) → u` and the first limit give the second. -/
theorem ae_canonicalDiverge (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) :
    ∀ᵐ ω ∂P, CanonicalDiverge Ga Gb D ω := by
  exact ae_canonicalDiverge_of_gap P hP hab hGa hGb hD

end AhlbergHoffman.A2.PartE
