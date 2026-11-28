/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.Statements.AssumptionA2

/-!
# Statements of `Obligations/Omega5.lean` as propositions

Each `Stmt.Fnnn` below is the statement of the theorem `Fnnn` of `AhlbergHoffman/A2/PartF/Obligations/Omega5.lean`,
written as a proposition (its binders become a `∀`), with the same imports and scope lines, so that it
elaborates to the theorem's type. A route theorem `Route.Fnnn : Stmt.Fa → … → Stmt.Fnnn` takes the statements of
the theorems it uses as hypotheses; `AhlbergHoffman/A2/PartF/Wired.lean` chains the routes and the theorems
are closed from it. Generated automatically; do not edit by hand.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-- Statement: the event `{ω | ∑_e 2^{-‖x‖₁} ω_e < ∞}` is Borel, of full measure and invariant under
every lattice shift. -/
abbrev Stmt.F700 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P),
    MeasurableSet {ω : Config | Summable fun e : EdgeIndex =>
      edgeCoeff e * (if e.2 = 0 then (ω (hEdge e.1) : ℝ) else (ω (vEdge e.1) : ℝ))} ∧
    (∀ z : Vertex, latticeShift z ⁻¹' {ω : Config | Summable fun e : EdgeIndex =>
        edgeCoeff e * (if e.2 = 0 then (ω (hEdge e.1) : ℝ) else (ω (vEdge e.1) : ℝ))} =
      {ω : Config | Summable fun e : EdgeIndex =>
        edgeCoeff e * (if e.2 = 0 then (ω (hEdge e.1) : ℝ) else (ω (vEdge e.1) : ℝ))}) ∧
    P {ω : Config | Summable fun e : EdgeIndex =>
      edgeCoeff e * (if e.2 = 0 then (ω (hEdge e.1) : ℝ) else (ω (vEdge e.1) : ℝ))}ᶜ = 0

/-- Statement: almost surely, for `ρ ∈ 𝒥_int^+(ω)`, the rays `G_{ρ±}(x)` are geodesic rays whose
Busemann functions are the cocycles `B_{ρ±}`. -/
abbrev Stmt.F701 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {O : OneSided} (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope)),
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
      GloballyCoalescent (O.Gp ρ ω) ∧ GloballyCoalescent (O.Gm ρ ω) ∧
      ∀ x : Vertex, O.Gp ρ ω x ∈ rays ω x ∧ O.Gm ρ ω x ∈ rays ω x ∧
        IsBusemann ω (O.Gp ρ ω x) (O.Bp ρ ω) ∧ IsBusemann ω (O.Gm ρ ω x) (O.Bm ρ ω)

/-- Statement: almost surely, for `ρ ∈ 𝒥_int^+(ω)` and every vertex `x`, `G_{ρ+}(x) ≺ G_{ρ-}(x)` in the
cut order at `x`. -/
abbrev Stmt.F702 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {O : OneSided} (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope)),
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ x : Vertex,
      cutLT C J ω x (O.Gp ρ ω x) (O.Gm ρ ω x)

end AhlbergHoffman.A2.PartF
