/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.PartF.Core.Constants
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.Statements.IsBigeodesic

/-!
# Statements of `Obligations/Main.lean` as propositions

Each `Stmt.Fnnn` below is the statement of the theorem `Fnnn` of `AhlbergHoffman/A2/PartF/Obligations/Main.lean`,
written as a proposition (its binders become a `∀`), with the same imports and scope lines, so that it
elaborates to the theorem's type. A route theorem `Route.Fnnn : Stmt.Fa → … → Stmt.Fnnn` takes the statements of
the theorems it uses as hypotheses; `AhlbergHoffman/A2/PartF/Wired.lean` chains the routes and the theorems
are closed from it. Generated automatically; do not edit by hand.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

/-- Statement of `false_of_measure_palmIntPlus_pos` (`Obligations/Main.lean`). -/
abbrev Stmt.F868 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {O : OneSided} (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ)
    (H₀ : ℕ) (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (_ : 0 < Q₀ (palmIntPlus μ C J t₀ (H₀ : ℝ) O)),
    False

/-- Statement of `false_of_measure_bigeodesicEvent_pos` (`Obligations/Main.lean`). -/
abbrev Stmt.F869 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P)
    (_ : 0 < P {ω : Config | ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g}),
    False

end AhlbergHoffman.A2.PartF
