/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.PartD.Core.Fusion
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.A2.Statements.LatticeSymmetry

/-!
# Statements of `Obligations/Anchoring.lean` as propositions

Each `Stmt.Fnnn` below is the statement of the theorem `Fnnn` of `AhlbergHoffman/A2/PartF/Obligations/Anchoring.lean`,
written as a proposition (its binders become a `∀`), with the same imports and scope lines, so that it
elaborates to the theorem's type. A route theorem `Route.Fnnn : Stmt.Fa → … → Stmt.Fnnn` takes the statements of
the theorems it uses as hypotheses; `AhlbergHoffman/A2/PartF/Wired.lean` chains the routes and the theorems
are closed from it. Generated automatically; do not edit by hand.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-- Statement: almost surely, a slope `ρ` anchored on the left or on the right at some vertex is a
jump slope (`B_{ρ+} ≠ B_{ρ-}`) and lies in `D_sm ∩ int(J)` and in `D_acc^- ∩ D_acc^+`. -/
abbrev Stmt.F600 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O)
    (Ms : ℝ) (_ : 0 ≤ Ms),
    ∀ᵐ ω ∂P, ∀ (x : Vertex) (ρ : Slope),
      (IsAnchoredLeft P μ J O Ms ω x ρ ∨ IsAnchoredRight P μ J O Ms ω x ρ) →
        ρ ∈ jumpSet P μ J O ω ∧ ρ ∈ smoothSlopes μ (slopeSet P) Q ∧ ρ ∈ J.int μ ∧
          ρ ∈ accLeft μ (slopeSet P) Q J ∧ ρ ∈ accRight μ (slopeSet P) Q J

/-- Statement: for `𝐐₀`-almost every `(ω, ρ) ∈ 𝒳_int^+`, the slope `ρ` is anchored on the left and on
the right at every vertex. -/
abbrev Stmt.F601 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O)
    {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (_ : 1 ≤ H₀)
    (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (Xint : Set (Config × Slope)) (_ : Xint = palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R)
    {Y : Config → Slope → ℤ → Vertex} (_ : IsIntSiteData μ C J t₀ (H₀ : ℝ) Xint Y) (Ms : ℝ),
    ∀ᵐ z ∂Q₀, z ∈ Xint → ∀ x : Vertex, IsAnchoredTwoSided P μ J O Ms z.1 x z.2

/-- Statement: the horizontal reflection `H : (u₁, u₂) ↦ (-u₁, u₂)` carries the chart, the canonical
data and the one-sided data to a chart `J'`, canonical data `C'` and one-sided data `O'`, with the one-sided
families `+` and `-` exchanged. -/
abbrev Stmt.F602 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O)
    (Hv : Vertex → Vertex) (_ : ∀ x, Hv x = (-x.1, x.2))
    (Hr : Ray → Ray) (_ : ∀ g n, Hr g n = Hv (g n))
    (Hc : Config → Config)
    (_ : ∀ ω, Hc ω = AhlbergHoffman.A2.reflectConfig
      (AhlbergHoffman.A2.rotateConfig (AhlbergHoffman.A2.rotateConfig ω)))
    (Hs : Slope → Slope)
    (_ : ∀ ρ u, Hs ρ u = ρ (AhlbergHoffman.A2.planeRefl (AhlbergHoffman.A2.planeRot
      (AhlbergHoffman.A2.planeRot u)))),
    ∃ (J' : Chart) (C' : Canon) (O' : OneSided),
      J'.ρl = Hs J.ρr ∧ J'.ρr = Hs J.ρl ∧
      (∀ r ω x, C'.G r ω x = Hr (C.G (Hs r) (Hc ω) (Hv x))) ∧
      (∀ r ω x y, C'.B r ω x y = C.B (Hs r) (Hc ω) (Hv x) (Hv y)) ∧
      (∀ ρ ω x, O'.Gp ρ ω x = Hr (O.Gm (Hs ρ) (Hc ω) (Hv x))) ∧
      (∀ ρ ω x, O'.Gm ρ ω x = Hr (O.Gp (Hs ρ) (Hc ω) (Hv x))) ∧
      (∀ ρ ω x y, O'.Bp ρ ω x y = O.Bm (Hs ρ) (Hc ω) (Hv x) (Hv y)) ∧
      (∀ ρ ω x y, O'.Bm ρ ω x y = O.Bp (Hs ρ) (Hc ω) (Hv x) (Hv y)) ∧
      (∀ ρ ω x, O'.Gnp ρ ω x = Hr (O.Gnm (Hs ρ) (Hc ω) (Hv x))) ∧
      (∀ ρ ω x, O'.Gnm ρ ω x = Hr (O.Gnp (Hs ρ) (Hc ω) (Hv x))) ∧
      (∀ ρ ω x y, O'.Bnp ρ ω x y = O.Bnm (Hs ρ) (Hc ω) (Hv x) (Hv y)) ∧
      (∀ ρ ω x y, O'.Bnm ρ ω x y = O.Bnp (Hs ρ) (Hc ω) (Hv x) (Hv y)) ∧
      IsChart P μ Q J' ∧ IsCanon P C' ∧ IsOneSided P μ Q J' C' O'

/-- Statement: for the reflected data, almost surely `ρ` is anchored on the right at `x` in `ω` if and
only if `ρ ∘ H` is anchored on the left at `Hx` in `Hω`. -/
abbrev Stmt.F603 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O)
    (Hv : Vertex → Vertex) (_ : ∀ x, Hv x = (-x.1, x.2))
    (Hr : Ray → Ray) (_ : ∀ g n, Hr g n = Hv (g n))
    (Hc : Config → Config)
    (_ : ∀ ω, Hc ω = AhlbergHoffman.A2.reflectConfig
      (AhlbergHoffman.A2.rotateConfig (AhlbergHoffman.A2.rotateConfig ω)))
    (Hs : Slope → Slope)
    (_ : ∀ ρ u, Hs ρ u = ρ (AhlbergHoffman.A2.planeRefl (AhlbergHoffman.A2.planeRot
      (AhlbergHoffman.A2.planeRot u))))
    (J' : Chart) (O' : OneSided) (_ : J'.ρl = Hs J.ρr) (_ : J'.ρr = Hs J.ρl)
    (_ : ∀ ρ ω x, O'.Gp ρ ω x = Hr (O.Gm (Hs ρ) (Hc ω) (Hv x)))
    (_ : ∀ ρ ω x, O'.Gm ρ ω x = Hr (O.Gp (Hs ρ) (Hc ω) (Hv x)))
    (_ : ∀ ρ ω x y, O'.Bp ρ ω x y = O.Bm (Hs ρ) (Hc ω) (Hv x) (Hv y))
    (_ : ∀ ρ ω x y, O'.Bm ρ ω x y = O.Bp (Hs ρ) (Hc ω) (Hv x) (Hv y)) (Ms : ℝ),
    ∀ᵐ ω ∂P, ∀ (x : Vertex) (ρ : Slope),
      IsAnchoredRight P μ J O Ms ω x ρ ↔
        IsAnchoredLeft P μ J' O' Ms (Hc ω) (Hv x) (Hs ρ)

end AhlbergHoffman.A2.PartF
