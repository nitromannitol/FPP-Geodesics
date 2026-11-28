/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.PartD.Core.Fusion
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.A2.Statements.GeodesicLength

/-!
# Statements of `Obligations/Selector.lean` as propositions

Each `Stmt.Fnnn` below is the statement of the theorem `Fnnn` of `AhlbergHoffman/A2/PartF/Obligations/Selector.lean`,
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

/-- Statement: almost surely the selected slope `ρ*(w₀, P₂; ω)` is well defined and lies in `D`. -/
abbrev Stmt.F604 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ (w₀ : Vertex) (P₂ : List Vertex), 1 ≤ P₂.length →
      P₂ ≠ PartD.pathPrefix (C.G J.rStar ω w₀) P₂.length → (PartD.cyl ω w₀ P₂).Nonempty →
        ∃ ρ ∈ slopeSet P, IsRhoStar C J ω w₀ P₂ ρ ∧ ∀ ρ', IsRhoStar C J ω w₀ P₂ ρ' → ρ' = ρ

/-- Statement: on a Borel full event, the domain of the selector (`P₂` nonempty, not a prefix of
`G_{r⋆}(w₀)`, with nonempty cylinder `Cyl_{w₀}(P₂)`) is Borel, and any choice there of a minimal ray
`γ*` and of the selected slope `ρ*` is measurable. -/
abbrev Stmt.F605 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O)
    (Dom : Vertex → List Vertex → Set Config)
    (_ : ∀ w₀ P₂, Dom w₀ P₂ = {ω | 1 ≤ P₂.length ∧
      P₂ ≠ PartD.pathPrefix (C.G J.rStar ω w₀) P₂.length ∧ (PartD.cyl ω w₀ P₂).Nonempty}),
    ∃ Ωm : Set Config, MeasurableSet Ωm ∧ P Ωm = 1 ∧ ∀ (w₀ : Vertex) (P₂ : List Vertex),
      MeasurableSet (Ωm ∩ Dom w₀ P₂) ∧
      ∀ (γstar : Config → Ray) (ρstar : Config → Slope),
        (∀ ω ∈ Ωm ∩ Dom w₀ P₂, IsGammaMin C J ω w₀ P₂ (γstar ω) ∧ IsRhoStar C J ω w₀ P₂ (ρstar ω)) →
          Measurable (fun ω : ↥(Ωm ∩ Dom w₀ P₂) => γstar ω) ∧
          Measurable (fun ω : ↥(Ωm ∩ Dom w₀ P₂) => ρstar ω)

/-- Statement: almost surely, for `ρ ∈ D ∩ int(J)` and a prefix `P₂` of `G_{ρ-}(w₀)` that is a prefix of
neither `G_{ρ+}(w₀)` nor `G_{ρ_ℓ}(w₀)`, every ray of `Cyl_{w₀}(P₂)` lies strictly between `G_{ρ+}(w₀)`
and `G_{ρ_ℓ}(w₀)` in the cut order and is Busemann-linear to a slope `σ ∈ D ∩ J` with
`r(ρ_ℓ) < r(σ) ≤ r(ρ)`. -/
abbrev Stmt.F606 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ (w₀ : Vertex) (P₂ : List Vertex) (ρ : Slope), ρ ∈ slopeSet P ∩ J.int μ →
      PartD.pathPrefix (O.Gm ρ ω w₀) P₂.length = P₂ →
      P₂ ≠ PartD.pathPrefix (O.Gp ρ ω w₀) P₂.length →
      P₂ ≠ PartD.pathPrefix (C.G J.ρl ω w₀) P₂.length →
        ∀ γ ∈ PartD.cyl ω w₀ P₂, cutLT C J ω w₀ (O.Gp ρ ω w₀) γ ∧ cutLT C J ω w₀ γ (C.G J.ρl ω w₀) ∧
          ∃ σ ∈ slopeSet P, BusemannLinearTo ω γ σ ∧ σ ∈ J.arc μ ∧
            Chart.r J.ρl < Chart.r σ ∧ Chart.r σ ≤ Chart.r ρ

/-- Statement: almost surely `ρ*(w₀, P₂; ω) = ρ` when `P₂` is a prefix of `G_{ρ-}(w₀)` and of none of
`G_{ρ+}(w₀)`, `G_{ρ_ℓ}(w₀)`, `G_{r⋆}(w₀)`. -/
abbrev Stmt.F607 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ (w₀ : Vertex) (P₂ : List Vertex) (ρ : Slope), ρ ∈ slopeSet P ∩ J.int μ → 1 ≤ P₂.length →
      PartD.pathPrefix (O.Gm ρ ω w₀) P₂.length = P₂ →
      P₂ ≠ PartD.pathPrefix (O.Gp ρ ω w₀) P₂.length →
      P₂ ≠ PartD.pathPrefix (C.G J.ρl ω w₀) P₂.length →
      P₂ ≠ PartD.pathPrefix (C.G J.rStar ω w₀) P₂.length →
        IsRhoStar C J ω w₀ P₂ ρ

/-- Statement: almost surely, if `G_{ρ+}(w₀) ≠ G_{ρ-}(w₀)`, all long prefixes of `G_{ρ-}(w₀)` differ
from the prefixes of `G_{ρ+}(w₀)`, `G_{ρ_ℓ}(w₀)` and `G_{r⋆}(w₀)` of the same length. -/
abbrev Stmt.F608 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ (w₀ : Vertex) (ρ : Slope), ρ ∈ slopeSet P ∩ J.int μ → O.Gp ρ ω w₀ ≠ O.Gm ρ ω w₀ →
      ∃ M : ℕ, ∀ m₂ : ℕ, M ≤ m₂ → 1 ≤ m₂ →
        PartD.pathPrefix (O.Gm ρ ω w₀) m₂ ≠ PartD.pathPrefix (O.Gp ρ ω w₀) m₂ ∧
        PartD.pathPrefix (O.Gm ρ ω w₀) m₂ ≠ PartD.pathPrefix (C.G J.ρl ω w₀) m₂ ∧
        PartD.pathPrefix (O.Gm ρ ω w₀) m₂ ≠ PartD.pathPrefix (C.G J.rStar ω w₀) m₂

/-- Statement: there are `L ≥ 0` and Borel events `C_n^0` with `P(C_n^0) → 1` on which geodesics in
`K_{2n}` have at most `L · 2n` edges, geodesics from `∂K_n` to `∂K_{2n}` have more than `γ n` edges with
`ω_e > t₀`, and `T(u, u') ≤ A₀ n` for `u ∈ ∂K_n`, `u' ∈ ∂K_{2n}`. -/
abbrev Stmt.F609 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ)
    (_ : 6 * μ.1 (toPlane (1, 0)) < A₀),
    ∃ (L : ℝ) (C0 : ℕ → Set Config), 0 ≤ L ∧ (∀ n, MeasurableSet (C0 n)) ∧
      Tendsto (fun n => P (C0 n)) atTop (𝓝 1) ∧
      ∀ (n : ℕ) (ω : Config), ω ∈ C0 n →
        (∀ x y : Vertex, max |x.1| |x.2| ≤ ((2 * n : ℕ) : ℤ) → max |y.1| |y.2| ≤ ((2 * n : ℕ) : ℤ) →
          ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p → (p.length : ℝ) ≤ L * ((2 * n : ℕ) : ℝ)) ∧
        (∀ x y : Vertex, max |x.1| |x.2| = (n : ℤ) → max |y.1| |y.2| = ((2 * n : ℕ) : ℤ) →
          ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p →
            γ * n < (p.darts.countP fun d => t₀ < (ω ⟨d.edge, d.edge_mem⟩ : ℝ) : ℕ)) ∧
        (∀ x y : Vertex, max |x.1| |x.2| = (n : ℤ) → max |y.1| |y.2| = ((2 * n : ℕ) : ℤ) →
          (passageTime ω x y : ℝ) ≤ A₀ * n)

/-- Statement: on such an event, every ray from `x₁` with `‖x₁‖_∞ < n` has more than `γ n / 2` edges
`e` in `E(K_{2n}) ∖ E(K_n)` with `t₀ < ω_e ≤ M_*`. -/
abbrev Stmt.F610 : Prop :=
  ∀ (ω : Config) (_ : IsMetricConfig ω) {t₀ γ A₀ : ℝ} (_ : 0 < t₀)
    (hγ : 0 < γ) (_ : 0 < A₀) (Ms : ℝ) (_ : Ms = Mstar A₀ t₀ γ hγ) (n : ℕ)
    (_ : ∀ x y : Vertex, max |x.1| |x.2| = (n : ℤ) → max |y.1| |y.2| = ((2 * n : ℕ) : ℤ) →
      ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p →
        γ * n < (p.darts.countP fun d => t₀ < (ω ⟨d.edge, d.edge_mem⟩ : ℝ) : ℕ))
    (_ : ∀ x y : Vertex, max |x.1| |x.2| = (n : ℤ) → max |y.1| |y.2| = ((2 * n : ℕ) : ℤ) →
      (passageTime ω x y : ℝ) ≤ A₀ * n)
    {x₁ : Vertex} (_ : max |x₁.1| |x₁.2| < (n : ℤ)) {g : Ray} (_ : g ∈ rays ω x₁),
    ∃ F : Finset Edge, γ * n / 2 < (F.card : ℝ) ∧
      ∀ e ∈ F, ¬ PartB.IsBoxEdge n e ∧ PartB.IsBoxEdge (2 * n) e ∧ t₀ < (ω e : ℝ) ∧
        (ω e : ℝ) ≤ Ms ∧ PartD.RayUsesEdge g e

/-- Statement: after lowering an edge of `G_{ρ+}(x₁)` outside `E(K_n)` by at most `M_*`,
`G_{ρ-}(w₀)` is still a geodesic ray, Busemann-linear to `ρ` and in `Cyl_{w₀}(P₂; ω')`. -/
abbrev Stmt.F611 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1),
    ∃ Ω₂ : Set Config, MeasurableSet Ω₂ ∧ P Ω₂ = 1 ∧ ∀ ω ∈ Ω₂, ∀ ω' ∈ Ω₂,
      ∀ (x₁ w₀ : Vertex) (P₂ : List Vertex) (ρ : Slope) (n : ℕ) (e : Edge) (s : ℝ≥0),
        ρ ∈ slopeSet P ∩ J.int μ → 1 ≤ P₂.length →
          PartD.pathPrefix (O.Gm ρ ω w₀) P₂.length = P₂ →
          P₂ ≠ PartD.pathPrefix (O.Gp ρ ω w₀) P₂.length →
          P₂ ≠ PartD.pathPrefix (C.G J.ρl ω w₀) P₂.length →
          P₂ ≠ PartD.pathPrefix (C.G J.rStar ω w₀) P₂.length →
          2 * Ms < O.Bp ρ ω w₀ x₁ - O.Bm ρ ω w₀ x₁ →
        max |x₁.1| |x₁.2| + max |w₀.1| |w₀.2| + (P₂.length : ℤ) < (n : ℤ) →
          ω' = PartD.lowerEdge ω e s → PartD.RayUsesEdge (O.Gp ρ ω x₁) e → ¬ PartB.IsBoxEdge n e →
          s ≤ ω e → (ω e : ℝ) - (s : ℝ) ≤ Ms →
          O.Gm ρ ω w₀ ∈ rays ω' w₀ ∧ BusemannLinearTo ω' (O.Gm ρ ω w₀) ρ ∧
            O.Gm ρ ω w₀ ∈ PartD.cyl ω' w₀ P₂

/-- Statement: after lowering an edge `e` of `G_{ρ+}(x₁)` outside `E(K_n)` by at most `M_*`, every ray
of `Cyl_{w₀}(P₂; ω')` avoids `e`, lies in `Cyl_{w₀}(P₂; ω)` and is Busemann-linear, in both configurations, to
a slope `σ ∈ J` with `r(ρ_ℓ) < r(σ) ≤ r(ρ)`. -/
abbrev Stmt.F612 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1),
    ∃ Ω₂ : Set Config, MeasurableSet Ω₂ ∧ P Ω₂ = 1 ∧ ∀ ω ∈ Ω₂, ∀ ω' ∈ Ω₂,
      ∀ (x₁ w₀ : Vertex) (P₂ : List Vertex) (ρ : Slope) (n : ℕ) (e : Edge) (s : ℝ≥0),
        ρ ∈ slopeSet P ∩ J.int μ → 1 ≤ P₂.length →
          PartD.pathPrefix (O.Gm ρ ω w₀) P₂.length = P₂ →
          P₂ ≠ PartD.pathPrefix (O.Gp ρ ω w₀) P₂.length →
          P₂ ≠ PartD.pathPrefix (C.G J.ρl ω w₀) P₂.length →
          P₂ ≠ PartD.pathPrefix (C.G J.rStar ω w₀) P₂.length →
          2 * Ms < O.Bp ρ ω w₀ x₁ - O.Bm ρ ω w₀ x₁ →
        max |x₁.1| |x₁.2| + max |w₀.1| |w₀.2| + (P₂.length : ℤ) < (n : ℤ) →
          ω' = PartD.lowerEdge ω e s → PartD.RayUsesEdge (O.Gp ρ ω x₁) e → ¬ PartB.IsBoxEdge n e →
          s ≤ ω e → (ω e : ℝ) - (s : ℝ) ≤ Ms →
          ∀ η' ∈ PartD.cyl ω' w₀ P₂, ¬ PartD.RayUsesEdge η' e ∧ η' ∈ PartD.cyl ω w₀ P₂ ∧
            ∃ σ ∈ slopeSet P, BusemannLinearTo ω' η' σ ∧ BusemannLinearTo ω η' σ ∧ σ ∈ J.arc μ ∧
              Chart.r J.ρl < Chart.r σ ∧ Chart.r σ ≤ Chart.r ρ

/-- Statement: after the same lowering, `ω'` is in the domain of the selector, and every minimal ray of
`Cyl_{w₀}(P₂; ω')` lies weakly below `G_{ρ-}(w₀)` in the cut order and is Busemann-linear to a slope `σ ∈ J`
with `r(ρ_ℓ) < r(σ) ≤ r(ρ)`. -/
abbrev Stmt.F613 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1),
    ∃ Ω₂ : Set Config, MeasurableSet Ω₂ ∧ P Ω₂ = 1 ∧ ∀ ω ∈ Ω₂, ∀ ω' ∈ Ω₂,
      ∀ (x₁ w₀ : Vertex) (P₂ : List Vertex) (ρ : Slope) (n : ℕ) (e : Edge) (s : ℝ≥0),
        ρ ∈ slopeSet P ∩ J.int μ → 1 ≤ P₂.length →
          PartD.pathPrefix (O.Gm ρ ω w₀) P₂.length = P₂ →
          P₂ ≠ PartD.pathPrefix (O.Gp ρ ω w₀) P₂.length →
          P₂ ≠ PartD.pathPrefix (C.G J.ρl ω w₀) P₂.length →
          P₂ ≠ PartD.pathPrefix (C.G J.rStar ω w₀) P₂.length →
          2 * Ms < O.Bp ρ ω w₀ x₁ - O.Bm ρ ω w₀ x₁ →
        max |x₁.1| |x₁.2| + max |w₀.1| |w₀.2| + (P₂.length : ℤ) < (n : ℤ) →
          ω' = PartD.lowerEdge ω e s → PartD.RayUsesEdge (O.Gp ρ ω x₁) e → ¬ PartB.IsBoxEdge n e →
          s ≤ ω e → (ω e : ℝ) - (s : ℝ) ≤ Ms →
          P₂ ≠ PartD.pathPrefix (C.G J.rStar ω' w₀) P₂.length ∧ (PartD.cyl ω' w₀ P₂).Nonempty ∧
          (∃ γ', IsGammaMin C J ω' w₀ P₂ γ') ∧
          ∀ γ', IsGammaMin C J ω' w₀ P₂ γ' → cutLE C J ω' w₀ γ' (O.Gm ρ ω w₀) ∧
            ∃ σ ∈ slopeSet P, BusemannLinearTo ω' γ' σ ∧ σ ∈ J.arc μ ∧
              Chart.r J.ρl < Chart.r σ ∧ Chart.r σ ≤ Chart.r ρ

/-- Statement: after the same lowering, every minimal ray of `Cyl_{w₀}(P₂; ω')` is Busemann-linear to
`ρ`. -/
abbrev Stmt.F614 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1),
    ∃ Ω₂ : Set Config, MeasurableSet Ω₂ ∧ P Ω₂ = 1 ∧ ∀ ω ∈ Ω₂, ∀ ω' ∈ Ω₂,
      ∀ (x₁ w₀ : Vertex) (P₂ : List Vertex) (ρ : Slope) (n : ℕ) (e : Edge) (s : ℝ≥0),
        ρ ∈ slopeSet P ∩ J.int μ → 1 ≤ P₂.length →
          PartD.pathPrefix (O.Gm ρ ω w₀) P₂.length = P₂ →
          P₂ ≠ PartD.pathPrefix (O.Gp ρ ω w₀) P₂.length →
          P₂ ≠ PartD.pathPrefix (C.G J.ρl ω w₀) P₂.length →
          P₂ ≠ PartD.pathPrefix (C.G J.rStar ω w₀) P₂.length →
          2 * Ms < O.Bp ρ ω w₀ x₁ - O.Bm ρ ω w₀ x₁ →
        max |x₁.1| |x₁.2| + max |w₀.1| |w₀.2| + (P₂.length : ℤ) < (n : ℤ) →
          ω' = PartD.lowerEdge ω e s → PartD.RayUsesEdge (O.Gp ρ ω x₁) e → ¬ PartB.IsBoxEdge n e →
          s ≤ ω e → (ω e : ℝ) - (s : ℝ) ≤ Ms →
          ∀ γ', IsGammaMin C J ω' w₀ P₂ γ' → BusemannLinearTo ω' γ' ρ

/-- Statement: after the same lowering, `ρ*(w₀, P₂; ω') = ρ`. -/
abbrev Stmt.F615 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1),
    ∃ Ω₂ : Set Config, MeasurableSet Ω₂ ∧ P Ω₂ = 1 ∧ ∀ ω ∈ Ω₂, ∀ ω' ∈ Ω₂,
      ∀ (x₁ w₀ : Vertex) (P₂ : List Vertex) (ρ : Slope) (n : ℕ) (e : Edge) (s : ℝ≥0),
        ρ ∈ slopeSet P ∩ J.int μ → 1 ≤ P₂.length →
          PartD.pathPrefix (O.Gm ρ ω w₀) P₂.length = P₂ →
          P₂ ≠ PartD.pathPrefix (O.Gp ρ ω w₀) P₂.length →
          P₂ ≠ PartD.pathPrefix (C.G J.ρl ω w₀) P₂.length →
          P₂ ≠ PartD.pathPrefix (C.G J.rStar ω w₀) P₂.length →
          2 * Ms < O.Bp ρ ω w₀ x₁ - O.Bm ρ ω w₀ x₁ →
        max |x₁.1| |x₁.2| + max |w₀.1| |w₀.2| + (P₂.length : ℤ) < (n : ℤ) →
          ω' = PartD.lowerEdge ω e s → PartD.RayUsesEdge (O.Gp ρ ω x₁) e → ¬ PartB.IsBoxEdge n e →
          s ≤ ω e → (ω e : ℝ) - (s : ℝ) ≤ Ms →
          IsRhoStar C J ω' w₀ P₂ ρ

/-- Statement: after the same lowering, `G_{ρ+}(x₁; ω') = G_{ρ+}(x₁; ω)`, and its segment up to the last
visit to `K_{2n}` has at most `2 L n` edges when geodesics in `K_{2n}` have at most `L · 2n` edges. -/
abbrev Stmt.F616 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1),
    ∃ Ω₂ : Set Config, MeasurableSet Ω₂ ∧ P Ω₂ = 1 ∧ ∀ ω ∈ Ω₂, ∀ ω' ∈ Ω₂,
      ∀ (x₁ w₀ : Vertex) (P₂ : List Vertex) (ρ : Slope) (n : ℕ) (e : Edge) (s : ℝ≥0),
        ρ ∈ slopeSet P ∩ J.int μ → 1 ≤ P₂.length →
          PartD.pathPrefix (O.Gm ρ ω w₀) P₂.length = P₂ →
          P₂ ≠ PartD.pathPrefix (O.Gp ρ ω w₀) P₂.length →
          P₂ ≠ PartD.pathPrefix (C.G J.ρl ω w₀) P₂.length →
          P₂ ≠ PartD.pathPrefix (C.G J.rStar ω w₀) P₂.length →
          2 * Ms < O.Bp ρ ω w₀ x₁ - O.Bm ρ ω w₀ x₁ →
        max |x₁.1| |x₁.2| + max |w₀.1| |w₀.2| + (P₂.length : ℤ) < (n : ℤ) →
          ω' = PartD.lowerEdge ω e s → PartD.RayUsesEdge (O.Gp ρ ω x₁) e → ¬ PartB.IsBoxEdge n e →
          s ≤ ω e → (ω e : ℝ) - (s : ℝ) ≤ Ms →
          O.Gp ρ ω' x₁ = O.Gp ρ ω x₁ ∧
          ∀ L : ℝ, (∀ x y : Vertex, max |x.1| |x.2| ≤ ((2 * n : ℕ) : ℤ) →
              max |y.1| |y.2| ≤ ((2 * n : ℕ) : ℤ) → ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p →
                (p.length : ℝ) ≤ L * ((2 * n : ℕ) : ℝ)) →
            ∀ j : ℕ, max |(O.Gp ρ ω x₁ j).1| |(O.Gp ρ ω x₁ j).2| ≤ ((2 * n : ℕ) : ℤ) →
              (j : ℝ) ≤ L * ((2 * n : ℕ) : ℝ)

end AhlbergHoffman.A2.PartF
