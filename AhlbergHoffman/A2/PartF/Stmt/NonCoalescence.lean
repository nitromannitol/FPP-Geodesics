/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.Infra.Planar.TreeOrder
public import AhlbergHoffman.Infra.Planar.Line

/-!
# Statements of `Obligations/NonCoalescence.lean` as propositions

Each `Stmt.Fnnn` below is the statement of the theorem `Fnnn` of `AhlbergHoffman/A2/PartF/Obligations/NonCoalescence.lean`,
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

/-- Statement of `disjoint_rays_of_cutLT` (`Obligations/NonCoalescence.lean`). -/
abbrev Stmt.F445 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x₁ x₂ : Vertex,
      cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁) →
        Disjoint (Set.range (O.Gp ρ ω x₁)) (Set.range (O.Gp ρ ω x₂)) ∧
        ∀ k : ℕ, O.Gp ρ ω (O.Gp ρ ω x₁ k) = (fun n => O.Gp ρ ω x₁ (k + n)) ∧
          cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω (O.Gp ρ ω x₁ k))

/-- Statement of `smooth_accRight_of_cutLT` (`Obligations/NonCoalescence.lean`). -/
abbrev Stmt.F446 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x₁ x₂ : Vertex,
      cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁) →
        ρ ∈ smoothSlopes μ (slopeSet P) Q ∧ ρ ∈ accRight μ (slopeSet P) Q J

/-- Statement of `lineOfRays_isLine_and_eventually_sides` (`Obligations/NonCoalescence.lean`). -/
abbrev Stmt.F465 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P),
    ∀ᵐ ω ∂P, ∀ (v x : Vertex) (a b k : Ray), a ∈ rays ω v → b ∈ rays ω v → a ≠ b → k ∈ rays ω x →
      ¬ Coalesce k a → ¬ Coalesce k b →
        Planar.IsLine Planar.squareLattice (Planar.lineOfRays a b) ∧
          (EndsCCW a k b ↔ ∀ᶠ j in atTop, Planar.IsRightOf (Planar.lineOfRays a b) (k j)) ∧
          (EndsCCW a b k ↔ ∀ᶠ j in atTop, Planar.IsLeftOf (Planar.lineOfRays a b) (k j))

/-- Statement of `endsCCW_chain_right_of_approximants` (`Obligations/NonCoalescence.lean`). -/
abbrev Stmt.F466 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x₁ x₂ : Vertex,
      cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁) →
        C.G (-J.ρl) ω x₂ ≠ O.Gp ρ ω x₂ ∧
        ∀ z ∈ Set.range (O.Gp ρ ω x₁), ∀ q ∈ Q ∩ J.arc μ, Chart.r ρ < Chart.r q →
          EndsCCW (C.G (-J.ρl) ω x₂) (C.G q ω z) (O.Gp ρ ω x₂) ∧
            ¬ Coalesce (C.G q ω z) (C.G (-J.ρl) ω x₂) ∧ ¬ Coalesce (C.G q ω z) (O.Gp ρ ω x₂)

/-- Statement of `endsCCW_chain_left_of_gp` (`Obligations/NonCoalescence.lean`). -/
abbrev Stmt.F467 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x₁ x₂ : Vertex,
      cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁) →
        ∀ z ∈ Set.range (O.Gp ρ ω x₁),
          EndsCCW (C.G (-J.ρl) ω x₂) (O.Gp ρ ω x₂) (O.Gp ρ ω z) ∧
            ¬ Coalesce (O.Gp ρ ω z) (C.G (-J.ρl) ω x₂) ∧ ¬ Coalesce (O.Gp ρ ω z) (O.Gp ρ ω x₂)

/-- Statement of `tails_on_sides_of_curve` (`Obligations/NonCoalescence.lean`). -/
abbrev Stmt.F447 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x₁ x₂ : Vertex,
      cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁) →
        ∀ z ∈ Set.range (O.Gp ρ ω x₁),
          (∀ q ∈ Q ∩ J.arc μ, Chart.r ρ < Chart.r q →
            ∀ᶠ k in atTop,
              Planar.IsRightOf (Planar.lineOfRays (C.G (-J.ρl) ω x₂) (O.Gp ρ ω x₂)) (C.G q ω z k)) ∧
          ∀ᶠ k in atTop,
            Planar.IsLeftOf (Planar.lineOfRays (C.G (-J.ρl) ω x₂) (O.Gp ρ ω x₂)) (O.Gp ρ ω z k)

/-- Statement of `finite_Qplus_inter_Qminus` (`Obligations/NonCoalescence.lean`). -/
abbrev Stmt.F448 : Prop :=
  ∀ (z x : Vertex) (H H' : ℝ),
    (Qplus z H ∩ Qminus x H').Finite

/-- Statement of `exists_bound_visit_index_of_finite` (`Obligations/NonCoalescence.lean`). -/
abbrev Stmt.F468 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P),
    ∀ᵐ ω ∂P, ∀ (z : Vertex) (F : Set Vertex), F.Finite →
      ∃ L : ℕ, ∀ g ∈ rays ω z, ∀ j : ℕ, L < j → g j ∉ F

/-- Statement of `exists_tail_avoiding_curve_of_approximants` (`Obligations/NonCoalescence.lean`). -/
abbrev Stmt.F469 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x₁ x₂ : Vertex,
      cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁) →
        ∀ z ∈ Set.range (O.Gp ρ ω x₁), ∀ M : ℕ, ∃ k : ℕ,
          Planar.IsLeftOf (Planar.lineOfRays (C.G (-J.ρl) ω x₂) (O.Gp ρ ω x₂)) (O.Gp ρ ω z k) ∧
          ∀ᶠ q in rightFilter μ Q J ρ, C.G q ω z k = O.Gp ρ ω z k ∧
            ∀ j : ℕ, k ≤ j → C.G q ω z j ∉ Set.range (C.G (-J.ρl) ω x₂) ∧
              ∀ i : ℕ, i ≤ M → C.G q ω z j ≠ O.Gp ρ ω x₂ i

/-- Statement of `exists_mem_tail_of_walk_left_to_right` (`Obligations/NonCoalescence.lean`). -/
abbrev Stmt.F470 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P),
    ∀ᵐ ω ∂P, ∀ (v : Vertex) (a b : Ray), a ∈ rays ω v → b ∈ rays ω v → a ≠ b → ∀ (M : ℕ)
      (u w : Vertex) (p : Planar.squareLattice.Walk u w),
      Planar.IsLeftOf (Planar.lineOfRays a b) u → Planar.IsRightOf (Planar.lineOfRays a b) w →
      (∀ y ∈ p.support, y ∉ Set.range a ∧ ∀ i : ℕ, i ≤ M → y ≠ b i) →
        ∃ y ∈ p.support, ∃ n : ℕ, M ≤ n ∧ b n = y

/-- Statement of `meets_ray_of_approximating_geodesics` (`Obligations/NonCoalescence.lean`). -/
abbrev Stmt.F449 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {O : OneSided} (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x₁ x₂ : Vertex,
      cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁) →
        ∀ z ∈ Set.range (O.Gp ρ ω x₁), ∀ M : ℕ, ∀ᶠ q in rightFilter μ Q J ρ,
          ∃ w ∈ Set.range (C.G q ω z), ∃ k : ℕ, M ≤ k ∧ O.Gp ρ ω x₂ k = w

/-- Statement of `busemann_le_oneSided` (`Obligations/NonCoalescence.lean`). -/
abbrev Stmt.F450 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x₁ x₂ : Vertex,
      cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁) →
        ∀ B₂ : Vertex → Vertex → ℝ, IsBusemann ω (O.Gp ρ ω x₂) B₂ →
          ∀ z ∈ Set.range (O.Gp ρ ω x₁), B₂ z x₂ ≤ O.Bp ρ ω z x₂

/-- Statement of `defect_eq_sub_and_le` (`Obligations/NonCoalescence.lean`). -/
abbrev Stmt.F451 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x₁ x₂ : Vertex,
      cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁) →
        ∀ B₂ : Vertex → Vertex → ℝ, IsBusemann ω (O.Gp ρ ω x₂) B₂ →
          ∀ z ∈ Set.range (O.Gp ρ ω x₁),
            bDefect ω B₂ x₁ z =
              (O.Bp ρ ω x₁ x₂ - B₂ x₁ x₂) - (O.Bp ρ ω z x₂ - B₂ z x₂) ∧
            O.Bp ρ ω x₁ x₂ - B₂ x₁ x₂ ≤ 2 * (passageTime ω x₁ x₂ : ℝ)

/-- Statement of `defect_le_busemann_diff` (`Obligations/NonCoalescence.lean`). -/
abbrev Stmt.F452 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x₁ x₂ : Vertex,
      cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁) →
        ∀ B₂ : Vertex → Vertex → ℝ, IsBusemann ω (O.Gp ρ ω x₂) B₂ →
          ∀ z ∈ Set.range (O.Gp ρ ω x₁),
            bDefect ω B₂ x₁ z ≤ O.Bp ρ ω x₁ x₂ - B₂ x₁ x₂ ∧
            O.Bp ρ ω x₁ x₂ - B₂ x₁ x₂ ≤ 2 * (passageTime ω x₁ x₂ : ℝ)

/-- Statement of `exists_last_index_mem_support` (`Obligations/NonCoalescence.lean`). -/
abbrev Stmt.F453 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P),
    ∀ᵐ ω ∂P, ∀ (x₁ x₂ : Vertex) (g : ℕ → Vertex), g ∈ rays ω x₂ → ∀ G : grid.Walk x₂ x₁,
      ∃ i : ℕ, g i ∈ G.support ∧ ∀ j : ℕ, i < j → g j ∉ G.support

/-- Statement of `exists_far_vertex_defect_le` (`Obligations/NonCoalescence.lean`). -/
abbrev Stmt.F454 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x₁ x₂ : Vertex,
      cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁) →
        ∀ B₂ : Vertex → Vertex → ℝ, IsBusemann ω (O.Gp ρ ω x₂) B₂ →
          ∀ (m : ℕ) (Cm : ℝ), (∀ k : ℕ, k ≤ m → (passageTime ω x₂ (O.Gp ρ ω x₂ k) : ℝ) ≤ Cm) →
            ∃ z ∈ Set.range (O.Gp ρ ω x₁),
              Cm + 3 * (passageTime ω x₁ x₂ : ℝ) + 1 < (passageTime ω x₁ z : ℝ) ∧
              (passageTime ω x₁ z : ℝ) - B₂ x₂ z ≤ 3 * (passageTime ω x₁ x₂ : ℝ)

/-- Statement of `geodesic_avoids_prefix_of_far_vertex` (`Obligations/NonCoalescence.lean`). -/
abbrev Stmt.F455 : Prop :=
  ∀ (ω : Config) {x₂ : Vertex} {g : ℕ → Vertex}
    (_ : g ∈ rays ω x₂) {B₂ : Vertex → Vertex → ℝ} (_ : IsBusemann ω g B₂) (m : ℕ) (Cm : ℝ)
    (_ : ∀ k : ℕ, k ≤ m → (passageTime ω x₂ (g k) : ℝ) ≤ Cm) (x₁ z : Vertex)
    (_ : Cm + 3 * (passageTime ω x₁ x₂ : ℝ) + 1 < (passageTime ω x₁ z : ℝ))
    (_ : (passageTime ω x₁ z : ℝ) - B₂ x₂ z ≤ 3 * (passageTime ω x₁ x₂ : ℝ)),
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r → ∀ p : grid.Walk z (g r), p.IsPath → IsGeodesic ω p →
      ∀ k : ℕ, k ≤ m → g k ∉ p.support

/-- Statement of `exists_competitor_path` (`Obligations/NonCoalescence.lean`). -/
abbrev Stmt.F456 : Prop :=
  ∀ (ω : Config) {x₁ x₂ : Vertex} {g₁ g₂ : ℕ → Vertex} (_ : g₁ ∈ rays ω x₁)
    (_ : g₂ ∈ rays ω x₂) (_ : Disjoint (Set.range g₁) (Set.range g₂)) {k₀ m r kz : ℕ} (_ : 1 ≤ k₀)
    (_ : k₀ < m) (_ : m < r) (G₂₁ : grid.Walk x₂ x₁) (_ : G₂₁.IsPath ∧ IsGeodesic ω G₂₁)
    (_ : ∀ j : ℕ, k₀ ≤ j → g₂ j ∉ G₂₁.support) (Gz : grid.Walk (g₁ kz) (g₂ r))
    (_ : Gz.IsPath ∧ IsGeodesic ω Gz) (_ : ∀ k : ℕ, k ≤ m → g₂ k ∉ Gz.support),
    ∃ π : grid.Walk x₂ (g₂ r), π.IsPath ∧ Disjoint {e | e ∈ π.edges} (segEdges g₂ k₀ m) ∧
      (walkCost ω π : ℝ) ≤
        (passageTime ω x₂ x₁ : ℝ) + passageTime ω x₁ (g₁ kz) + passageTime ω (g₁ kz) (g₂ r)

/-- Statement of `detourInfty_le_four_mul_passageTime` (`Obligations/NonCoalescence.lean`). -/
abbrev Stmt.F457 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {O : OneSided} (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x₁ x₂ : Vertex,
      cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁) →
        ∀ G : grid.Walk x₂ x₁, G.IsPath → IsGeodesic ω G →
          ∀ k₀ i : ℕ, k₀ = i + 1 → O.Gp ρ ω x₂ i ∈ G.support →
            (∀ j : ℕ, i < j → O.Gp ρ ω x₂ j ∉ G.support) →
            ∀ (q : ℤ → Vertex) (hq : IsBigeodesic ω q), Function.Injective q → q 0 = x₂ →
              (fun n : ℕ => q n) = O.Gp ρ ω x₂ →
                detourInfty ω q hq k₀ ≤ ((4 * (passageTime ω x₁ x₂ : ℝ) : ℝ) : EReal)

end AhlbergHoffman.A2.PartF
