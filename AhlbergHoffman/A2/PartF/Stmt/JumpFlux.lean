/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.PartF.Core.Constants
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Statements of `Obligations/JumpFlux.lean` as propositions

Each `Stmt.Fnnn` below is the statement of the theorem `Fnnn` of `AhlbergHoffman/A2/PartF/Obligations/JumpFlux.lean`,
written as a proposition (its binders become a `∀`), with the same imports and scope lines, so that it
elaborates to the theorem's type. A route theorem `Route.Fnnn : Stmt.Fa → … → Stmt.Fnnn` takes the statements of
the theorems it uses as hypotheses; `AhlbergHoffman/A2/PartF/Wired.lean` chains the routes and the theorems
are closed from it. Generated automatically; do not edit by hand.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-- Statement of `jumpSet_subset_smooth_acc` (`Obligations/JumpFlux.lean`). -/
abbrev Stmt.F530 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, jumpSet P μ J O ω ⊆ smoothSlopes μ (slopeSet P) Q ∩ J.int μ ∩
      accLeft μ (slopeSet P) Q J ∩ accRight μ (slopeSet P) Q J

/-- Statement of `sum_abs_canon_busemann_le` (`Obligations/JumpFlux.lean`). -/
abbrev Stmt.F531 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J),
    ∀ᵐ ω ∂P, ∀ (x y : Vertex) (k : ℕ) (q : ℕ → Slope), (∀ i ≤ k, q i ∈ Q ∩ J.arc μ) →
      (∀ i < k, Chart.r (q i) < Chart.r (q (i + 1))) →
        ∑ i ∈ Finset.range k, |C.B (q (i + 1)) ω x y - C.B (q i) ω x y| ≤
          4 * (passageTime ω x y : ℝ)

/-- Statement of `jump_sSup_eq_oscillation` (`Obligations/JumpFlux.lean`). -/
abbrev Stmt.F532 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ (x y : Vertex) (a b : ℚ), Chart.r J.ρl ≤ a → a < b → (b : ℝ) ≤ Chart.r J.ρr →
      sSup {d : ℝ | ∃ ρ ∈ slopeSet P ∩ J.int μ, (a : ℝ) < Chart.r ρ ∧ Chart.r ρ < b ∧
          d = |O.Bp ρ ω x y - O.Bm ρ ω x y|} =
        sSup {d : ℝ | ∃ a' b' : ℚ, (a : ℝ) < a' ∧ (a' : ℝ) < b' ∧ (b' : ℝ) < b ∧
          d = ⨅ k : ℕ, sSup {e : ℝ | ∃ q₁ ∈ Q ∩ J.arc μ, ∃ q₂ ∈ Q ∩ J.arc μ, (a' : ℝ) ≤ Chart.r q₁ ∧
            Chart.r q₁ < Chart.r q₂ ∧ Chart.r q₂ ≤ b' ∧ Chart.r q₂ - Chart.r q₁ < 1 / ((k : ℝ) + 1) ∧
            e = |C.B q₂ ω x y - C.B q₁ ω x y|}}

/-- Statement of `measurableSet_card_jumps_ge` (`Obligations/JumpFlux.lean`). -/
abbrev Stmt.F533 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {O : OneSided} (_ : IsOneSided P μ Q J C O) (x y : Vertex) (n k : ℕ) (a b : ℚ)
    (_ : Chart.r J.ρl ≤ a) (_ : a < b) (_ : (b : ℝ) ≤ Chart.r J.ρr),
    ∃ Ω₁ : Set Config, MeasurableSet Ω₁ ∧ (∀ᵐ ω ∂P, ω ∈ Ω₁) ∧
      MeasurableSet {ω | ω ∈ Ω₁ ∧ (k : ℕ∞) ≤
        {ρ | ρ ∈ slopeSet P ∩ J.int μ ∧ (a : ℝ) < Chart.r ρ ∧ Chart.r ρ < b ∧
          1 / ((n : ℝ) + 1) < |O.Bp ρ ω x y - O.Bm ρ ω x y|}.encard}

/-- Statement of `exists_enumeration_jumpSet` (`Obligations/JumpFlux.lean`). -/
abbrev Stmt.F534 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∃ (Ω₂ : Set Config) (dom : ℕ → Set Config) (ρ : ℕ → Config → Slope), MeasurableSet Ω₂ ∧
      (∀ᵐ ω ∂P, ω ∈ Ω₂) ∧ (∀ m, MeasurableSet (dom m)) ∧ (∀ m, Measurable (ρ m)) ∧
      ∀ ω ∈ Ω₂, jumpSet P μ J O ω = {s | ∃ m, ω ∈ dom m ∧ ρ m ω = s} ∧
        ∀ m n, ω ∈ dom m → ω ∈ dom n → ρ m ω = ρ n ω → m = n

/-- Statement of `summable_jumps_integrable_flux` (`Obligations/JumpFlux.lean`). -/
abbrev Stmt.F535 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {O : OneSided} (_ : IsOneSided P μ Q J C O) {J' : Config → Set Slope}
    (_ : IsJumpSubfamily P μ J O J'),
    (∀ᵐ ω ∂P,
      Summable (fun ρ : ↥(J' ω) =>
        |O.Bp ρ ω 0 ((1 : ℤ), (0 : ℤ)) - O.Bm ρ ω 0 ((1 : ℤ), (0 : ℤ))|) ∧
      ∑' ρ : ↥(J' ω), |O.Bp ρ ω 0 ((1 : ℤ), (0 : ℤ)) - O.Bm ρ ω 0 ((1 : ℤ), (0 : ℤ))| ≤
        4 * (passageTime ω 0 ((1 : ℤ), (0 : ℤ)) : ℝ)) ∧
    Integrable (fun ω => (passageTime ω 0 ((1 : ℤ), (0 : ℤ)) : ℝ)) P ∧
    Integrable (fun ω => ∑' ρ : ↥(J' ω),
      (O.Bp ρ ω 0 ((1 : ℤ), (0 : ℤ)) - O.Bm ρ ω 0 ((1 : ℤ), (0 : ℤ)))) P

/-- Statement of `gK_bounds_integral` (`Obligations/JumpFlux.lean`). -/
abbrev Stmt.F536 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ)
    (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    {J' : Config → Set Slope} (_ : IsJumpSubfamily P μ J O J') (gK : ℕ → Config → ℝ)
    (_ : ∀ (K : ℕ) (ω : Config), gK K ω =
      ∑' ρ : ↥(J' ω ∩ heavyBigeoSlopes μ J t₀ ω 0),
        (heavyEventA μ C J t₀ (H₀ : ℝ) 0).indicator (fun _ => (1 : ℝ)) ω *
          (if (X ω ρ 1).1 ≤ (K : ℤ) then
            min (O.Bp ρ ω 0 (X ω ρ 1) - O.Bm ρ ω 0 (X ω ρ 1)) (K : ℝ) else 0)),
    ∀ K : ℕ, 1 ≤ K →
      (∀ᵐ ω ∂P, 0 ≤ gK K ω ∧ ENNReal.ofReal (gK K ω) ≤
        (K : ℝ≥0∞) * ∑' e₀ : {e : Edge // (0 : Vertex) ∈ (e : Sym2 Vertex)},
          heavyEdgeCount μ C J t₀ (H₀ : ℝ) e₀ ω) ∧
      Integrable (gK K) P ∧
      ∫ ω, gK K ω ∂P =
        ∫ z in {z : Config × Slope | z ∈ palmSpace μ C J t₀ (H₀ : ℝ) ∧ z.2 ∈ J' z.1 ∧
            (X z.1 z.2 1).1 ≤ (K : ℤ)},
          min (O.Bp z.2 z.1 0 (X z.1 z.2 1) - O.Bm z.2 z.1 0 (X z.1 z.2 1)) (K : ℝ) ∂Q₀

/-- Statement of `ae_recurrent_coneHeight_along_lattice` (`Obligations/JumpFlux.lean`). -/
abbrev Stmt.F537 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    (H₀ : ℕ),
    ∀ᵐ ω ∂P, ∀ H' : ℕ, coneHeight C J ω 0 ≤ ((H' : ℝ) : EReal) →
      ∃ᶠ M : ℕ in atTop,
        coneHeight C J ω (((ell (H₀ : ℝ) : ℤ) * (M : ℤ), 0) : Vertex) ≤ ((H' : ℝ) : EReal)

/-- Statement of `birkhoffSum_flux_eq` (`Obligations/JumpFlux.lean`). -/
abbrev Stmt.F539 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {J' : Config → Set Slope} (_ : IsJumpSubfamily P μ J O J')
    (ξ : Config → ℝ)
    (_ : ∀ ω : Config, ξ ω = ∑' ρ : ↥(J' ω),
      (O.Bp ρ ω 0 ((1 : ℤ), (0 : ℤ)) - O.Bm ρ ω 0 ((1 : ℤ), (0 : ℤ)))),
    ∀ᵐ ω ∂P, ∀ N : ℕ, ∑ j ∈ Finset.range N, ξ (latticeShift (((j : ℤ), (0 : ℤ)) : Vertex) ω) =
      ∑' ρ : ↥(J' ω), (O.Bp ρ ω 0 (((N : ℤ), (0 : ℤ)) : Vertex) -
        O.Bm ρ ω 0 (((N : ℤ), (0 : ℤ)) : Vertex))

/-- Statement of `flux_average_ge_gK_average` (`Obligations/JumpFlux.lean`). -/
abbrev Stmt.F540 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {O : OneSided} (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ)
    (H₀ : ℕ) (_ : 1 ≤ H₀) {X : Config → Slope → ℤ → Vertex}
    (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X) {J' : Config → Set Slope}
    (_ : IsJumpSubfamily P μ J O J') (gK : ℕ → Config → ℝ)
    (_ : ∀ (K : ℕ) (ω : Config), gK K ω =
      ∑' ρ : ↥(J' ω ∩ heavyBigeoSlopes μ J t₀ ω 0),
        (heavyEventA μ C J t₀ (H₀ : ℝ) 0).indicator (fun _ => (1 : ℝ)) ω *
          (if (X ω ρ 1).1 ≤ (K : ℤ) then
            min (O.Bp ρ ω 0 (X ω ρ 1) - O.Bm ρ ω 0 (X ω ρ 1)) (K : ℝ) else 0)),
    ∀ᵐ ω ∂P, ∀ K : ℕ, 1 ≤ K → ∀ H₁ : ℕ, H₀ ≤ H₁ → coneHeight C J ω 0 ≤ ((H₁ : ℝ) : EReal) →
      ∀ M : ℕ, 2 * ell (H₁ : ℝ) + K < ell (H₀ : ℝ) * M →
        coneHeight C J ω ((((ell (H₀ : ℝ) : ℤ) * (M : ℤ), 0)) : Vertex) ≤ ((H₁ : ℝ) : EReal) →
          ∑ m ∈ Finset.Icc ⌈((ell (H₁ : ℝ) : ℝ)) / (ell (H₀ : ℝ) : ℝ)⌉₊
              (M - ⌈((ell (H₁ : ℝ) : ℝ) + K) / (ell (H₀ : ℝ) : ℝ)⌉₊),
            gK K (latticeShift ((((ell (H₀ : ℝ) : ℤ) * (m : ℤ), 0)) : Vertex) ω) ≤
          ∑' ρ : ↥(J' ω), (O.Bp ρ ω 0 ((((ell (H₀ : ℝ) : ℤ) * (M : ℤ), 0)) : Vertex) -
            O.Bm ρ ω 0 ((((ell (H₀ : ℝ) : ℤ) * (M : ℤ), 0)) : Vertex))

/-- Statement of `condExp_flux_ge_gK` (`Obligations/JumpFlux.lean`). -/
abbrev Stmt.F541 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ)
    (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    {J' : Config → Set Slope} (_ : IsJumpSubfamily P μ J O J') (ξ : Config → ℝ)
    (_ : ∀ ω : Config, ξ ω = ∑' ρ : ↥(J' ω),
      (O.Bp ρ ω 0 ((1 : ℤ), (0 : ℤ)) - O.Bm ρ ω 0 ((1 : ℤ), (0 : ℤ))))
    (gK : ℕ → Config → ℝ)
    (_ : ∀ (K : ℕ) (ω : Config), gK K ω =
      ∑' ρ : ↥(J' ω ∩ heavyBigeoSlopes μ J t₀ ω 0),
        (heavyEventA μ C J t₀ (H₀ : ℝ) 0).indicator (fun _ => (1 : ℝ)) ω *
          (if (X ω ρ 1).1 ≤ (K : ℤ) then
            min (O.Bp ρ ω 0 (X ω ρ 1) - O.Bm ρ ω 0 (X ω ρ 1)) (K : ℝ) else 0)),
    ∀ K : ℕ, 1 ≤ K →
      (fun ω => ((ell (H₀ : ℝ) : ℝ))⁻¹ *
          P[gK K | MeasurableSpace.invariants
            (latticeShift ((((ell (H₀ : ℝ) : ℤ), (0 : ℤ))) : Vertex))] ω)
        ≤ᵐ[P] P[ξ | MeasurableSpace.invariants (latticeShift (((1 : ℤ), (0 : ℤ)) : Vertex))]

/-- Statement of `flux_lower_bound` (`Obligations/JumpFlux.lean`). -/
abbrev Stmt.F542 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ)
    (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    {J' : Config → Set Slope} (_ : IsJumpSubfamily P μ J O J'),
    IntegrableOn (fun z : Config × Slope =>
        O.Bp z.2 z.1 0 (X z.1 z.2 1) - O.Bm z.2 z.1 0 (X z.1 z.2 1))
      {z | z ∈ palmSpace μ C J t₀ (H₀ : ℝ) ∧ z.2 ∈ J' z.1} Q₀ ∧
    0 ≤ ∫ z in {z : Config × Slope | z ∈ palmSpace μ C J t₀ (H₀ : ℝ) ∧ z.2 ∈ J' z.1},
      (O.Bp z.2 z.1 0 (X z.1 z.2 1) - O.Bm z.2 z.1 0 (X z.1 z.2 1)) ∂Q₀ ∧
    ((ell (H₀ : ℝ) : ℝ))⁻¹ *
        ∫ z in {z : Config × Slope | z ∈ palmSpace μ C J t₀ (H₀ : ℝ) ∧ z.2 ∈ J' z.1},
          (O.Bp z.2 z.1 0 (X z.1 z.2 1) - O.Bm z.2 z.1 0 (X z.1 z.2 1)) ∂Q₀ ≤
      ∫ ω, ∑' ρ : ↥(J' ω), (O.Bp ρ ω 0 ((1 : ℤ), (0 : ℤ)) - O.Bm ρ ω 0 ((1 : ℤ), (0 : ℤ))) ∂P

end AhlbergHoffman.A2.PartF
