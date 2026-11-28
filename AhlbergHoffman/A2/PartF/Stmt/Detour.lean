/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.PartF.Core.Constants
public import AhlbergHoffman.A2.PartD.Core.Fusion
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.A2.Statements.OtherEdges
public import AhlbergHoffman.A2.Statements.GeodesicLength
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Statements of `Obligations/Detour.lean` as propositions

Each `Stmt.Fnnn` below is the statement of the theorem `Fnnn` of `AhlbergHoffman/A2/PartF/Obligations/Detour.lean`,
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

/-- Statement of `measurableSet_detourWindowSets` (`Obligations/Detour.lean`). -/
abbrev Stmt.F410 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {J : Chart} (_ : IsChart P μ Q J) {α β : Slope} (_ : IsRationalBin μ Q J α β)
    (Pstar : List Vertex) (_ : IsSimplePathFrom 0 Pstar)
    {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (M : ℝ) (_ : 0 ≤ M)
    (E₁ E₂ : Set (Config × (ℤ → Vertex)))
    (_ : E₁ = {p | ∃ h : p.2 ∈ Qbi p.1 0 (J.openBin μ α β) Pstar,
      detourInfty p.1 p.2 (Qbi.isBigeodesic h) Pstar.length ∈
        Set.Ioo (((M - δ₀ / 4 : ℝ)) : EReal) (((M + δ₀ / 4 : ℝ)) : EReal)})
    (_ : E₂ = {p | ∃ h : p.2 ∈ Qbi p.1 0 (J.openBin μ α β) Pstar,
      detourInfty p.1 p.2 (Qbi.isBigeodesic h) Pstar.length ∈
        Set.Ioo (((M + δ₀ / 4 : ℝ)) : EReal) ⊤}),
    (∃ Ω₁ : Set Config, MeasurableSet Ω₁ ∧ P Ω₁ = 1 ∧
      MeasurableSet (E₁ ∩ Prod.fst ⁻¹' Ω₁) ∧ MeasurableSet (E₂ ∩ Prod.fst ⁻¹' Ω₁)) ∧
      NullMeasurableSet (Prod.fst '' E₁) P ∧ NullMeasurableSet (Prod.fst '' E₂) P ∧
      NullMeasurableSet {ω | detourMax ω 0 (J.openBin μ α β) Pstar ∈
        Set.Ico ((M : ℝ) : EReal) (((M + δ₀ / 4 : ℝ)) : EReal)} P ∧
      {ω | detourMax ω 0 (J.openBin μ α β) Pstar ∈
        Set.Ico ((M : ℝ) : EReal) (((M + δ₀ / 4 : ℝ)) : EReal)} ⊆ Prod.fst '' E₁

/-- Statement of `exists_aemeasurable_detourSelectors` (`Obligations/Detour.lean`). -/
abbrev Stmt.F411 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {J : Chart} (_ : IsChart P μ Q J) {α β : Slope} (_ : IsRationalBin μ Q J α β)
    (Pstar : List Vertex) (_ : IsSimplePathFrom 0 Pstar)
    {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (M : ℝ) (_ : 0 ≤ M)
    (E₁ E₂ : Set (Config × (ℤ → Vertex)))
    (_ : E₁ = {p | ∃ h : p.2 ∈ Qbi p.1 0 (J.openBin μ α β) Pstar,
      detourInfty p.1 p.2 (Qbi.isBigeodesic h) Pstar.length ∈
        Set.Ioo (((M - δ₀ / 4 : ℝ)) : EReal) (((M + δ₀ / 4 : ℝ)) : EReal)})
    (_ : E₂ = {p | ∃ h : p.2 ∈ Qbi p.1 0 (J.openBin μ α β) Pstar,
      detourInfty p.1 p.2 (Qbi.isBigeodesic h) Pstar.length ∈
        Set.Ioo (((M + δ₀ / 4 : ℝ)) : EReal) ⊤}),
    ∃ qs qo : Config → ℤ → Vertex, AEMeasurable qs P ∧ AEMeasurable qo P ∧
      ∀ᵐ ω ∂P, (ω ∈ Prod.fst '' E₁ → (ω, qs ω) ∈ E₁) ∧ (ω ∈ Prod.fst '' E₂ → (ω, qo ω) ∈ E₂)

/-- Statement of `exists_detourBorelModification` (`Obligations/Detour.lean`). -/
abbrev Stmt.F412 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {J : Chart} (_ : IsChart P μ Q J) {α β : Slope} (_ : IsRationalBin μ Q J α β)
    (Pstar : List Vertex) (_ : IsSimplePathFrom 0 Pstar)
    {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (M : ℝ) (_ : 0 ≤ M)
    (E₁ E₂ : Set (Config × (ℤ → Vertex)))
    (_ : E₁ = {p | ∃ h : p.2 ∈ Qbi p.1 0 (J.openBin μ α β) Pstar,
      detourInfty p.1 p.2 (Qbi.isBigeodesic h) Pstar.length ∈
        Set.Ioo (((M - δ₀ / 4 : ℝ)) : EReal) (((M + δ₀ / 4 : ℝ)) : EReal)})
    (_ : E₂ = {p | ∃ h : p.2 ∈ Qbi p.1 0 (J.openBin μ α β) Pstar,
      detourInfty p.1 p.2 (Qbi.isBigeodesic h) Pstar.length ∈
        Set.Ioo (((M + δ₀ / 4 : ℝ)) : EReal) ⊤}),
    ∃ (Ωm A B₂ : Set Config) (qs qo : Config → ℤ → Vertex),
      MeasurableSet Ωm ∧ P Ωm = 1 ∧ MeasurableSet A ∧ MeasurableSet B₂ ∧ Measurable qs ∧ Measurable qo ∧
        A = Ωm ∩ {ω | detourMax ω 0 (J.openBin μ α β) Pstar ∈
          Set.Ico ((M : ℝ) : EReal) (((M + δ₀ / 4 : ℝ)) : EReal)} ∧
        (∀ ω ∈ Ωm, ω ∈ B₂ ↔ ω ∈ Prod.fst '' E₂) ∧
        (∀ ω ∈ A, (ω, qs ω) ∈ E₁) ∧ (∀ ω ∈ Ωm ∩ B₂, (ω, qo ω) ∈ E₂)

/-- Statement of `exists_detourGoodEvents` (`Obligations/Detour.lean`). -/
abbrev Stmt.F413 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ),
    ∃ (L : ℝ) (C : ℕ → Set Config), 0 ≤ L ∧ (∀ n, MeasurableSet (C n)) ∧
      Tendsto (fun n => P (C n)) atTop (𝓝 1) ∧
      ∀ (n : ℕ) (ω : Config), ω ∈ C n →
        (∀ x y : Vertex, max |x.1| |x.2| ≤ ((2 * n : ℕ) : ℤ) → max |y.1| |y.2| ≤ ((2 * n : ℕ) : ℤ) →
          ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p → (p.length : ℝ) ≤ L * ((2 * n : ℕ) : ℝ)) ∧
        (∀ x y : Vertex, max |x.1| |x.2| = (n : ℤ) → max |y.1| |y.2| = ((2 * n : ℕ) : ℤ) →
          ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p →
            γ * n < (p.darts.countP fun d => t₀ < (ω ⟨d.edge, d.edge_mem⟩ : ℝ) : ℕ))

/-- Statement of `exists_heavy_edges_on_arm` (`Obligations/Detour.lean`). -/
abbrev Stmt.F414 : Prop :=
  ∀ (ω : Config) {t₀ γ : ℝ} (n : ℕ) (_ : 0 < n)
    (_ : ∀ x y : Vertex, max |x.1| |x.2| = (n : ℤ) → max |y.1| |y.2| = ((2 * n : ℕ) : ℤ) →
      ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p →
        γ * n < (p.darts.countP fun d => t₀ < (ω ⟨d.edge, d.edge_mem⟩ : ℝ) : ℕ))
    {I : Set Slope} {Pstar : List Vertex} {q : ℤ → Vertex} (_ : q ∈ Qbi ω 0 I Pstar),
    ∃ F : Finset Edge, γ * n < (F.card : ℝ) ∧
      ∀ e ∈ F, ¬ PartB.IsBoxEdge n e ∧ PartB.IsBoxEdge (2 * n) e ∧ t₀ < (ω e : ℝ) ∧
        ∃ j : ℕ, n ≤ j ∧ s(q j, q (j + 1)) = (e : Sym2 Vertex)

/-- Statement of `redraw_condExp_landing_gt` (`Obligations/Detour.lean`). -/
abbrev Stmt.F415 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] {t₀ δ₀ γ : ℝ}
    (_ : IsA2Constants P t₀ δ₀ γ) {Ωm : Set Config} (_ : MeasurableSet Ωm) (_ : P Ωm = 1) (e : Edge),
    ∀ᵐ ω ∂P, δ₀ < condExp (otherEdges e) P
      ((Ωm ∩ {ω' : Config | (ω' e : ℝ) < t₀ - δ₀}).indicator fun _ => (1 : ℝ)) ω

/-- Statement of `detourInfty_lowerEdge` (`Obligations/Detour.lean`). -/
abbrev Stmt.F416 : Prop :=
  ∀ {I : Set Slope} {Pstar : List Vertex} (ω : Config) (e : Edge) (s : ℝ≥0)
    (_ : s < ω e) {q : ℤ → Vertex} (hq : q ∈ Qbi ω 0 I Pstar) {j : ℕ} (_ : Pstar.length ≤ j)
    (_ : s(q j, q (j + 1)) = (e : Sym2 Vertex)),
    ∃ hq' : q ∈ Qbi (PartD.lowerEdge ω e s) 0 I Pstar,
      detourInfty (PartD.lowerEdge ω e s) q (Qbi.isBigeodesic hq') Pstar.length =
        detourInfty ω q (Qbi.isBigeodesic hq) Pstar.length + ((((ω e : ℝ) - (s : ℝ) : ℝ)) : EReal)

/-- Statement of `lowered_config_leaves_window` (`Obligations/Detour.lean`). -/
abbrev Stmt.F417 : Prop :=
  ∀ {I : Set Slope} {Pstar : List Vertex} {M δ₀ : ℝ} (_ : 0 < δ₀)
    (E₁ E₂ : Set (Config × (ℤ → Vertex)))
    (_ : E₁ = {p | ∃ h : p.2 ∈ Qbi p.1 0 I Pstar,
      detourInfty p.1 p.2 (Qbi.isBigeodesic h) Pstar.length ∈
        Set.Ioo (((M - δ₀ / 4 : ℝ)) : EReal) (((M + δ₀ / 4 : ℝ)) : EReal)})
    (_ : E₂ = {p | ∃ h : p.2 ∈ Qbi p.1 0 I Pstar,
      detourInfty p.1 p.2 (Qbi.isBigeodesic h) Pstar.length ∈
        Set.Ioo (((M + δ₀ / 4 : ℝ)) : EReal) ⊤})
    (ω : Config) (q : ℤ → Vertex) (_ : (ω, q) ∈ E₁) (e : Edge) (s : ℝ≥0) (_ : s < ω e)
    (_ : δ₀ < (ω e : ℝ) - (s : ℝ)) {j : ℕ} (_ : Pstar.length ≤ j)
    (_ : s(q j, q (j + 1)) = (e : Sym2 Vertex)),
    (PartD.lowerEdge ω e s, q) ∈ E₂ ∧
      (((M + 3 * δ₀ / 4 : ℝ)) : EReal) ≤ detourMax (PartD.lowerEdge ω e s) 0 I Pstar ∧
      PartD.lowerEdge ω e s ∉ {ω' | detourMax ω' 0 I Pstar ∈
        Set.Ico ((M : ℝ) : EReal) (((M + δ₀ / 4 : ℝ)) : EReal)}

/-- Statement of `usesEdge_of_detourInfty_gt` (`Obligations/Detour.lean`). -/
abbrev Stmt.F418 : Prop :=
  ∀ {I : Set Slope} {Pstar : List Vertex} {M δ₀ : ℝ} (ω : Config) (e : Edge)
    (s : ℝ≥0) (_ : s ≤ ω e) (_ : detourMax ω 0 I Pstar < (((M + δ₀ / 4 : ℝ)) : EReal))
    {q' : ℤ → Vertex} (hq' : q' ∈ Qbi (PartD.lowerEdge ω e s) 0 I Pstar)
    (_ : (((M + δ₀ / 4 : ℝ)) : EReal) <
      detourInfty (PartD.lowerEdge ω e s) q' (Qbi.isBigeodesic hq') Pstar.length)
    (_ : detourInfty (PartD.lowerEdge ω e s) q' (Qbi.isBigeodesic hq') Pstar.length < ⊤),
    UsesEdge q' e

/-- Statement of `short_segment_of_mem_out_selection` (`Obligations/Detour.lean`). -/
abbrev Stmt.F419 : Prop :=
  ∀ {L : ℝ} (_ : 0 ≤ L) (ω : Config) (n : ℕ)
    (_ : ∀ x y : Vertex, max |x.1| |x.2| ≤ ((2 * n : ℕ) : ℤ) → max |y.1| |y.2| ≤ ((2 * n : ℕ) : ℤ) →
      ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p → (p.length : ℝ) ≤ L * ((2 * n : ℕ) : ℝ))
    (e : Edge) (s : ℝ≥0) (_ : s ≤ ω e) (_ : PartB.IsBoxEdge (2 * n) e) {q' : ℤ → Vertex}
    (_ : Function.Injective q') (_ : IsBigeodesic (PartD.lowerEdge ω e s) q') (_ : UsesEdge q' e),
    ∃ a b : ℤ, (max |(q' a).1| |(q' a).2| ≤ ((2 * n : ℕ) : ℤ) ∧
        ∀ i < a, ((2 * n : ℕ) : ℤ) < max |(q' i).1| |(q' i).2|) ∧
      (max |(q' b).1| |(q' b).2| ≤ ((2 * n : ℕ) : ℤ) ∧
        ∀ i, b < i → ((2 * n : ℕ) : ℤ) < max |(q' i).1| |(q' i).2|) ∧
      ((b - a : ℤ) : ℝ) ≤ 4 * L * n + 1 ∧
      ∃ i : ℤ, a ≤ i ∧ i < b ∧ s(q' i, q' (i + 1)) = (e : Sym2 Vertex)

/-- Statement of `measurable_outSelection` (`Obligations/Detour.lean`). -/
abbrev Stmt.F420 : Prop :=
  ∀ {L : ℝ} (_ : 0 ≤ L) {Ωm B₂ : Set Config} (_ : MeasurableSet Ωm)
    (_ : MeasurableSet B₂) {qo : Config → ℤ → Vertex} (_ : Measurable qo)
    (S : ℕ → Edge → Set Config)
    (_ : ∀ n e, S n e = {ω' | ω' ∈ Ωm ∧ ω' ∈ B₂ ∧ ∃ a b : ℤ,
      (max |(qo ω' a).1| |(qo ω' a).2| ≤ ((2 * n : ℕ) : ℤ) ∧
        ∀ i < a, ((2 * n : ℕ) : ℤ) < max |(qo ω' i).1| |(qo ω' i).2|) ∧
      (max |(qo ω' b).1| |(qo ω' b).2| ≤ ((2 * n : ℕ) : ℤ) ∧
        ∀ i, b < i → ((2 * n : ℕ) : ℤ) < max |(qo ω' i).1| |(qo ω' i).2|) ∧
      ((b - a : ℤ) : ℝ) ≤ 4 * L * n + 1 ∧
      ∃ i : ℤ, a ≤ i ∧ i < b ∧ s(qo ω' i, qo ω' (i + 1)) = (e : Sym2 Vertex)}),
    (∀ (n : ℕ) (e : Edge), MeasurableSet (S n e)) ∧
      ∀ (n : ℕ) (ω' : Config) (F : Finset Edge), (∀ e ∈ F, ω' ∈ S n e) →
        (F.card : ℝ) ≤ 4 * L * n + 1

/-- Statement of `measure_detourWindowEvent_eq_zero` (`Obligations/Detour.lean`). -/
abbrev Stmt.F421 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {J : Chart} (_ : IsChart P μ Q J) {α β : Slope} (_ : IsRationalBin μ Q J α β)
    (Pstar : List Vertex) (_ : IsSimplePathFrom 0 Pstar)
    {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (M : ℝ) (_ : 0 ≤ M)
    (E₁ E₂ : Set (Config × (ℤ → Vertex)))
    (_ : E₁ = {p | ∃ h : p.2 ∈ Qbi p.1 0 (J.openBin μ α β) Pstar,
      detourInfty p.1 p.2 (Qbi.isBigeodesic h) Pstar.length ∈
        Set.Ioo (((M - δ₀ / 4 : ℝ)) : EReal) (((M + δ₀ / 4 : ℝ)) : EReal)})
    (_ : E₂ = {p | ∃ h : p.2 ∈ Qbi p.1 0 (J.openBin μ α β) Pstar,
      detourInfty p.1 p.2 (Qbi.isBigeodesic h) Pstar.length ∈
        Set.Ioo (((M + δ₀ / 4 : ℝ)) : EReal) ⊤})
    (L : ℝ) (_ : 0 ≤ L) (C : ℕ → Set Config) (_ : ∀ n, MeasurableSet (C n))
    (_ : Tendsto (fun n => P (C n)) atTop (𝓝 1))
    (_ : ∀ (n : ℕ) (ω : Config), ω ∈ C n →
      ∀ x y : Vertex, max |x.1| |x.2| ≤ ((2 * n : ℕ) : ℤ) → max |y.1| |y.2| ≤ ((2 * n : ℕ) : ℤ) →
        ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p → (p.length : ℝ) ≤ L * ((2 * n : ℕ) : ℝ))
    (_ : ∀ (n : ℕ) (ω : Config), ω ∈ C n →
      ∀ x y : Vertex, max |x.1| |x.2| = (n : ℤ) → max |y.1| |y.2| = ((2 * n : ℕ) : ℤ) →
        ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p →
          γ * n < (p.darts.countP fun d => t₀ < (ω ⟨d.edge, d.edge_mem⟩ : ℝ) : ℕ))
    (Ωm A B₂ : Set Config) (qs qo : Config → ℤ → Vertex)
    (_ : MeasurableSet Ωm) (_ : P Ωm = 1) (_ : MeasurableSet A) (_ : MeasurableSet B₂)
    (_ : Measurable qs) (_ : Measurable qo)
    (_ : A = Ωm ∩ {ω | detourMax ω 0 (J.openBin μ α β) Pstar ∈
      Set.Ico ((M : ℝ) : EReal) (((M + δ₀ / 4 : ℝ)) : EReal)})
    (_ : ∀ ω ∈ Ωm, ω ∈ B₂ ↔ ω ∈ Prod.fst '' E₂)
    (_ : ∀ ω ∈ A, (ω, qs ω) ∈ E₁) (_ : ∀ ω ∈ Ωm ∩ B₂, (ω, qo ω) ∈ E₂),
    P A = 0

/-- Statement of `measure_detourWindow_eq_zero` (`Obligations/Detour.lean`). -/
abbrev Stmt.F422 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {J : Chart} (_ : IsChart P μ Q J) {α β : Slope} (_ : IsRationalBin μ Q J α β)
    (Pstar : List Vertex) (_ : IsSimplePathFrom 0 Pstar)
    {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (M : ℝ) (_ : 0 ≤ M),
    P {ω | detourMax ω 0 (J.openBin μ α β) Pstar ∈
      Set.Ico ((M : ℝ) : EReal) (((M + δ₀ / 4 : ℝ)) : EReal)} = 0

/-- Statement of `measure_detourMax_mem_Ico_eq_zero` (`Obligations/Detour.lean`). -/
abbrev Stmt.F423 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {J : Chart} (_ : IsChart P μ Q J) {α β : Slope} (_ : IsRationalBin μ Q J α β)
    (x : Vertex) (Pstar : List Vertex) (_ : IsSimplePathFrom x Pstar),
    P {ω | detourMax ω x (J.openBin μ α β) Pstar ∈ Set.Ico (0 : EReal) ⊤} = 0

end AhlbergHoffman.A2.PartF
