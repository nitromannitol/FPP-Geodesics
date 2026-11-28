/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.PartD.Core.Fusion
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.A2.Statements.LatticeShift
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Statements of `Obligations/GlobalCoalescence.lean` as propositions

Each `Stmt.Fnnn` below is the statement of the theorem `Fnnn` of `AhlbergHoffman/A2/PartF/Obligations/GlobalCoalescence.lean`,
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

/-- Statement of `E_nc_borel_and_bound` (`Obligations/GlobalCoalescence.lean`). -/
abbrev Stmt.F644 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1) (x₁ x₂ w₀ : Vertex) (P₂ : List Vertex) (Encl : Config → Slope → Prop)
    (_ : ∀ ω ρ, Encl ω ρ ↔ (IsRhoStar C J ω w₀ P₂ ρ ∧ ρ ∈ slopeSet P ∩ J.int μ ∧
      PartD.pathPrefix (O.Gm ρ ω w₀) P₂.length = P₂ ∧
      P₂ ≠ PartD.pathPrefix (O.Gp ρ ω w₀) P₂.length ∧
      P₂ ≠ PartD.pathPrefix (C.G J.ρl ω w₀) P₂.length ∧
      2 * Ms < O.Bp ρ ω w₀ x₁ - O.Bm ρ ω w₀ x₁ ∧
      cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁))),
    ∃ Ωm : Set Config, MeasurableSet Ωm ∧ P Ωm = 1 ∧ MeasurableSet (Ωm ∩ {ω | ∃ ρ, Encl ω ρ}) ∧
      (∀ T : Set EReal, MeasurableSet T →
        MeasurableSet (Ωm ∩ {ω | ∃ (ρ : Slope) (B₂ : Vertex → Vertex → ℝ), Encl ω ρ ∧
          IsBusemann ω (O.Gp ρ ω x₂) B₂ ∧ (⨆ z ∈ Set.range (O.Gp ρ ω x₁), (((passageTime ω x₁ z : ℝ) - B₂ x₁ z : ℝ) : EReal)) ∈ T})) ∧
      (∀ T' : Set ℝ, MeasurableSet T' →
        MeasurableSet (Ωm ∩ {ω | ∃ (ρ : Slope) (B₂ : Vertex → Vertex → ℝ), Encl ω ρ ∧
          IsBusemann ω (O.Gp ρ ω x₂) B₂ ∧ B₂ x₁ x₂ ∈ T'})) ∧
      ∀ ω ∈ Ωm, ∀ (ρ : Slope) (B₂ : Vertex → Vertex → ℝ), Encl ω ρ → IsBusemann ω (O.Gp ρ ω x₂) B₂ →
        0 ≤ (⨆ z ∈ Set.range (O.Gp ρ ω x₁), (((passageTime ω x₁ z : ℝ) - B₂ x₁ z : ℝ) : EReal)) ∧ (⨆ z ∈ Set.range (O.Gp ρ ω x₁), (((passageTime ω x₁ z : ℝ) - B₂ x₁ z : ℝ) : EReal)) ≤ (((2 * (passageTime ω x₁ x₂ : ℝ)) : ℝ) : EReal)

/-- Statement of `coalesce_of_shared_edge_rationals` (`Obligations/GlobalCoalescence.lean`). -/
abbrev Stmt.F645 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∃ Ω₂ : Set Config, MeasurableSet Ω₂ ∧ P Ω₂ = 1 ∧ ∀ ω' ∈ Ω₂, ∀ (ρ : Slope) (x₁ x₂ : Vertex) (e : Edge),
      ρ ∈ accRight μ (slopeSet P) Q J → PartD.RayUsesEdge (O.Gp ρ ω' x₁) e →
      (∃ s₀ ∈ Q ∩ J.arc μ, Chart.r ρ < Chart.r s₀ ∧ ∀ s ∈ Q ∩ J.arc μ, Chart.r ρ < Chart.r s →
        Chart.r s < Chart.r s₀ → PartD.RayUsesEdge (C.G s ω' x₂) e) →
        Coalesce (O.Gp ρ ω' x₂) (O.Gp ρ ω' x₁) ∧
          ¬ cutLT C J ω' x₂ (O.Gp ρ ω' x₂) (O.Gp ρ ω' x₁)

/-- Statement of `caseA_lowered_ray_eq_disjoint` (`Obligations/GlobalCoalescence.lean`). -/
abbrev Stmt.F665 : Prop :=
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
          ∀ x₂ : Vertex, cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁) →
            (∃ sj : ℕ → Slope, (∀ i, sj i ∈ Q ∩ J.arc μ) ∧ (∀ i, Chart.r ρ < Chart.r (sj i)) ∧
              Tendsto (fun i => Chart.r (sj i)) atTop (𝓝 (Chart.r ρ)) ∧
              ∀ i, ¬ PartD.RayUsesEdge (C.G (sj i) ω' x₂) e) →
            O.Gp ρ ω' x₂ = O.Gp ρ ω x₂ ∧
            Disjoint (Set.range (O.Gp ρ ω x₁)) (Set.range (O.Gp ρ ω x₂)) ∧
            ∀ k : ℕ, passageTime ω' x₂ (O.Gp ρ ω x₂ k) = passageTime ω x₂ (O.Gp ρ ω x₂ k)

/-- Statement of `caseA_busemann_eq_far` (`Obligations/GlobalCoalescence.lean`). -/
abbrev Stmt.F666 : Prop :=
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
          ∀ x₂ : Vertex, cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁) →
            (∃ sj : ℕ → Slope, (∀ i, sj i ∈ Q ∩ J.arc μ) ∧ (∀ i, Chart.r ρ < Chart.r (sj i)) ∧
              Tendsto (fun i => Chart.r (sj i)) atTop (𝓝 (Chart.r ρ)) ∧
              ∀ i, ¬ PartD.RayUsesEdge (C.G (sj i) ω' x₂) e) →
            ∀ (B₂ B₂' : Vertex → Vertex → ℝ), IsBusemann ω (O.Gp ρ ω x₂) B₂ →
              IsBusemann ω' (O.Gp ρ ω x₂) B₂' → ∀ (c : ℝ) (j m : ℕ), (⨆ z ∈ Set.range (O.Gp ρ ω x₁), (((passageTime ω x₁ z : ℝ) - B₂ x₁ z : ℝ) : EReal)) ≤ (c : EReal) →
                s(O.Gp ρ ω x₁ j, O.Gp ρ ω x₁ (j + 1)) = (e : Sym2 Vertex) →
                (passageTime ω x₁ (O.Gp ρ ω x₁ (j + 1)) : ℝ) + passageTime ω x₁ x₂ + c / 2 + 1 <
                  passageTime ω x₁ (O.Gp ρ ω x₁ m) →
                B₂' x₂ (O.Gp ρ ω x₁ m) = B₂ x₂ (O.Gp ρ ω x₁ m)

/-- Statement of `caseA_lowered_ray_stable` (`Obligations/GlobalCoalescence.lean`). -/
abbrev Stmt.F646 : Prop :=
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
          ∀ x₂ : Vertex, cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁) →
            (∃ sj : ℕ → Slope, (∀ i, sj i ∈ Q ∩ J.arc μ) ∧ (∀ i, Chart.r ρ < Chart.r (sj i)) ∧
              Tendsto (fun i => Chart.r (sj i)) atTop (𝓝 (Chart.r ρ)) ∧
              ∀ i, ¬ PartD.RayUsesEdge (C.G (sj i) ω' x₂) e) →
            O.Gp ρ ω' x₂ = O.Gp ρ ω x₂ ∧
            Disjoint (Set.range (O.Gp ρ ω x₁)) (Set.range (O.Gp ρ ω x₂)) ∧
            (∀ k : ℕ, passageTime ω' x₂ (O.Gp ρ ω x₂ k) = passageTime ω x₂ (O.Gp ρ ω x₂ k)) ∧
            ∀ (B₂ B₂' : Vertex → Vertex → ℝ), IsBusemann ω (O.Gp ρ ω x₂) B₂ →
              IsBusemann ω' (O.Gp ρ ω x₂) B₂' → ∀ (c : ℝ) (j m : ℕ), (⨆ z ∈ Set.range (O.Gp ρ ω x₁), (((passageTime ω x₁ z : ℝ) - B₂ x₁ z : ℝ) : EReal)) ≤ (c : EReal) →
                s(O.Gp ρ ω x₁ j, O.Gp ρ ω x₁ (j + 1)) = (e : Sym2 Vertex) →
                (passageTime ω x₁ (O.Gp ρ ω x₁ (j + 1)) : ℝ) + passageTime ω x₁ x₂ + c / 2 + 1 <
                  passageTime ω x₁ (O.Gp ρ ω x₁ m) →
                B₂' x₂ (O.Gp ρ ω x₁ m) = B₂ x₂ (O.Gp ρ ω x₁ m)

/-- Statement of `psi_shift_of_lowering` (`Obligations/GlobalCoalescence.lean`). -/
abbrev Stmt.F647 : Prop :=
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
          ∀ x₂ : Vertex, cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁) →
            (∃ sj : ℕ → Slope, (∀ i, sj i ∈ Q ∩ J.arc μ) ∧ (∀ i, Chart.r ρ < Chart.r (sj i)) ∧
              Tendsto (fun i => Chart.r (sj i)) atTop (𝓝 (Chart.r ρ)) ∧
              ∀ i, ¬ PartD.RayUsesEdge (C.G (sj i) ω' x₂) e) →
            ∀ (B₂ B₂' : Vertex → Vertex → ℝ), IsBusemann ω (O.Gp ρ ω x₂) B₂ →
              IsBusemann ω' (O.Gp ρ ω x₂) B₂' → ∀ j : ℕ,
                s(O.Gp ρ ω x₁ j, O.Gp ρ ω x₁ (j + 1)) = (e : Sym2 Vertex) →
                B₂ x₁ x₂ + min 0 (bDefect ω B₂ x₁ (O.Gp ρ ω x₁ (j + 1)) - ((ω e : ℝ) - (s : ℝ))) ≤
                    B₂' x₁ x₂ ∧
                  B₂' x₁ x₂ ≤ B₂ x₁ x₂ +
                    (bDefect ω B₂ x₁ (O.Gp ρ ω x₁ (j + 1)) - ((ω e : ℝ) - (s : ℝ)))

/-- Statement of `phi_drop_of_lowering` (`Obligations/GlobalCoalescence.lean`). -/
abbrev Stmt.F648 : Prop :=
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
          ∀ x₂ : Vertex, cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁) →
            (∃ sj : ℕ → Slope, (∀ i, sj i ∈ Q ∩ J.arc μ) ∧ (∀ i, Chart.r ρ < Chart.r (sj i)) ∧
              Tendsto (fun i => Chart.r (sj i)) atTop (𝓝 (Chart.r ρ)) ∧
              ∀ i, ¬ PartD.RayUsesEdge (C.G (sj i) ω' x₂) e) →
            ∀ (B₂ B₂' : Vertex → Vertex → ℝ), IsBusemann ω (O.Gp ρ ω x₂) B₂ →
              IsBusemann ω' (O.Gp ρ ω x₂) B₂' → ∀ j : ℕ,
                s(O.Gp ρ ω x₁ j, O.Gp ρ ω x₁ (j + 1)) = (e : Sym2 Vertex) →
                (⨆ z ∈ Set.range (O.Gp ρ ω' x₁), (((passageTime ω' x₁ z : ℝ) - B₂' x₁ z : ℝ) : EReal)) + ((min ((ω e : ℝ) - (s : ℝ))
                  (bDefect ω B₂ x₁ (O.Gp ρ ω x₁ (j + 1))) : ℝ) : EReal) ≤ (⨆ z ∈ Set.range (O.Gp ρ ω x₁), (((passageTime ω x₁ z : ℝ) - B₂ x₁ z : ℝ) : EReal))

/-- Statement of `measure_Enc_window_large_eq_zero` (`Obligations/GlobalCoalescence.lean`). -/
abbrev Stmt.F649 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (_ : 6 * μ.1 (toPlane (1, 0)) < A₀) (x₁ x₂ w₀ : Vertex) (P₂ : List Vertex)
    (j : ℕ) (_ : 2 ≤ j) (Encl : Config → Slope → Prop)
    (_ : ∀ ω ρ, Encl ω ρ ↔ (IsRhoStar C J ω w₀ P₂ ρ ∧ ρ ∈ slopeSet P ∩ J.int μ ∧
      PartD.pathPrefix (O.Gm ρ ω w₀) P₂.length = P₂ ∧
      P₂ ≠ PartD.pathPrefix (O.Gp ρ ω w₀) P₂.length ∧
      P₂ ≠ PartD.pathPrefix (C.G J.ρl ω w₀) P₂.length ∧
      2 * Ms < O.Bp ρ ω w₀ x₁ - O.Bm ρ ω w₀ x₁ ∧
      cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁))),
    P {ω | ∃ (ρ : Slope) (B₂ : Vertex → Vertex → ℝ), Encl ω ρ ∧ IsBusemann ω (O.Gp ρ ω x₂) B₂ ∧
      (⨆ z ∈ Set.range (O.Gp ρ ω x₁), (((passageTime ω x₁ z : ℝ) - B₂ x₁ z : ℝ) : EReal)) ∈ Set.Ico (((j : ℝ) * δ₀ / 8 : ℝ) : EReal)
        (((j : ℝ) * δ₀ / 8 + δ₀ / 8 : ℝ) : EReal)} = 0

/-- Statement of `measure_Enc_window_dyadic_eq_zero` (`Obligations/GlobalCoalescence.lean`). -/
abbrev Stmt.F650 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (_ : 6 * μ.1 (toPlane (1, 0)) < A₀) (x₁ x₂ w₀ : Vertex) (P₂ : List Vertex)
    (k : ℤ) (_ : (2 : ℝ) ^ (-k) ≤ δ₀) (Encl : Config → Slope → Prop)
    (_ : ∀ ω ρ, Encl ω ρ ↔ (IsRhoStar C J ω w₀ P₂ ρ ∧ ρ ∈ slopeSet P ∩ J.int μ ∧
      PartD.pathPrefix (O.Gm ρ ω w₀) P₂.length = P₂ ∧
      P₂ ≠ PartD.pathPrefix (O.Gp ρ ω w₀) P₂.length ∧
      P₂ ≠ PartD.pathPrefix (C.G J.ρl ω w₀) P₂.length ∧
      2 * Ms < O.Bp ρ ω w₀ x₁ - O.Bm ρ ω w₀ x₁ ∧
      cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁))),
    P {ω | ∃ (ρ : Slope) (B₂ : Vertex → Vertex → ℝ), Encl ω ρ ∧ IsBusemann ω (O.Gp ρ ω x₂) B₂ ∧
      (⨆ z ∈ Set.range (O.Gp ρ ω x₁), (((passageTime ω x₁ z : ℝ) - B₂ x₁ z : ℝ) : EReal)) ∈ Set.Ico (((2 : ℝ) ^ (-k - 1) : ℝ) : EReal) (((2 : ℝ) ^ (-k) : ℝ) : EReal)} = 0

/-- Statement of `measure_Enc_window_psi_eq_zero` (`Obligations/GlobalCoalescence.lean`). -/
abbrev Stmt.F651 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (_ : 6 * μ.1 (toPlane (1, 0)) < A₀) (x₁ x₂ w₀ : Vertex) (P₂ : List Vertex)
    (j : ℤ) (Encl : Config → Slope → Prop)
    (_ : ∀ ω ρ, Encl ω ρ ↔ (IsRhoStar C J ω w₀ P₂ ρ ∧ ρ ∈ slopeSet P ∩ J.int μ ∧
      PartD.pathPrefix (O.Gm ρ ω w₀) P₂.length = P₂ ∧
      P₂ ≠ PartD.pathPrefix (O.Gp ρ ω w₀) P₂.length ∧
      P₂ ≠ PartD.pathPrefix (C.G J.ρl ω w₀) P₂.length ∧
      2 * Ms < O.Bp ρ ω w₀ x₁ - O.Bm ρ ω w₀ x₁ ∧
      cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁))),
    P {ω | ∃ (ρ : Slope) (B₂ : Vertex → Vertex → ℝ), Encl ω ρ ∧ IsBusemann ω (O.Gp ρ ω x₂) B₂ ∧
      (⨆ z ∈ Set.range (O.Gp ρ ω x₁), (((passageTime ω x₁ z : ℝ) - B₂ x₁ z : ℝ) : EReal)) = (0 : EReal) ∧
      B₂ x₁ x₂ ∈ Set.Ico ((j : ℝ) * δ₀ / 2) (((j : ℝ) + 1) * δ₀ / 2)} = 0

/-- Statement of `globallyCoalescent_Gp_of_anchored` (`Obligations/GlobalCoalescence.lean`). -/
abbrev Stmt.F652 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (_ : 6 * μ.1 (toPlane (1, 0)) < A₀),
    ∀ᵐ ω ∂P, ∀ ρ : Slope, ρ ∈ slopeSet P → ρ ∈ J.int μ →
      (∀ x : Vertex, IsAnchoredLeft P μ J O Ms ω x ρ) → GloballyCoalescent (O.Gp ρ ω)

/-- Statement of `globallyCoalescent_Gm_of_anchored` (`Obligations/GlobalCoalescence.lean`). -/
abbrev Stmt.F653 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (_ : 6 * μ.1 (toPlane (1, 0)) < A₀),
    ∀ᵐ ω ∂P, ∀ ρ : Slope, ρ ∈ slopeSet P → ρ ∈ J.int μ →
      (∀ x : Vertex, IsAnchoredRight P μ J O Ms ω x ρ) → GloballyCoalescent (O.Gm ρ ω)

/-- Statement of `globallyCoalescent_of_anchored` (`Obligations/GlobalCoalescence.lean`). -/
abbrev Stmt.F654 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (_ : 6 * μ.1 (toPlane (1, 0)) < A₀),
    ∀ᵐ ω ∂P, ∀ ρ : Slope, ρ ∈ slopeSet P → ρ ∈ J.int μ →
      ((∀ x : Vertex, IsAnchoredLeft P μ J O Ms ω x ρ) → GloballyCoalescent (O.Gp ρ ω)) ∧
      ((∀ x : Vertex, IsAnchoredRight P μ J O Ms ω x ρ) → GloballyCoalescent (O.Gm ρ ω))

/-- Statement of `ae_mem_jumpSetIntPlus_of_mem_palmIntPlusRec` (`Obligations/GlobalCoalescence.lean`). -/
abbrev Stmt.F655 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (_ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (H₀ : ℕ) (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (Xint : Set (Config × Slope)) (_ : Xint = palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R)
    {Y : Config → Slope → ℤ → Vertex} (_ : IsIntSiteData μ C J t₀ (H₀ : ℝ) Xint Y),
    ∀ᵐ z ∂Q₀, z ∈ Xint → z.2 ∈ jumpSetIntPlus P μ J O Ms Xint z.1

/-- Statement of `exists_isJumpSubfamily_jumpSetIntPlus` (`Obligations/GlobalCoalescence.lean`). -/
abbrev Stmt.F656 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (_ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (H₀ : ℕ) (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (Xint : Set (Config × Slope)) (_ : Xint = palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R)
    {Y : Config → Slope → ℤ → Vertex} (_ : IsIntSiteData μ C J t₀ (H₀ : ℝ) Xint Y),
    ∃ (Xb : Set (Config × Slope)) (Ω' : Set Config), MeasurableSet Xb ∧ Xb ⊆ Xint ∧ Q₀ (Xint \ Xb) = 0 ∧
      MeasurableSet Ω' ∧ P Ω' = 1 ∧ (∀ (z : Vertex) (ω : Config), latticeShift z ω ∈ Ω' ↔ ω ∈ Ω') ∧
      IsJumpSubfamily P μ J O
        (fun ω => {ρ | ω ∈ Ω' ∧ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω}) ∧
      ∀ᵐ ω ∂P, jumpSetIntPlus P μ J O Ms Xb ω = jumpSetIntPlus P μ J O Ms Xint ω

/-- Statement of `ae_jumpSetIntPlus_nonempty` (`Obligations/GlobalCoalescence.lean`). -/
abbrev Stmt.F657 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (_ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (H₀ : ℕ) (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (Xint : Set (Config × Slope)) (_ : Xint = palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R)
    {Y : Config → Slope → ℤ → Vertex} (_ : IsIntSiteData μ C J t₀ (H₀ : ℝ) Xint Y)
    (_ : 0 < Q₀ (palmIntPlus μ C J t₀ (H₀ : ℝ) O)),
    ∀ᵐ ω ∂P, (jumpSetIntPlus P μ J O Ms Xint ω).Nonempty

/-- Statement of `lintegral_jump_observable_pos` (`Obligations/GlobalCoalescence.lean`). -/
abbrev Stmt.F658 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (_ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (H₀ : ℕ) (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (Xint : Set (Config × Slope)) (_ : Xint = palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R)
    {Y : Config → Slope → ℤ → Vertex} (_ : IsIntSiteData μ C J t₀ (H₀ : ℝ) Xint Y)
    (_ : 0 < Q₀ (palmIntPlus μ C J t₀ (H₀ : ℝ) O)),
    0 < ∫⁻ z in {z : Config × Slope | z ∈ palmSpace μ C J t₀ (H₀ : ℝ) ∧
        z.2 ∈ jumpSetIntPlus P μ J O Ms Xint z.1},
      ENNReal.ofReal (O.Bp z.2 z.1 0 (X z.1 z.2 1) - O.Bm z.2 z.1 0 (X z.1 z.2 1)) ∂Q₀

/-- Statement of `jumpSetIntPlus_nonempty_and_flux_pos` (`Obligations/GlobalCoalescence.lean`). -/
abbrev Stmt.F659 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (_ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (H₀ : ℕ) (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (Xint : Set (Config × Slope)) (_ : Xint = palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R)
    {Y : Config → Slope → ℤ → Vertex} (_ : IsIntSiteData μ C J t₀ (H₀ : ℝ) Xint Y)
    (_ : 0 < Q₀ (palmIntPlus μ C J t₀ (H₀ : ℝ) O)),
    (∀ᵐ ω ∂P, (jumpSetIntPlus P μ J O Ms Xint ω).Nonempty) ∧
      Integrable (fun ω => ∑' ρ : ↥(jumpSetIntPlus P μ J O Ms Xint ω),
        (O.Bp (ρ : Slope) ω 0 (1, 0) - O.Bm (ρ : Slope) ω 0 (1, 0))) P ∧
      0 < ∫ ω, ∑' ρ : ↥(jumpSetIntPlus P μ J O Ms Xint ω),
        (O.Bp (ρ : Slope) ω 0 (1, 0) - O.Bm (ρ : Slope) ω 0 (1, 0)) ∂P

end AhlbergHoffman.A2.PartF
