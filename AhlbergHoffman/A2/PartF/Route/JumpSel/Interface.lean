/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.AnchoredExcessRedraw.TailSharingOutput
public import AhlbergHoffman.A2.PartF.Stmt.Selector

/-!
# Jump selector: shared statements

The window arguments for the anchored excess and for global coalescence
identified the slope of a lowered configuration with the slope `ρ` of the original configuration. That
identification fails on explicit configurations. The jump selector replaces it:

* `ρ` is the only slope of a rational chart bin whose jump `B_{σ+}(a, b) - B_{σ-}(a, b)` at the anchor pair exceeds
  `κ`, and its own jump exceeds `2 M* + κ`;
* lowering one edge by `d ≤ M*` moves every one-sided Busemann value by at most `d`, so every jump moves by at
  most `2 d`, and `ρ` is the only slope that can satisfy the same conditions after the lowering;
* the output of the lowered configuration is charged to the few slopes of the bin with a jump above `κ`.

This file states the four facts shared by the arguments. They are proved in the other files of this directory.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace JumpSelAux

/-- **FJ1.** Almost surely, lowering one edge by `d` moves each one-sided Busemann value of an accumulated slope by
at most `d`. -/
def LoweredOneSidedBound : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∃ Ω₂ : Set Config, MeasurableSet Ω₂ ∧ P Ω₂ = 1 ∧ ∀ ω ∈ Ω₂, ∀ ω' ∈ Ω₂, ∀ (e : Edge) (s : ℝ≥0),
      ω' = PartD.lowerEdge ω e s → s ≤ ω e → ∀ σ ∈ slopeSet P ∩ J.int μ, ∀ a b : Vertex,
        (σ ∈ accRight μ (slopeSet P) Q J →
          |O.Bp σ ω' a b - O.Bp σ ω a b| ≤ (ω e : ℝ) - (s : ℝ)) ∧
        (σ ∈ accLeft μ (slopeSet P) Q J →
          |O.Bm σ ω' a b - O.Bm σ ω a b| ≤ (ω e : ℝ) - (s : ℝ))

/-- **FJ2–FJ3.** Almost surely, for every pair `(a, b)` and every `κ > 0`, the slopes whose jump at `(a, b)` exceeds
`κ` form a finite set with at most `4 T(a, b) / κ` elements, and each of them is the only one of them in some
rational bin inside the chart. -/
def JumpIsolation : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ (a b : Vertex) (κ : ℝ), 0 < κ →
      {σ | σ ∈ slopeSet P ∩ J.int μ ∧ κ < |O.Bp σ ω a b - O.Bm σ ω a b|}.Finite ∧
      ({σ | σ ∈ slopeSet P ∩ J.int μ ∧ κ < |O.Bp σ ω a b - O.Bm σ ω a b|}.ncard : ℝ) * κ ≤
        4 * (passageTime ω a b : ℝ) ∧
      ∀ ρ ∈ slopeSet P ∩ J.int μ, κ < |O.Bp ρ ω a b - O.Bm ρ ω a b| →
        ∃ r₁ r₂ : ℚ, Chart.r J.ρl ≤ (r₁ : ℝ) ∧ (r₁ : ℝ) < Chart.r ρ ∧ Chart.r ρ < (r₂ : ℝ) ∧
          (r₂ : ℝ) ≤ Chart.r J.ρr ∧
          ∀ σ ∈ slopeSet P ∩ J.int μ, (r₁ : ℝ) < Chart.r σ → Chart.r σ < (r₂ : ℝ) →
            κ < |O.Bp σ ω a b - O.Bm σ ω a b| → σ = ρ

/-- The jump-selected output event: `T(a, b) ≤ L₀`, and the edge `e` lies on the last-visit segment of `G_{σ+}(x)`
in the box of radius `2 n` (of index at most `2 L n`) for some slope `σ` of the bin `(r₁, r₂)` whose jump at
`(a, b)` exceeds `κ`. -/
def jumpOutput (P : Measure Config) (μ : PlaneNorm) (J : Chart) (O : OneSided) (a b x : Vertex)
    (r₁ r₂ : ℚ) (κ L₀ L : ℝ) (n : ℕ) (e : Edge) : Set Config :=
  {ω | (passageTime ω a b : ℝ) ≤ L₀ ∧ ∃ σ ∈ slopeSet P ∩ J.int μ, (r₁ : ℝ) < Chart.r σ ∧
    Chart.r σ < (r₂ : ℝ) ∧ κ < |O.Bp σ ω a b - O.Bm σ ω a b| ∧
    AnchoredExcessRedrawAux.outputCondition O x L n e ω σ}

/-- **FJ4.** The jump-selected output events are Borel on a full-measure set, and on that set a family of edges
lying in all of them has at most `4 L₀ · 2 L n / κ` elements. -/
def JumpOutputBorel : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∃ Ωm : Set Config, MeasurableSet Ωm ∧ P Ωm = 1 ∧
      ∀ (a b x : Vertex) (r₁ r₂ : ℚ) (κ L₀ L : ℝ) (n : ℕ), 0 < κ → 0 ≤ L₀ → 0 ≤ L →
        (∀ e : Edge, MeasurableSet (Ωm ∩ jumpOutput P μ J O a b x r₁ r₂ κ L₀ L n e)) ∧
        ∀ ω ∈ Ωm, ∀ F : Finset Edge, (∀ e ∈ F, ω ∈ jumpOutput P μ J O a b x r₁ r₂ κ L₀ L n e) →
          (F.card : ℝ) * κ ≤ 4 * L₀ * (2 * L * n)

/-- **Selection events.** For a Borel slope selector `r`, the events "`r` lies in `D ∩ int(J)` and in the bin
`(r₁, r₂)`, and its jump at `(a, b)` exceeds `c`" are Borel on a full-measure set. -/
def SelectedJumpBorel : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (r : Config → Slope) (_ : Measurable r),
    ∃ E : Set Config, MeasurableSet E ∧ P E = 1 ∧ ∀ (a b : Vertex) (r₁ r₂ : ℚ) (c : ℝ),
      MeasurableSet {ω | ω ∈ E ∧ r ω ∈ slopeSet P ∩ J.int μ ∧ (r₁ : ℝ) < Chart.r (r ω) ∧
        Chart.r (r ω) < (r₂ : ℝ) ∧ c < O.Bp (r ω) ω a b - O.Bm (r ω) ω a b}

/-- **The jump-selected resampling count** (the single-edge resampling count applied to the lowering of an eligible edge). It is the
count of the window arguments, with the identification of the slope of the lowered configuration and of its output
segment supplied by the jump selector. An argument provides its event `A` with the anchored slope
of each configuration, its eligible edges and their lower bound, the output condition along `G_{ρ+}(x)` at the
lowered configuration, and its escape, which may use `IsRhoStar` at the lowered configuration. -/
def JumpSelectedCount : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (Ms : ℝ)
    (w x : Vertex) (p : List Vertex) (A : Set Config) (_ : MeasurableSet A)
    (Cn : ℕ → Set Config) (_ : ∀ n, MeasurableSet (Cn n))
    (_ : Tendsto (fun n => P (Cn n)) atTop (𝓝 1))
    (elig : ℕ → Edge → Set Config) (_ : ∀ n e, MeasurableSet (elig n e))
    (_ : ∀ n e, ∀ ω ∈ elig n e, t₀ < (ω e : ℝ) ∧ (ω e : ℝ) ≤ Ms)
    (a L : ℝ) (_ : 0 < a) (_ : 0 ≤ L)
    (_ : ∀ n, ∀ ω ∈ A ∩ Cn n, ∃ F : Finset Edge,
      (∀ e ∈ F, ¬ PartB.IsBoxEdge n e ∧ ω ∈ elig n e) ∧ a * n ≤ F.card)
    (_ : ∀ ω ∈ A, ∃ ρ, IsRhoStar C J ω w p ρ ∧ ρ ∈ slopeSet P ∩ J.int μ ∧
      2 * Ms < O.Bp ρ ω w x - O.Bm ρ ω w x)
    (Ω : Set Config) (_ : MeasurableSet Ω) (_ : P Ω = 1)
    (_ : ∀ n e, ¬ PartB.IsBoxEdge n e → ∀ ω ∈ A ∩ Cn n ∩ elig n e, ∀ s : ℝ≥0, (s : ℝ) < t₀ - δ₀ →
      PartD.lowerEdge ω e s ∈ Ω → ∀ ρ, IsRhoStar C J ω w p ρ → ρ ∈ slopeSet P ∩ J.int μ →
        AnchoredExcessRedrawAux.outputCondition O x L n e (PartD.lowerEdge ω e s) ρ ∧
          (IsRhoStar C J (PartD.lowerEdge ω e s) w p ρ → PartD.lowerEdge ω e s ∉ A)),
    P A = 0

end JumpSelAux

end AhlbergHoffman.A2.PartF
