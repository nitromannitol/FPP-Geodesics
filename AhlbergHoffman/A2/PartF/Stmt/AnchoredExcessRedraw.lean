/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.PartD.Core.Fusion
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.A2.PartE.Core.Excess

/-!
# Statements of `Obligations/AnchoredExcessRedraw.lean` as propositions

Each `Stmt.Fnnn` below is the statement of the theorem `Fnnn` of `AhlbergHoffman/A2/PartF/Obligations/AnchoredExcessRedraw.lean`,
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

/-- Statement: on a Borel full event, lowering the weight of one edge keeps the tail of every canonical
ray `G_r(x)`, `r ∈ Q`: the rays before and after the lowering coalesce. -/
abbrev Stmt.F634 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∃ Ω₂ : Set Config, MeasurableSet Ω₂ ∧ P Ω₂ = 1 ∧ ∀ ω ∈ Ω₂, ∀ ω' ∈ Ω₂, ∀ (e : Edge) (s : ℝ≥0),
      ω' = PartD.lowerEdge ω e s → s ≤ ω e → ∀ r ∈ Q, ∀ x : Vertex,
        Coalesce (C.G r ω' x) (C.G r ω x)

/-- Statement: the output events of the excess argument (`e` is an edge of `G_{ρ*+}(x₁)` before its
last visit to `K_{2n}`, which comes by step `2 L n`) are Borel on a full event, and a configuration lies in
at most `2 L n` of them. -/
abbrev Stmt.F635 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O)
    (S : Vertex → Vertex → List Vertex → ℝ → ℕ → Edge → Set Config)
    (_ : ∀ x₁ w₀ P₂ L n e, S x₁ w₀ P₂ L n e = {ω' | ∃ ρ : Slope, IsRhoStar C J ω' w₀ P₂ ρ ∧
      ρ ∈ slopeSet P ∩ J.int μ ∧ ∃ j : ℕ,
        (max |(O.Gp ρ ω' x₁ j).1| |(O.Gp ρ ω' x₁ j).2| ≤ ((2 * n : ℕ) : ℤ) ∧
          ∀ k : ℕ, j < k → ((2 * n : ℕ) : ℤ) < max |(O.Gp ρ ω' x₁ k).1| |(O.Gp ρ ω' x₁ k).2|) ∧
        (j : ℝ) ≤ 2 * L * n ∧
        ∃ i : ℕ, i < j ∧ s(O.Gp ρ ω' x₁ i, O.Gp ρ ω' x₁ (i + 1)) = (e : Sym2 Vertex)}),
    ∃ Ωm : Set Config, MeasurableSet Ωm ∧ P Ωm = 1 ∧ ∀ (x₁ w₀ : Vertex) (P₂ : List Vertex) (L : ℝ)
      (n : ℕ), 0 ≤ L →
        (∀ e : Edge, MeasurableSet (Ωm ∩ S x₁ w₀ P₂ L n e)) ∧
        ∀ (ω' : Config) (F : Finset Edge), (∀ e ∈ F, ω' ∈ S x₁ w₀ P₂ L n e) →
          (F.card : ℝ) ≤ 2 * L * n

/-- Statement: on a Borel full event, the event `E₀` (some slope `ρ` satisfies `E₀cl ω ρ`) is Borel, and
so is the part of it where `Φ_0^+ = sup_{z ∈ V(G_{ρ+}(0))} (T(0, z) - B_{ρ-}(0, z))` lies in a given Borel
subset of `[-∞, ∞]`. -/
abbrev Stmt.F636 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1) (w₀ : Vertex) (P₂ Pplus Pminus : List Vertex)
    (_ : Pplus.length = Pminus.length) (_ : Pplus ≠ Pminus) (E₀cl : Config → Slope → Prop)
    (_ : ∀ ω ρ, E₀cl ω ρ ↔ (IsRhoStar C J ω w₀ P₂ ρ ∧ ρ ∈ slopeSet P ∩ J.int μ ∧
      PartD.pathPrefix (O.Gm ρ ω w₀) P₂.length = P₂ ∧
      P₂ ≠ PartD.pathPrefix (O.Gp ρ ω w₀) P₂.length ∧
      P₂ ≠ PartD.pathPrefix (C.G J.ρl ω w₀) P₂.length ∧
      2 * Ms < O.Bp ρ ω w₀ 0 - O.Bm ρ ω w₀ 0 ∧
      PartD.pathPrefix (O.Gp ρ ω 0) Pplus.length = Pplus ∧
      PartD.pathPrefix (O.Gm ρ ω 0) Pminus.length = Pminus)),
    ∃ Ωm : Set Config, MeasurableSet Ωm ∧ P Ωm = 1 ∧ MeasurableSet (Ωm ∩ {ω | ∃ ρ, E₀cl ω ρ}) ∧
      ∀ T : Set EReal, MeasurableSet T →
        MeasurableSet (Ωm ∩ {ω | ∃ ρ, E₀cl ω ρ ∧ (⨆ z ∈ Set.range (O.Gp ρ ω 0), (((passageTime ω 0 z : ℝ) - O.Bm ρ ω 0 z : ℝ) : EReal)) ∈ T})

/-- Statement: lowering an edge `e = {g_j, g_{j+1}}` of `g = G_{ρ+}(x₁)` by `d` lowers `T(x₁, g_m)` by
`d` for every `m ≥ j + 1`. -/
abbrev Stmt.F660 : Prop :=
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
          ∀ j : ℕ, s(O.Gp ρ ω x₁ j, O.Gp ρ ω x₁ (j + 1)) = (e : Sym2 Vertex) →
            ∀ m : ℕ, j + 1 ≤ m →
              (passageTime ω' x₁ (O.Gp ρ ω x₁ m) : ℝ) =
                (passageTime ω x₁ (O.Gp ρ ω x₁ m) : ℝ) - ((ω e : ℝ) - (s : ℝ))

/-- Statement: after the lowering of an edge of `g = G_{ρ+}(x₁)` by `d`, the canonical cocycles
`B_{s'}`, `s' ∈ Q`, at far vertices of `g` satisfy
`B_{s'}^{ω'}(x₁, g_m) - B_{s'}^ω(x₁, g_m) ≥ min(0, d_{B_{s'}}^ω(x₁, q) - d)`, with `q` the head of the edge. -/
abbrev Stmt.F661 : Prop :=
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
          ∀ j : ℕ, s(O.Gp ρ ω x₁ j, O.Gp ρ ω x₁ (j + 1)) = (e : Sym2 Vertex) →
            ∀ (c : ℝ) (m : ℕ),
              (passageTime ω x₁ (O.Gp ρ ω x₁ (j + 1)) : ℝ) + (c + 3) / 2 < passageTime ω x₁ (O.Gp ρ ω x₁ m) →
              ∀ s' ∈ Q, (passageTime ω x₁ (O.Gp ρ ω x₁ m) : ℝ) - C.B s' ω x₁ (O.Gp ρ ω x₁ m) < c + 1 →
                min 0 ((passageTime ω x₁ (O.Gp ρ ω x₁ (j + 1)) : ℝ) - C.B s' ω x₁ (O.Gp ρ ω x₁ (j + 1)) -
                    ((ω e : ℝ) - (s : ℝ))) ≤
                  C.B s' ω' x₁ (O.Gp ρ ω x₁ m) - C.B s' ω x₁ (O.Gp ρ ω x₁ m)

/-- Statement: after the lowering of an edge of `g = G_{ρ+}(x₁)` by `d`, the excess
`T(x₁, g_m) - B_{ρ-}(x₁, g_m)` at a far vertex `g_m` drops by at least `min(d, d_{B_{ρ-}}^ω(x₁, q))`. -/
abbrev Stmt.F662 : Prop :=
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
          ∀ j : ℕ, s(O.Gp ρ ω x₁ j, O.Gp ρ ω x₁ (j + 1)) = (e : Sym2 Vertex) →
            ∀ (c : ℝ) (m : ℕ),
              (⨆ z ∈ Set.range (O.Gp ρ ω x₁), (((passageTime ω x₁ z : ℝ) - O.Bm ρ ω x₁ z : ℝ) : EReal)) ≤
                (c : EReal) →
              (passageTime ω x₁ (O.Gp ρ ω x₁ (j + 1)) : ℝ) + (c + 3) / 2 < passageTime ω x₁ (O.Gp ρ ω x₁ m) →
                ((passageTime ω' x₁ (O.Gp ρ ω x₁ m) : ℝ) - O.Bm ρ ω' x₁ (O.Gp ρ ω x₁ m)) +
                    min ((ω e : ℝ) - (s : ℝ))
                      ((passageTime ω x₁ (O.Gp ρ ω x₁ (j + 1)) : ℝ) - O.Bm ρ ω x₁ (O.Gp ρ ω x₁ (j + 1))) ≤
                  (passageTime ω x₁ (O.Gp ρ ω x₁ m) : ℝ) - O.Bm ρ ω x₁ (O.Gp ρ ω x₁ m)

/-- Statement: on a Borel full event, lowering an edge of `G_{ρ+}(x₁)` by `d` lowers
`Φ_0^+ = sup_{z ∈ V(G_{ρ+}(x₁))} (T(x₁, z) - B_{ρ-}(x₁, z))` by at least `min(d, T(x₁, q) - B_{ρ-}(x₁, q))`,
where `q` is the head of the edge. -/
abbrev Stmt.F637 : Prop :=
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
          ∀ j : ℕ, s(O.Gp ρ ω x₁ j, O.Gp ρ ω x₁ (j + 1)) = (e : Sym2 Vertex) →
            (⨆ z ∈ Set.range (O.Gp ρ ω x₁), (((passageTime ω x₁ z : ℝ) - O.Bm ρ ω x₁ z : ℝ) : EReal)) ≠ ⊤ →
              (⨆ z ∈ Set.range (O.Gp ρ ω' x₁), (((passageTime ω' x₁ z : ℝ) - O.Bm ρ ω' x₁ z : ℝ) : EReal)) + ((min ((ω e : ℝ) - (s : ℝ))
                ((passageTime ω x₁ (O.Gp ρ ω x₁ (j + 1)) : ℝ) - O.Bm ρ ω x₁ (O.Gp ρ ω x₁ (j + 1))) : ℝ) : EReal) ≤
                (⨆ z ∈ Set.range (O.Gp ρ ω x₁), (((passageTime ω x₁ z : ℝ) - O.Bm ρ ω x₁ z : ℝ) : EReal))

/-- Statement: `P(E₀ ∩ {Φ_0^+ ∈ [r₀, r₀ + δ₀/8)}) = 0` for `r₀ = j δ₀/8` with `j ≥ 2`. -/
abbrev Stmt.F638 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (_ : 6 * μ.1 (toPlane (1, 0)) < A₀) (w₀ : Vertex) (P₂ Pplus Pminus : List Vertex)
    (_ : Pplus.length = Pminus.length) (_ : Pplus ≠ Pminus) (j : ℕ) (_ : 2 ≤ j) (E₀cl : Config → Slope → Prop)
    (_ : ∀ ω ρ, E₀cl ω ρ ↔ (IsRhoStar C J ω w₀ P₂ ρ ∧ ρ ∈ slopeSet P ∩ J.int μ ∧
      PartD.pathPrefix (O.Gm ρ ω w₀) P₂.length = P₂ ∧
      P₂ ≠ PartD.pathPrefix (O.Gp ρ ω w₀) P₂.length ∧
      P₂ ≠ PartD.pathPrefix (C.G J.ρl ω w₀) P₂.length ∧
      2 * Ms < O.Bp ρ ω w₀ 0 - O.Bm ρ ω w₀ 0 ∧
      PartD.pathPrefix (O.Gp ρ ω 0) Pplus.length = Pplus ∧
      PartD.pathPrefix (O.Gm ρ ω 0) Pminus.length = Pminus)),
    P {ω | ∃ ρ, E₀cl ω ρ ∧ (⨆ z ∈ Set.range (O.Gp ρ ω 0), (((passageTime ω 0 z : ℝ) - O.Bm ρ ω 0 z : ℝ) : EReal)) ∈
      Set.Ico (((j : ℝ) * δ₀ / 8 : ℝ) : EReal) (((j : ℝ) * δ₀ / 8 + δ₀ / 8 : ℝ) : EReal)} = 0

/-- Statement: `P(E₀ ∩ {Φ_0^+ ∈ [2^{-k-1}, 2^{-k})}) = 0` for every integer `k` with `2^{-k} ≤ δ₀`. -/
abbrev Stmt.F639 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (_ : 6 * μ.1 (toPlane (1, 0)) < A₀) (w₀ : Vertex) (P₂ Pplus Pminus : List Vertex)
    (_ : Pplus.length = Pminus.length) (_ : Pplus ≠ Pminus) (k : ℤ) (_ : (2 : ℝ) ^ (-k) ≤ δ₀)
    (E₀cl : Config → Slope → Prop)
    (_ : ∀ ω ρ, E₀cl ω ρ ↔ (IsRhoStar C J ω w₀ P₂ ρ ∧ ρ ∈ slopeSet P ∩ J.int μ ∧
      PartD.pathPrefix (O.Gm ρ ω w₀) P₂.length = P₂ ∧
      P₂ ≠ PartD.pathPrefix (O.Gp ρ ω w₀) P₂.length ∧
      P₂ ≠ PartD.pathPrefix (C.G J.ρl ω w₀) P₂.length ∧
      2 * Ms < O.Bp ρ ω w₀ 0 - O.Bm ρ ω w₀ 0 ∧
      PartD.pathPrefix (O.Gp ρ ω 0) Pplus.length = Pplus ∧
      PartD.pathPrefix (O.Gm ρ ω 0) Pminus.length = Pminus)),
    P {ω | ∃ ρ, E₀cl ω ρ ∧ (⨆ z ∈ Set.range (O.Gp ρ ω 0), (((passageTime ω 0 z : ℝ) - O.Bm ρ ω 0 z : ℝ) : EReal)) ∈
      Set.Ico (((2 : ℝ) ^ (-k - 1) : ℝ) : EReal) (((2 : ℝ) ^ (-k) : ℝ) : EReal)} = 0

/-- Statement: `P(E₀ ∩ {Φ_0^+ = 0}) = 0`. -/
abbrev Stmt.F640 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (_ : 6 * μ.1 (toPlane (1, 0)) < A₀) (w₀ : Vertex) (P₂ Pplus Pminus : List Vertex)
    (_ : Pplus.length = Pminus.length) (_ : Pplus ≠ Pminus) (E₀cl : Config → Slope → Prop)
    (_ : ∀ ω ρ, E₀cl ω ρ ↔ (IsRhoStar C J ω w₀ P₂ ρ ∧ ρ ∈ slopeSet P ∩ J.int μ ∧
      PartD.pathPrefix (O.Gm ρ ω w₀) P₂.length = P₂ ∧
      P₂ ≠ PartD.pathPrefix (O.Gp ρ ω w₀) P₂.length ∧
      P₂ ≠ PartD.pathPrefix (C.G J.ρl ω w₀) P₂.length ∧
      2 * Ms < O.Bp ρ ω w₀ 0 - O.Bm ρ ω w₀ 0 ∧
      PartD.pathPrefix (O.Gp ρ ω 0) Pplus.length = Pplus ∧
      PartD.pathPrefix (O.Gm ρ ω 0) Pminus.length = Pminus)),
    P {ω | ∃ ρ, E₀cl ω ρ ∧ (⨆ z ∈ Set.range (O.Gp ρ ω 0), (((passageTime ω 0 z : ℝ) - O.Bm ρ ω 0 z : ℝ) : EReal)) = (0 : EReal)} = 0

/-- Statement: on a Borel full event, the event `E₁` (some slope `ρ` satisfies `E₁cl ω ρ`) is Borel, and
so is the part of it where the cylinder excess `Φ_{0,P₁}^+` lies in a given Borel subset of `[-∞, ∞]`. -/
abbrev Stmt.F641 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1) (w₀ : Vertex) (P₂ P₁ : List Vertex) (E₁cl : Config → Slope → Prop)
    (_ : ∀ ω ρ, E₁cl ω ρ ↔ (IsRhoStar C J ω w₀ P₂ ρ ∧ ρ ∈ slopeSet P ∩ J.int μ ∧
      PartD.pathPrefix (O.Gm ρ ω w₀) P₂.length = P₂ ∧
      P₂ ≠ PartD.pathPrefix (O.Gp ρ ω w₀) P₂.length ∧
      P₂ ≠ PartD.pathPrefix (C.G J.ρl ω w₀) P₂.length ∧
      2 * Ms < O.Bp ρ ω w₀ 0 - O.Bm ρ ω w₀ 0 ∧
      1 ≤ P₁.length ∧ (PartD.cyl ω 0 P₁).Nonempty ∧
      P₁ ∉ [PartD.pathPrefix (O.Gp ρ ω 0) P₁.length, PartD.pathPrefix (O.Gm ρ ω 0) P₁.length,
        PartD.pathPrefix (C.G J.rStar ω 0) P₁.length] ∧
      PartD.cyl ω 0 P₁ ⊆ endInterval C J O ω 0 ρ)),
    ∃ Ωm : Set Config, MeasurableSet Ωm ∧ P Ωm = 1 ∧ MeasurableSet (Ωm ∩ {ω | ∃ ρ, E₁cl ω ρ}) ∧
      ∀ T : Set EReal, MeasurableSet T →
        MeasurableSet (Ωm ∩ {ω | ∃ ρ, E₁cl ω ρ ∧ PartE.excessPhi (fun ω'' x' => O.Gp ρ ω'' x') ω 0 P₁ ∈ T})

/-- Statement: after the lowering, `Cyl_{x₁}(P₁; ω') ⊆ Cyl_{x₁}(P₁; ω)` and every ray of
`Cyl_{x₁}(P₁; ω')` avoids the lowered edge. -/
abbrev Stmt.F663 : Prop :=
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
          ∀ (P₁ : List Vertex) (r₀ : ℝ), max |x₁.1| |x₁.2| + (P₁.length : ℤ) < (n : ℤ) →
            P₁ ≠ PartD.pathPrefix (O.Gp ρ ω x₁) P₁.length → δ₀ < (ω e : ℝ) - (s : ℝ) →
            PartE.excessPhi (fun ω'' x' => O.Gp ρ ω'' x') ω x₁ P₁ ≤ ((r₀ + δ₀ / 2 : ℝ) : EReal) →
              PartD.cyl ω' x₁ P₁ ⊆ PartD.cyl ω x₁ P₁ ∧
              (∀ γ ∈ PartD.cyl ω' x₁ P₁, ¬ PartD.RayUsesEdge γ e)

/-- Statement: after the lowering, the cylinder excess satisfies `Φ_{x₁,P₁}^+(ω') < r₀`. -/
abbrev Stmt.F664 : Prop :=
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
          ∀ (P₁ : List Vertex) (r₀ : ℝ), max |x₁.1| |x₁.2| + (P₁.length : ℤ) < (n : ℤ) →
            P₁ ≠ PartD.pathPrefix (O.Gp ρ ω x₁) P₁.length → δ₀ < (ω e : ℝ) - (s : ℝ) →
            PartE.excessPhi (fun ω'' x' => O.Gp ρ ω'' x') ω x₁ P₁ ≤ ((r₀ + δ₀ / 2 : ℝ) : EReal) →
              PartE.excessPhi (fun ω'' x' => O.Gp ρ ω'' x') ω' x₁ P₁ < ((r₀ : ℝ) : EReal)

/-- Statement: lowering an edge of `G_{ρ+}(x₁)` outside `E(K_n)` by `d > δ₀` shrinks the cylinder
`Cyl_{x₁}(P₁)`, its rays avoid the edge, and `Φ_{x₁,P₁}^+` drops below `r₀`. -/
abbrev Stmt.F642 : Prop :=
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
          ∀ (P₁ : List Vertex) (r₀ : ℝ), max |x₁.1| |x₁.2| + (P₁.length : ℤ) < (n : ℤ) →
            P₁ ≠ PartD.pathPrefix (O.Gp ρ ω x₁) P₁.length → δ₀ < (ω e : ℝ) - (s : ℝ) →
            PartE.excessPhi (fun ω'' x' => O.Gp ρ ω'' x') ω x₁ P₁ ≤ ((r₀ + δ₀ / 2 : ℝ) : EReal) →
              PartD.cyl ω' x₁ P₁ ⊆ PartD.cyl ω x₁ P₁ ∧
              (∀ γ ∈ PartD.cyl ω' x₁ P₁, ¬ PartD.RayUsesEdge γ e) ∧
              PartE.excessPhi (fun ω'' x' => O.Gp ρ ω'' x') ω' x₁ P₁ < ((r₀ : ℝ) : EReal)

/-- Statement: `P(E₁ ∩ {r₀ ≤ Φ_{0,P₁}^+ ≤ r₀ + δ₀/2}) = 0`. -/
abbrev Stmt.F643 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (_ : 6 * μ.1 (toPlane (1, 0)) < A₀) (w₀ : Vertex) (P₂ P₁ : List Vertex) (r₀ : ℝ)
    (_ : 0 ≤ r₀) (E₁cl : Config → Slope → Prop)
    (_ : ∀ ω ρ, E₁cl ω ρ ↔ (IsRhoStar C J ω w₀ P₂ ρ ∧ ρ ∈ slopeSet P ∩ J.int μ ∧
      PartD.pathPrefix (O.Gm ρ ω w₀) P₂.length = P₂ ∧
      P₂ ≠ PartD.pathPrefix (O.Gp ρ ω w₀) P₂.length ∧
      P₂ ≠ PartD.pathPrefix (C.G J.ρl ω w₀) P₂.length ∧
      2 * Ms < O.Bp ρ ω w₀ 0 - O.Bm ρ ω w₀ 0 ∧
      1 ≤ P₁.length ∧ (PartD.cyl ω 0 P₁).Nonempty ∧
      P₁ ∉ [PartD.pathPrefix (O.Gp ρ ω 0) P₁.length, PartD.pathPrefix (O.Gm ρ ω 0) P₁.length,
        PartD.pathPrefix (C.G J.rStar ω 0) P₁.length] ∧
      PartD.cyl ω 0 P₁ ⊆ endInterval C J O ω 0 ρ)),
    P {ω | ∃ ρ, E₁cl ω ρ ∧ PartE.excessPhi (fun ω'' x' => O.Gp ρ ω'' x') ω 0 P₁ ∈
      Set.Icc ((r₀ : ℝ) : EReal) ((r₀ + δ₀ / 2 : ℝ) : EReal)} = 0

end AhlbergHoffman.A2.PartF
