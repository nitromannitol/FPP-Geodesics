/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants

/-!
# Statements of `Obligations/Telescoping.lean` as propositions

Each `Stmt.Fnnn` below is the statement of the theorem `Fnnn` of `AhlbergHoffman/A2/PartF/Obligations/Telescoping.lean`,
written as a proposition (its binders become a `∀`), with the same imports and scope lines, so that it
elaborates to the theorem's type. A route theorem `Route.Fnnn : Stmt.Fa → … → Stmt.Fnnn` takes the statements of
the theorems it uses as hypotheses; `AhlbergHoffman/A2/PartF/Wired.lean` chains the routes and the theorems
are closed from it. Generated automatically; do not edit by hand.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-- Statement of `isRightOf_firstReturn_and_eventually_isLeftOf_tails` (`Obligations/Telescoping.lean`). -/
abbrev Stmt.F309 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {α β : Slope} (_ : IsRationalBin μ Q J α β) {H₀ : ℝ} (_ : 1 ≤ H₀) {B : Vertex → Set Config}
    (_ : IsBinEventFamily C J H₀ (J.openBin μ α β) B),
    ∀ᵐ ω ∂P, ∀ x ∈ horizLattice H₀, ω ∈ B x → ∀ y : Vertex, IsFirstReturn H₀ B x ω y →
      ∀ q ∈ Qbi₀ ω x (J.openBin μ α β),
        Planar.IsRightOf q y ∧ (∀ᶠ n in Filter.atTop, Planar.IsLeftOf q (C.G α ω y n)) ∧
          ∀ᶠ n in Filter.atTop, Planar.IsLeftOf q (C.G (-β) ω y n)

/-- Statement of `ae_exists_isFirstReturn` (`Obligations/Telescoping.lean`). -/
abbrev Stmt.F310 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {C : Canon} {J : Chart} {I : Set Slope} {H₀ : ℝ} (_ : 1 ≤ H₀) {B : Vertex → Set Config}
    (_ : IsBinEventFamily C J H₀ I B),
    ∀ᵐ ω ∂P, ∀ x ∈ horizLattice H₀, ω ∈ B x →
      ∃ y : Vertex, IsFirstReturn H₀ B x ω y ∧ ((ell H₀ : ℕ) : ℤ) ≤ y.1 - x.1

/-- Statement of `exists_mem_G_alpha_inter_forwardRay` (`Obligations/Telescoping.lean`). -/
abbrev Stmt.F311 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {α β : Slope} (_ : IsRationalBin μ Q J α β) {H₀ : ℝ} (_ : 1 ≤ H₀) {B : Vertex → Set Config}
    (_ : IsBinEventFamily C J H₀ (J.openBin μ α β) B),
    ∀ᵐ ω ∂P, ∀ x ∈ horizLattice H₀, ω ∈ B x → ∀ y : Vertex, IsFirstReturn H₀ B x ω y →
      ∀ q ∈ Qbi₀ ω x (J.openBin μ α β),
        ∃ w : Vertex, w ∈ range (C.G α ω y) ∧ w ∈ range (fun n : ℕ => q n) ∧ w ∉ boxK 1 x

/-- Statement of `exists_mem_G_neg_beta_inter_backwardRay` (`Obligations/Telescoping.lean`). -/
abbrev Stmt.F312 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {α β : Slope} (_ : IsRationalBin μ Q J α β) {H₀ : ℝ} (_ : 1 ≤ H₀) {B : Vertex → Set Config}
    (_ : IsBinEventFamily C J H₀ (J.openBin μ α β) B),
    ∀ᵐ ω ∂P, ∀ x ∈ horizLattice H₀, ω ∈ B x → ∀ y : Vertex, IsFirstReturn H₀ B x ω y →
      ∀ q ∈ Qbi₀ ω x (J.openBin μ α β),
        ∃ w : Vertex, w ∈ range (C.G (-β) ω y) ∧ w ∈ range (fun n : ℕ => q (-(n : ℤ))) ∧ w ∉ boxK 1 x

/-- Statement of `crossingSum_eq_triExcess_add_bDefect` (`Obligations/Telescoping.lean`). -/
abbrev Stmt.F313 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {C : Canon} (_ : IsCanon P C) {α β : Slope} (_ : α ∈ slopeSet P)
    (_ : -β ∈ slopeSet P),
    ∀ᵐ ω ∂P, ∀ (x y : Vertex) (q : ℤ → Vertex), q 0 = x → IsBigeodesic ω q →
      ∀ wp wm : Vertex, wp ∈ range (C.G α ω y) → wp ∈ range (fun n : ℕ => q n) →
        wm ∈ range (C.G (-β) ω y) → wm ∈ range (fun n : ℕ => q (-(n : ℤ))) →
        crossingSum C α β ω x y =
            triExcess ω y wm wp + bDefect ω (C.B α ω) x wp + bDefect ω (C.B (-β) ω) x wm ∧
          0 ≤ triExcess ω y wm wp ∧ 0 ≤ bDefect ω (C.B α ω) x wp ∧ 0 ≤ bDefect ω (C.B (-β) ω) x wm

/-- Statement of `isCrossingExcess_nonneg_and_eq` (`Obligations/Telescoping.lean`). -/
abbrev Stmt.F314 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {α β : Slope} (_ : IsRationalBin μ Q J α β) {H₀ : ℝ} (_ : 1 ≤ H₀) {B : Vertex → Set Config}
    (_ : IsBinEventFamily C J H₀ (J.openBin μ α β) B),
    ∀ᵐ ω ∂P, ∀ x ∈ horizLattice H₀, ∀ v : ℝ, IsCrossingExcess H₀ C α β B x ω v →
      0 ≤ v ∧ (ω ∈ B x → ∀ y : Vertex, IsFirstReturn H₀ B x ω y →
        ∀ q ∈ Qbi₀ ω x (J.openBin μ α β), ∀ wp wm : Vertex,
          wp ∈ range (C.G α ω y) → wp ∈ range (fun n : ℕ => q n) →
          wm ∈ range (C.G (-β) ω y) → wm ∈ range (fun n : ℕ => q (-(n : ℤ))) →
          v = triExcess ω y wm wp + bDefect ω (C.B α ω) x wp + bDefect ω (C.B (-β) ω) x wm)

/-- Statement of `exists_measurable_isCrossingExcess` (`Obligations/Telescoping.lean`). -/
abbrev Stmt.F315 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {α β : Slope} (_ : IsRationalBin μ Q J α β) {H₀ : ℝ} (_ : 1 ≤ H₀) {B : Vertex → Set Config}
    (_ : IsBinEventFamily C J H₀ (J.openBin μ α β) B),
    ∃ X₀ : Config → ℝ, Measurable X₀ ∧ ∀ᵐ ω ∂P, IsCrossingExcess H₀ C α β B 0 ω (X₀ ω)

/-- Statement of `isCrossingExcess_latticeShift_iff` (`Obligations/Telescoping.lean`). -/
abbrev Stmt.F316 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {α β : Slope} (_ : IsRationalBin μ Q J α β) {H₀ : ℝ} (_ : 1 ≤ H₀) {B : Vertex → Set Config}
    (_ : IsBinEventFamily C J H₀ (J.openBin μ α β) B),
    ∀ᵐ ω ∂P, ∀ x ∈ horizLattice H₀, ∀ v : ℝ,
      IsCrossingExcess H₀ C α β B 0 (latticeShift x ω) v ↔ IsCrossingExcess H₀ C α β B x ω v

/-- Statement of `sum_min_crossingExcess_le` (`Obligations/Telescoping.lean`). -/
abbrev Stmt.F317 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {α β : Slope} (_ : IsRationalBin μ Q J α β) {H₀ : ℝ} (_ : 1 ≤ H₀) {B : Vertex → Set Config}
    (_ : IsBinEventFamily C J H₀ (J.openBin μ α β) B) {X₀ : Config → ℝ}
    (_ : ∀ᵐ ω ∂P, IsCrossingExcess H₀ C α β B 0 ω (X₀ ω)),
    ∀ᵐ ω ∂P, ∀ (M : ℝ) (N : ℕ), 0 < M →
      ((∀ k < N, ω ∉ B (((ell H₀ : ℤ) * k, 0) : Vertex)) →
        ∑ k ∈ Finset.range N, min (X₀ (latticeShift (((ell H₀ : ℤ) * k, 0) : Vertex) ω)) M = 0) ∧
      ∀ k₁ k₂ : ℕ, k₁ < N → k₂ < N → ω ∈ B (((ell H₀ : ℤ) * k₁, 0) : Vertex) →
        ω ∈ B (((ell H₀ : ℤ) * k₂, 0) : Vertex) →
        (∀ k < N, ω ∈ B (((ell H₀ : ℤ) * k, 0) : Vertex) → k₁ ≤ k ∧ k ≤ k₂) →
        ∑ k ∈ Finset.range N, min (X₀ (latticeShift (((ell H₀ : ℤ) * k, 0) : Vertex) ω)) M ≤
          M + crossingSum C α β ω (((ell H₀ : ℤ) * k₁, 0) : Vertex) (((ell H₀ : ℤ) * k₂, 0) : Vertex)

/-- Statement of `crossingSum_sub_linear_le` (`Obligations/Telescoping.lean`). -/
abbrev Stmt.F318 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {α β : Slope} (_ : IsRationalBin μ Q J α β) {H₀ : ℝ} (_ : 1 ≤ H₀),
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ < N →
      |crossingSum C α β ω (((ell H₀ : ℤ) * k₁, 0) : Vertex) (((ell H₀ : ℤ) * k₂, 0) : Vertex) -
          (ell H₀ : ℝ) * (Chart.r β - Chart.r α) * ((k₂ : ℝ) - k₁)| ≤ ε * N

/-- Statement of `condExp_min_crossingExcess_le` (`Obligations/Telescoping.lean`). -/
abbrev Stmt.F319 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {α β : Slope} (_ : IsRationalBin μ Q J α β) {H₀ : ℝ} (_ : 1 ≤ H₀) {B : Vertex → Set Config}
    (_ : IsBinEventFamily C J H₀ (J.openBin μ α β) B) {X₀ : Config → ℝ} (_ : Measurable X₀)
    (_ : ∀ᵐ ω ∂P, IsCrossingExcess H₀ C α β B 0 ω (X₀ ω)) {M : ℝ} (_ : 0 < M),
    P[fun ω => min (X₀ ω) M | MeasurableSpace.invariants (latticeShift (((ell H₀ : ℤ), 0) : Vertex))]
      ≤ᵐ[P] fun _ => (ell H₀ : ℝ) * (Chart.r β - Chart.r α)

/-- Statement of `integral_crossingExcess_le` (`Obligations/Telescoping.lean`). -/
abbrev Stmt.F320 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {α β : Slope} (_ : IsRationalBin μ Q J α β) {H₀ : ℝ} (_ : 1 ≤ H₀) {B : Vertex → Set Config}
    (_ : IsBinEventFamily C J H₀ (J.openBin μ α β) B) {X₀ : Config → ℝ} (_ : Measurable X₀)
    (_ : ∀ᵐ ω ∂P, IsCrossingExcess H₀ C α β B 0 ω (X₀ ω)),
    Integrable X₀ P ∧ ∫ ω, X₀ ω ∂P ≤ (ell H₀ : ℝ) * (Chart.r β - Chart.r α)

/-- Statement of `telescoping_bound` (`Obligations/Telescoping.lean`). -/
abbrev Stmt.F321 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {α β : Slope} (_ : IsRationalBin μ Q J α β) {H₀ : ℝ} (_ : 1 ≤ H₀) {B : Vertex → Set Config}
    (_ : IsBinEventFamily C J H₀ (J.openBin μ α β) B),
    (∀ᵐ ω ∂P, ∀ x ∈ horizLattice H₀, ω ∈ B x →
      ∃ y : Vertex, IsFirstReturn H₀ B x ω y ∧ ∀ q ∈ Qbi₀ ω x (J.openBin μ α β),
        (∃ wp : Vertex, wp ∈ range (C.G α ω y) ∧ wp ∈ range (fun n : ℕ => q n) ∧ wp ∉ boxK 1 x) ∧
        ∃ wm : Vertex, wm ∈ range (C.G (-β) ω y) ∧ wm ∈ range (fun n : ℕ => q (-(n : ℤ))) ∧
          wm ∉ boxK 1 x) ∧
    (∀ᵐ ω ∂P, ∀ x ∈ horizLattice H₀, ∀ v : ℝ, IsCrossingExcess H₀ C α β B x ω v →
      0 ≤ v ∧ (ω ∈ B x → ∀ y : Vertex, IsFirstReturn H₀ B x ω y →
        ∀ q ∈ Qbi₀ ω x (J.openBin μ α β), ∀ wp wm : Vertex,
          wp ∈ range (C.G α ω y) → wp ∈ range (fun n : ℕ => q n) →
          wm ∈ range (C.G (-β) ω y) → wm ∈ range (fun n : ℕ => q (-(n : ℤ))) →
          v = triExcess ω y wm wp + bDefect ω (C.B α ω) x wp + bDefect ω (C.B (-β) ω) x wm)) ∧
    ∃ X₀ : Config → ℝ, Measurable X₀ ∧ (∀ᵐ ω ∂P, IsCrossingExcess H₀ C α β B 0 ω (X₀ ω)) ∧
      Integrable X₀ P ∧ ∫ ω, X₀ ω ∂P ≤ (ell H₀ : ℝ) * (Chart.r β - Chart.r α)

end AhlbergHoffman.A2.PartF
