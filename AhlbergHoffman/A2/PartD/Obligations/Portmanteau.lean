/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.Wrappers

/-!
# Lusin's theorem and the common-marginal Portmanteau lemma

Mathlib has the Portmanteau theorem but not Lusin's theorem in this form.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.PartD

/-- **Lusin's theorem**: a Borel map `ξ` from a Polish space
with a finite Borel measure `μ` to a Polish space is continuous on a compact set of complement measure
`< ε`, for every `ε > 0`. -/
theorem exists_isCompact_continuousOn {Ω Z : Type*} [TopologicalSpace Ω] [PolishSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] (μ : Measure Ω) [IsFiniteMeasure μ] {ξ : Ω → Z} (hξ : Measurable ξ) {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∃ K : Set Ω, IsCompact K ∧ μ Kᶜ < ε ∧ ContinuousOn ξ K := by
  exact exists_isCompact_continuousOn_proof μ hξ hε

/-- **Portmanteau with a common marginal, closed sets**: let `Ω, Y, Z` be Polish, `P` a
probability measure on `Ω`, and `ν_m ⇒ ν` weakly on `Ω × Y` with `Ω`-marginals converging setwise to `P`
(`(π_Ω # ν_m)(B) → P(B)` for every Borel `B`; this implies `π_Ω # ν = P`). Then for every Borel `ξ : Ω → Z` and
closed `F ⊆ Z × Y`,
`ν{(ω, y) : (ξ(ω), y) ∈ F} ≥ limsup_m ν_m{(ω, y) : (ξ(ω), y) ∈ F}` (Lusin's theorem and the Portmanteau
theorem on the closed set `Ξ_ε^{-1}(F) ⊆ K_ε × Y`). -/
theorem limsup_measure_le_of_common_marginal {Ω Y Z : Type*} [TopologicalSpace Ω] [PolishSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : ℕ → ProbabilityMeasure (Ω × Y))
    (ν' : ProbabilityMeasure (Ω × Y)) (hν : Tendsto ν atTop (𝓝 ν'))
    (hmarg : ∀ B : Set Ω, MeasurableSet B →
      Tendsto (fun m => (ν m : Measure (Ω × Y)) (Prod.fst ⁻¹' B)) atTop (𝓝 (P B)))
    {ξ : Ω → Z} (hξ : Measurable ξ) {F : Set (Z × Y)} (hF : IsClosed F) :
    limsup (fun m => (ν m : Measure (Ω × Y)) {p | (ξ p.1, p.2) ∈ F}) atTop ≤
      (ν' : Measure (Ω × Y)) {p | (ξ p.1, p.2) ∈ F} := by
  exact limsup_measure_le_of_common_marginal_proof P ν ν' hν hmarg hξ hF

/-- **Portmanteau with a common marginal, open sets**: under the hypotheses of the closed-set statement, for every
open `O ⊆ Z × Y`, `ν{(ω, y) : (ξ(ω), y) ∈ O} ≤ liminf_m ν_m{(ω, y) : (ξ(ω), y) ∈ O}` (the closed-set statement for the closed
complement). -/
theorem measure_le_liminf_of_common_marginal {Ω Y Z : Type*} [TopologicalSpace Ω] [PolishSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : ℕ → ProbabilityMeasure (Ω × Y))
    (ν' : ProbabilityMeasure (Ω × Y)) (hν : Tendsto ν atTop (𝓝 ν'))
    (hmarg : ∀ B : Set Ω, MeasurableSet B →
      Tendsto (fun m => (ν m : Measure (Ω × Y)) (Prod.fst ⁻¹' B)) atTop (𝓝 (P B)))
    {ξ : Ω → Z} (hξ : Measurable ξ) {O : Set (Z × Y)} (hO : IsOpen O) :
    (ν' : Measure (Ω × Y)) {p | (ξ p.1, p.2) ∈ O} ≤
      liminf (fun m => (ν m : Measure (Ω × Y)) {p | (ξ p.1, p.2) ∈ O}) atTop := by
  exact measure_le_liminf_of_common_marginal_proof P ν ν' hν hmarg hξ hO

/-- **Tietze convergence**: under the hypotheses of the closed-set statement, for every bounded continuous
`Φ : Z × Y → ℝ`, `∫ Φ(ξ(ω), y) dν_m → ∫ Φ(ξ(ω), y) dν` (Lusin's compact
`K_ε`, a Tietze extension of `Φ ∘ Ξ_ε` from the closed `K_ε × Y` into `[-M, M]`, and weak convergence). -/
theorem tendsto_integral_of_common_marginal {Ω Y Z : Type*} [TopologicalSpace Ω] [PolishSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : ℕ → ProbabilityMeasure (Ω × Y))
    (ν' : ProbabilityMeasure (Ω × Y)) (hν : Tendsto ν atTop (𝓝 ν'))
    (hmarg : ∀ B : Set Ω, MeasurableSet B →
      Tendsto (fun m => (ν m : Measure (Ω × Y)) (Prod.fst ⁻¹' B)) atTop (𝓝 (P B)))
    {ξ : Ω → Z} (hξ : Measurable ξ) (Φ : BoundedContinuousFunction (Z × Y) ℝ) :
    Tendsto (fun m => ∫ p, Φ (ξ p.1, p.2) ∂(ν m : Measure (Ω × Y))) atTop
      (𝓝 (∫ p, Φ (ξ p.1, p.2) ∂(ν' : Measure (Ω × Y)))) := by
  exact tendsto_integral_of_common_marginal_proof P ν ν' hν hmarg hξ Φ

end AhlbergHoffman.A2.PartD
