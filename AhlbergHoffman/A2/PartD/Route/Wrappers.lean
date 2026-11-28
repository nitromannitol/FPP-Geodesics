/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.SlopeRotation
public import AhlbergHoffman.A2.PartD.Route.RayCountTrichotomy
public import AhlbergHoffman.A2.PartD.Route.InvariantEvents
public import AhlbergHoffman.A2.PartD.Infra.Lusin
public import AhlbergHoffman.A2.PartD.Infra.CommonPortmanteau
public import AhlbergHoffman.A2.PartD.Route.RayMeasurability
public import AhlbergHoffman.A2.PartD.Route.EndOrderMeasurable

/-!
# Wrappers for the finite slope sets, the ray dichotomy, the zero–one law, the Portmanteau lemmas and Borel ray-extendibility
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction

namespace AhlbergHoffman.A2.PartD

/-- **A finite slope set has `4m` elements** (`|D| ∈ 4ℕ`): under A2, a finite slope set `D` has
`4m` elements for some `m ≥ 1`: the quarter-turn rotation `r ↦ r ∘ Rot` maps `D` to itself (by the
`D_4`-symmetry) and acts freely on it (`r ∘ Rot ≠ r` and `r ∘ Rot² = -r ≠ r` for the nonzero supporting
functionals `r ∈ D`), and `D` is nonempty. -/
theorem card_slopeSet_of_finite_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (hfin : (slopeSet P).Finite) :
    ∃ m : ℕ, 1 ≤ m ∧ Cardinal.mk (slopeSet P) = ((4 * m : ℕ) : Cardinal) := by
  rcases card_slopeSet_cases_of_countable P hP hfin.countable with h | h
  · exact h
  · have := hfin.to_subtype
    have h2 : Cardinal.mk (slopeSet P) < Cardinal.aleph0 := Cardinal.mk_lt_aleph0
    rw [h] at h2; exact absurd h2 (lt_irrefl _)

/-- **The Cantor–Bendixson dichotomy for rays**: for every configuration and
root, the rays from the root are at most countably many or of the cardinality of the continuum (`ℛ_x(ω)` is
a compact subset of the Polish space of paths, and has at most `2^ℵ₀` elements). -/
theorem card_rays_le_aleph0_or_eq_continuum_proof (ω : Config) (x : ℤ × ℤ) :
    Cardinal.mk (rays ω x) ≤ Cardinal.aleph0 ∨ Cardinal.mk (rays ω x) = Cardinal.continuum := by
  rcases rays_finite_or_card_eq_aleph0_or_continuum ω x with h | h | h
  · exact Or.inl (Cardinal.le_aleph0_iff_set_countable.mpr h.countable)
  · exact Or.inl h.le
  · exact Or.inr h

/-- **Zero–one law for a null-measurable invariant event**: under A2,
a null-measurable event that is invariant up to null sets under every lattice shift has probability `0` or
`1` (a Borel version `B` and the strictly invariant `B^* = ⋂_z θ_z^{-1} B`, full-group ergodicity). -/
theorem measure_eq_zero_or_one_of_ae_invariant_proof (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {A : Set Config} (hA : NullMeasurableSet A P)
    (hinv : ∀ z : ℤ × ℤ, latticeShift z ⁻¹' A =ᵐ[P] A) : P A = 0 ∨ P A = 1 := by
  exact measure_eq_zero_or_one_of_nullMeasurableSet hP.ergodic hA hinv

/-- **Lusin's theorem**: a Borel map `ξ` from a Polish space
with a finite Borel measure `μ` to a Polish space is continuous on a compact set of complement measure
`< ε`, for every `ε > 0`. -/
theorem exists_isCompact_continuousOn_proof {Ω Z : Type*} [TopologicalSpace Ω] [PolishSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] (μ : Measure Ω) [IsFiniteMeasure μ] {ξ : Ω → Z} (hξ : Measurable ξ) {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∃ K : Set Ω, IsCompact K ∧ μ Kᶜ < ε ∧ ContinuousOn ξ K := by
  exact lusin_exists_isCompact_continuousOn μ hξ hε

/-- **Portmanteau with a common marginal, closed sets**: let `Ω, Y, Z` be Polish, `P` a
probability measure on `Ω`, and `ν_m ⇒ ν` weakly on `Ω × Y` with `Ω`-marginals converging setwise to `P`
(`(π_Ω # ν_m)(B) → P(B)` for every Borel `B`; this implies `π_Ω # ν = P`). Then for every Borel `ξ : Ω → Z` and
closed `F ⊆ Z × Y`,
`ν{(ω, y) : (ξ(ω), y) ∈ F} ≥ limsup_m ν_m{(ω, y) : (ξ(ω), y) ∈ F}` (Lusin's theorem and the Portmanteau
theorem on the closed set `Ξ_ε^{-1}(F) ⊆ K_ε × Y`). -/
theorem limsup_measure_le_of_common_marginal_proof {Ω Y Z : Type*} [TopologicalSpace Ω] [PolishSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : ℕ → ProbabilityMeasure (Ω × Y))
    (ν' : ProbabilityMeasure (Ω × Y)) (hν : Tendsto ν atTop (𝓝 ν'))
    (hmarg : ∀ B : Set Ω, MeasurableSet B →
      Tendsto (fun m => (ν m : Measure (Ω × Y)) (Prod.fst ⁻¹' B)) atTop (𝓝 (P B)))
    {ξ : Ω → Z} (hξ : Measurable ξ) {F : Set (Z × Y)} (hF : IsClosed F) :
    limsup (fun m => (ν m : Measure (Ω × Y)) {p | (ξ p.1, p.2) ∈ F}) atTop ≤
      (ν' : Measure (Ω × Y)) {p | (ξ p.1, p.2) ∈ F} := by
  exact commonMarginal_limsup_measure_le P hν hmarg (lusin_exists_isClosed_continuousOn P hξ) hF

/-- **Portmanteau with a common marginal, open sets**: under the hypotheses of the closed-set statement, for every
open `O ⊆ Z × Y`, `ν{(ω, y) : (ξ(ω), y) ∈ O} ≤ liminf_m ν_m{(ω, y) : (ξ(ω), y) ∈ O}` (the closed-set statement for the closed
complement). -/
theorem measure_le_liminf_of_common_marginal_proof {Ω Y Z : Type*} [TopologicalSpace Ω] [PolishSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : ℕ → ProbabilityMeasure (Ω × Y))
    (ν' : ProbabilityMeasure (Ω × Y)) (hν : Tendsto ν atTop (𝓝 ν'))
    (hmarg : ∀ B : Set Ω, MeasurableSet B →
      Tendsto (fun m => (ν m : Measure (Ω × Y)) (Prod.fst ⁻¹' B)) atTop (𝓝 (P B)))
    {ξ : Ω → Z} (hξ : Measurable ξ) {O : Set (Z × Y)} (hO : IsOpen O) :
    (ν' : Measure (Ω × Y)) {p | (ξ p.1, p.2) ∈ O} ≤
      liminf (fun m => (ν m : Measure (Ω × Y)) {p | (ξ p.1, p.2) ∈ O}) atTop := by
  exact commonMarginal_le_liminf_measure P hν hmarg (lusin_exists_isClosed_continuousOn P hξ) hO

/-- **Tietze convergence**: under the hypotheses of the closed-set statement, for every bounded continuous
`Φ : Z × Y → ℝ`, `∫ Φ(ξ(ω), y) dν_m → ∫ Φ(ξ(ω), y) dν` (Lusin's compact
`K_ε`, a Tietze extension of `Φ ∘ Ξ_ε` from the closed `K_ε × Y` into `[-M, M]`, and weak convergence). -/
theorem tendsto_integral_of_common_marginal_proof {Ω Y Z : Type*} [TopologicalSpace Ω] [PolishSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : ℕ → ProbabilityMeasure (Ω × Y))
    (ν' : ProbabilityMeasure (Ω × Y)) (hν : Tendsto ν atTop (𝓝 ν'))
    (hmarg : ∀ B : Set Ω, MeasurableSet B →
      Tendsto (fun m => (ν m : Measure (Ω × Y)) (Prod.fst ⁻¹' B)) atTop (𝓝 (P B)))
    {ξ : Ω → Z} (hξ : Measurable ξ) (Φ : BoundedContinuousFunction (Z × Y) ℝ) :
    Tendsto (fun m => ∫ p, Φ (ξ p.1, p.2) ∂(ν m : Measure (Ω × Y))) atTop
      (𝓝 (∫ p, Φ (ξ p.1, p.2) ∂(ν' : Measure (Ω × Y)))) := by
  exact commonMarginal_tendsto_integral P hν hmarg hξ (lusin_exists_isClosed_continuousOn P hξ) Φ

/-- **Ray-extendibility is Borel**: for every root `v` and finite path
`P` from `v`, the event `Cyl_v(P) ≠ ∅` is Borel (by compactness, `P` extends to a ray iff it extends to finite
paths of every length all of whose segments are geodesics). -/
theorem measurableSet_cyl_nonempty_proof (v : ℤ × ℤ) (P : List (ℤ × ℤ)) :
    MeasurableSet {ω : Config | (cyl ω v P).Nonempty} := by
  exact measurableSet_setOf_exists_ray_prefix v P

/-- **The cross-root end order is Borel**: for a Borel cut ray
`E(ω) = Gm ω 0`, the relation `end(g) ⪯ end(g')` of the cut order is a Borel set of triples `(ω, g, g')`
(coalescence and the last-visit exit order involve countably many coordinates). -/
theorem measurableSet_endsLE_proof {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGm : ∀ x k, Measurable fun ω => Gm ω x k) :
    MeasurableSet {p : Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) | EndsLE (Gm p.1 0) p.2.1 p.2.2} := by
  exact measurableSet_draft_endsLE hGm

end AhlbergHoffman.A2.PartD
