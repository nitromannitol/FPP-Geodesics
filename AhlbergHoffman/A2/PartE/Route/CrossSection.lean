/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Route.AeInverse
public import AhlbergHoffman.A2.PartE.Route.RecordY0
public import AhlbergHoffman.A2.PartE.Route.SigmaMeasure
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW

/-!
# The cross-section `U` and its first-return map

`S = crossStep D` and `S⁻¹ = crossBack D` preserve the probability measure `P_σ` and invert each other only
`P_σ`-almost surely (`sigmaMeasure_invariant_route`), so the first-return theory of `Infra/FirstReturn`, which is
for a measurable equivalence, is applied through the generic layer of `Route/AeInverse`
(`recurrentPart_spec_of_aeInv`, `inducedMap_spec_of_aeInv`).

* `exists_recurrent_crossSection_route`: some `{χ ∈ Σ_σ : ‖y_0(χ)‖₁ ≤ R₀}` has positive `P_σ`-measure
  (they exhaust `Σ_σ`, which carries `P_σ`); for each such `R₀` the cross-section `U` (the two-sided recurrent part
  of the base set, a Borel set by `y_0` Borel and `Σ_σ` Borel) is a null-complement subset of the base set, has
  positive measure, and `P_σ`-almost every point of `U` returns to `U` for infinitely many positive times under
  `S` and under `S⁻¹`.
* `inducedMap_crossSection_measurePreserving_route`: the return time, `S_U`, and `S_U⁻¹` are Borel;
  `S_U` and `S_U⁻¹` preserve `P_σ(· | U)`; `P_σ`-almost surely on `U` the return time is `≥ 1`, `S_U χ ∈ U`,
  `S^j χ ∉ U` for `1 ≤ j < r_U(χ)`, and `S_U⁻¹` inverts `S_U`.
* `inducedMap_recordSet_measurePreserving_route_of_measurableSet` (with the Borel measurability of the
  record set `Ũ` as a hypothesis): the same facts for `Ũ ⊆ U`, together with Kac's bound
  `∫_Ũ r_Ũ dP_σ ≤ 1` and the integrability of `r_Ũ` for `P_σ(· | Ũ)`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

section Inputs

variable (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)

include hP hab hGm hGa hGb hD hG hΩ hμ hu

/-- `{χ ∈ Σ_σ : ‖y_0(χ)‖₁ ≤ R₀}` is Borel: `Σ_σ` is Borel and `y_0` is Borel with values in the countable
set `ℤ²`. -/
private theorem crossSection_measurableSet_baseSet (R₀ : ℕ) :
    MeasurableSet (baseSet D G Gm Ga Gb Ω u σ R₀) := by
  have hSig := (sigmaSet_measurable_ae_invariant_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ).1
  have hy := recordY0_measurable_y0 P hD hG σ
  have h2 : MeasurableSet {ξ : CrossState D |
      (y0 D G σ ξ).1.natAbs + (y0 D G σ ξ).2.natAbs ≤ R₀} :=
    hy (MeasurableSet.of_discrete (s := {v : Vertex | v.1.natAbs + v.2.natAbs ≤ R₀}))
  exact hSig.inter h2

end Inputs

theorem exists_recurrent_crossSection_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ)) :
    (∃ R₀ : ℕ, 0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀)) ∧
      ∀ R₀ : ℕ, 0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀) →
        crossSection D G Gm Ga Gb Ω u σ R₀ ⊆ baseSet D G Gm Ga Gb Ω u σ R₀ ∧
        sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀ \ crossSection D G Gm Ga Gb Ω u σ R₀) = 0 ∧
        0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (crossSection D G Gm Ga Gb Ω u σ R₀) ∧
        ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ →
          (∃ᶠ n : ℕ in atTop, (crossStep D)^[n] ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀) ∧
            ∃ᶠ n : ℕ in atTop, (crossBack D)^[n] ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀  := by
  obtain ⟨hprob, hnull, hS, hR, hinv, -⟩ :=
    sigmaMeasure_invariant_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos
  have := hprob
  have hSig := (sigmaSet_measurable_ae_invariant_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ).1
  refine ⟨?_, fun R₀ hR₀ => ?_⟩
  · by_contra hcon
    have hz : ∀ R₀ : ℕ, sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀) = 0 :=
      fun R₀ => nonpos_iff_eq_zero.1 (not_lt.1 fun h => hcon ⟨R₀, h⟩)
    have hsub : sigmaSet D G Gm Ga Gb Ω u σ ⊆ ⋃ R₀ : ℕ, baseSet D G Gm Ga Gb Ω u σ R₀ := fun ξ hξ =>
      mem_iUnion.2 ⟨(y0 D G σ ξ).1.natAbs + (y0 D G σ ξ).2.natAbs, hξ, le_rfl⟩
    have h0 : sigmaMeasure D G P Gm Ga Gb Ω u σ (sigmaSet D G Gm Ga Gb Ω u σ) = 0 :=
      measure_mono_null hsub (measure_iUnion_null hz)
    have h1 : sigmaMeasure D G P Gm Ga Gb Ω u σ (sigmaSet D G Gm Ga Gb Ω u σ) = 1 :=
      (prob_compl_eq_zero_iff hSig).1 hnull
    exact zero_ne_one (h0.symm.trans h1)
  · have hbase := crossSection_measurableSet_baseSet P hP hab hGm hGa hGb hD hG hΩ hμ hu σ R₀
    obtain ⟨hmeas, hsub, hdiff, hae⟩ := recurrentPart_spec_of_aeInv hS hR hinv hbase
    refine ⟨hsub, hdiff, ?_, hae⟩
    calc 0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀) := hR₀
      _ ≤ sigmaMeasure D G P Gm Ga Gb Ω u σ
          (crossSection D G Gm Ga Gb Ω u σ R₀ ∪
            (baseSet D G Gm Ga Gb Ω u σ R₀ \ crossSection D G Gm Ga Gb Ω u σ R₀)) :=
        measure_mono fun ξ hξ => by
          by_cases h : ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀
          · exact Or.inl h
          · exact Or.inr ⟨hξ, h⟩
      _ ≤ sigmaMeasure D G P Gm Ga Gb Ω u σ (crossSection D G Gm Ga Gb Ω u σ R₀) +
          sigmaMeasure D G P Gm Ga Gb Ω u σ
            (baseSet D G Gm Ga Gb Ω u σ R₀ \ crossSection D G Gm Ga Gb Ω u σ R₀) :=
        measure_union_le _ _
      _ = sigmaMeasure D G P Gm Ga Gb Ω u σ (crossSection D G Gm Ga Gb Ω u σ R₀) := by
        have hd : sigmaMeasure D G P Gm Ga Gb Ω u σ
            (baseSet D G Gm Ga Gb Ω u σ R₀ \ crossSection D G Gm Ga Gb Ω u σ R₀) = 0 := hdiff
        rw [hd, add_zero]

theorem inducedMap_crossSection_measurePreserving_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) :
    Measurable (returnTime (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀)) ∧ Measurable (inducedMap (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀)) ∧
      Measurable (inducedBack (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀)) ∧
      MeasurePreserving (inducedMap (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀)) ((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|crossSection D G Gm Ga Gb Ω u σ R₀]) ((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|crossSection D G Gm Ga Gb Ω u σ R₀]) ∧
      MeasurePreserving (inducedBack (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀)) ((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|crossSection D G Gm Ga Gb Ω u σ R₀]) ((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|crossSection D G Gm Ga Gb Ω u σ R₀]) ∧
      ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ →
        (1 ≤ returnTime (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ ∧ inducedMap (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ ∧
          ∀ j : ℕ, 1 ≤ j → j < returnTime (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ → (crossStep D)^[j] ξ ∉ crossSection D G Gm Ga Gb Ω u σ R₀) ∧
        inducedBack (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) (inducedMap (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ) = ξ ∧
        inducedMap (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀) (inducedBack (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ) = ξ  := by
  obtain ⟨hprob, hnull, hS, hR, hinv, -⟩ :=
    sigmaMeasure_invariant_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos
  have := hprob
  have hbase := crossSection_measurableSet_baseSet P hP hab hGm hGa hGb hD hG hΩ hμ hu σ R₀
  have hmeas : MeasurableSet (crossSection D G Gm Ga Gb Ω u σ R₀) :=
    (recurrentPart_spec_of_aeInv hS hR hinv hbase).1
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -⟩ := inducedMap_spec_of_aeInv hS hR hinv hmeas
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem inducedMap_recordSet_measurePreserving_route_of_measurableSet (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ)
    (hmeas : MeasurableSet (recordSet D G Gm Ga Gb Ω u σ R₀)) :
    MeasurePreserving (inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀)) ((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀]) ((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀]) ∧
      (∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀ →
        (1 ≤ returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ ∧ inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀ ∧
          ∀ j : ℕ, 1 ≤ j → j < returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ → (crossStep D)^[j] ξ ∉ recordSet D G Gm Ga Gb Ω u σ R₀) ∧
        inducedBack (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) (inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ) = ξ ∧
        inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) (inducedBack (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ) = ξ) ∧
      ∫⁻ ξ in recordSet D G Gm Ga Gb Ω u σ R₀, (returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ : ENNReal) ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ) ≤ 1 ∧
      Integrable (fun ξ : CrossState D => (returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ : ℝ)) ((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀])  := by
  obtain ⟨hprob, hnull, hS, hR, hinv, -⟩ :=
    sigmaMeasure_invariant_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos
  have := hprob
  obtain ⟨-, -, -, h4, -, h6, h7, h8⟩ := inducedMap_spec_of_aeInv hS hR hinv hmeas
  exact ⟨h4, h6, h7.trans_eq measure_univ, h8⟩

end AhlbergHoffman.A2.PartE
