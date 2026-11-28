/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Route.GoodSet
public import AhlbergHoffman.A2.PartE.Route.GoodSetMeasurable
public import AhlbergHoffman.A2.PartE.Route.HitCovariant
public import AhlbergHoffman.A2.PartE.Route.LineCore
public import AhlbergHoffman.A2.PartE.Route.PlusMeasure
public import AhlbergHoffman.A2.PartE.Route.ShortFacts
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW

/-!
# The Borel invariant set `Σ_σ` and the conditional measure `P_σ`

* `sigmaSet_measurable_ae_invariant_route`: `Σ_σ = Σ_good^+ ∩ {Λ_*^σ ≠ ∅}` is Borel, since
  `{Λ_*^σ ≠ ∅} = ⋃_v ⋃_{N₀ ≥ 1} ⋂_{N ≥ N₀} {v ∈ V(g_{-N}^σ)}`; and it is `S^{±1}`-invariant `P_+`-almost surely,
  since `S^{±1} χ ∈ Σ_good^+` almost surely (measure preservation) and `Λ_*^σ(S^{±1} χ) = Λ_*^σ(χ) - z_{±1}(χ)`
  (covariance of the hit set).
* `sigmaMeasure_invariant_route`: `P_σ = P_+(· | Σ_σ)` is a probability measure carried by `Σ_σ`,
  preserved by `S^{±1}` (the normalized restriction of a measure preserving map to an invariant set), inverted by
  `S⁻¹`, and `π_Ω # P_σ ≪ P`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-- `{χ : Λ_*^σ(χ) ≠ ∅}` is Borel: it is `⋃_v ⋃_{N₀ ≥ 1} ⋂_{N ≥ N₀} {v ∈ V(g_{-N}^σ(χ))}`. -/
private theorem sigmaMeasure_measurableSet_hitSet_nonempty (P : Measure Config) {Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) (σ : Bool) :
    MeasurableSet {ξ : CrossState D | (hitSet D G ξ σ).Nonempty} := by
  have h : {ξ : CrossState D | (hitSet D G ξ σ).Nonempty} =
      ⋃ v : Vertex, ⋃ N₀ : ℕ, ⋃ (_ : 1 ≤ N₀), ⋂ N : ℕ, ⋂ (_ : N₀ ≤ N),
        {ξ : CrossState D | v ∈ range (sideRay D G ξ σ (-(N : ℤ)))} := by
    ext ξ
    simp only [mem_ofPred_eq, Set.Nonempty, mem_hitSet, mem_iUnion, mem_iInter, exists_prop]
  rw [h]
  exact MeasurableSet.iUnion fun v => MeasurableSet.iUnion fun N₀ => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun N => MeasurableSet.iInter fun _ =>
      measurableSet_mem_range_sideRay_route P hD hG σ v (-(N : ℤ))

private theorem sigmaMeasure_crossIter_one (D : VarData) (ξ : CrossState D) :
    crossIter D 1 ξ = crossStep D ξ := by
  rw [crossIter_of_nonneg (by norm_num)]
  rfl

private theorem sigmaMeasure_crossIter_neg_one (D : VarData) (ξ : CrossState D) :
    crossIter D (-1) ξ = crossBack D ξ := by
  rw [crossIter_of_neg (by norm_num)]
  rfl

/-- `Σ_σ` is Borel,
and `P_+`-almost surely `χ ∈ Σ_σ ↔ S χ ∈ Σ_σ` and `χ ∈ Σ_σ ↔ S⁻¹ χ ∈ Σ_σ` (`sigmaSet_measurable_ae_invariant`). -/
theorem sigmaSet_measurable_ae_invariant_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool) :
    MeasurableSet (sigmaSet D G Gm Ga Gb Ω u σ) ∧
      ∀ᵐ ξ ∂(plusMeasure P D Ω u), (crossStep D ξ ∈ sigmaSet D G Gm Ga Gb Ω u σ ↔ ξ ∈ sigmaSet D G Gm Ga Gb Ω u σ) ∧
        (crossBack D ξ ∈ sigmaSet D G Gm Ga Gb Ω u σ ↔ ξ ∈ sigmaSet D G Gm Ga Gb Ω u σ) := by
  refine ⟨(measurableSet_goodSet_route P hGm hGa hGb hD hG hΩ hu).inter
    (sigmaMeasure_measurableSet_hitSet_nonempty P hD hG σ), ?_⟩
  obtain ⟨hS, hR⟩ := measurePreserving_crossStep_plus_route P hP hab hGa hGb hD hΩ hμ hu
  have hgood := ae_mem_goodSet_route P hP hab hGm hGa hGb hD hG hΩ hμ hu
  filter_upwards [hgood, hS.quasiMeasurePreserving.ae hgood, hR.quasiMeasurePreserving.ae hgood,
    hitSet_crossIter_route P hP hD hΩ u σ] with ξ h0 h1 h2 h3
  have h3a := h3 1
  have h3b := h3 (-1)
  rw [sigmaMeasure_crossIter_one] at h3a
  rw [sigmaMeasure_crossIter_neg_one] at h3b
  refine ⟨?_, ?_⟩
  · change (crossStep D ξ ∈ goodSet D G Gm Ga Gb Ω u ∧ (hitSet D G (crossStep D ξ) σ).Nonempty) ↔
      (ξ ∈ goodSet D G Gm Ga Gb Ω u ∧ (hitSet D G ξ σ).Nonempty)
    rw [h3a, Set.image_nonempty]
    exact ⟨fun h => ⟨h0, h.2⟩, fun h => ⟨h1, h.2⟩⟩
  · change (crossBack D ξ ∈ goodSet D G Gm Ga Gb Ω u ∧ (hitSet D G (crossBack D ξ) σ).Nonempty) ↔
      (ξ ∈ goodSet D G Gm Ga Gb Ω u ∧ (hitSet D G ξ σ).Nonempty)
    rw [h3b, Set.image_nonempty]
    exact ⟨fun h => ⟨h0, h.2⟩, fun h => ⟨h2, h.2⟩⟩

/-- **The conditional measure** (`sigmaMeasure_invariant`): if
`P_+(Σ_σ) > 0` then `P_σ = P_+(· | Σ_σ)` is a probability measure carried by `Σ_σ`, `S` and `S⁻¹` preserve it,
`S⁻¹` inverts `S` `P_σ`-almost surely, and `π_Ω # P_σ ≪ P`. -/
theorem sigmaMeasure_invariant_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ)) :
    IsProbabilityMeasure (sigmaMeasure D G P Gm Ga Gb Ω u σ) ∧ sigmaMeasure D G P Gm Ga Gb Ω u σ (sigmaSet D G Gm Ga Gb Ω u σ)ᶜ = 0 ∧
      MeasurePreserving (crossStep D) (sigmaMeasure D G P Gm Ga Gb Ω u σ) (sigmaMeasure D G P Gm Ga Gb Ω u σ) ∧
      MeasurePreserving (crossBack D) (sigmaMeasure D G P Gm Ga Gb Ω u σ) (sigmaMeasure D G P Gm Ga Gb Ω u σ) ∧
      (∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), crossBack D (crossStep D ξ) = ξ ∧ crossStep D (crossBack D ξ) = ξ) ∧
      (sigmaMeasure D G P Gm Ga Gb Ω u σ).map (fun ξ : CrossState D => ξ.ω) ≪ P := by
  obtain ⟨hmeas, hinv⟩ := sigmaSet_measurable_ae_invariant_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ
  obtain ⟨hS, hR⟩ := measurePreserving_crossStep_plus_route P hP hab hGa hGb hD hΩ hμ hu
  have := isProbabilityMeasure_plusMeasure_route P hP hab hGa hGb hD hΩ hμ hu
  have hac : sigmaMeasure D G P Gm Ga Gb Ω u σ ≪ plusMeasure P D Ω u :=
    ProbabilityTheory.cond_absolutelyContinuous
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ProbabilityTheory.cond_isProbabilityMeasure hpos.ne'
  · change (plusMeasure P D Ω u)[|sigmaSet D G Gm Ga Gb Ω u σ] (sigmaSet D G Gm Ga Gb Ω u σ)ᶜ = 0
    rw [ProbabilityTheory.cond_apply hmeas, Set.inter_compl_self, measure_empty, mul_zero]
  · refine plusMeasure_cond_measurePreserving hS hmeas ?_
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [hinv] with ξ h
    exact h.1
  · refine plusMeasure_cond_measurePreserving hR hmeas ?_
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [hinv] with ξ h
    exact h.2
  · exact hac.ae_le (ae_crossBack_crossStep_plus_route P hP hD hΩ)
  · exact (hac.map (crossMeas_measurable_ω D)).trans
      (map_env_plusMeasure_ac_of_varParam P hD)

end AhlbergHoffman.A2.PartE
