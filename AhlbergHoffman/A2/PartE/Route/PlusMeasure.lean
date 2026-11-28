/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Route.CrossMeasure
public import AhlbergHoffman.A2.PartE.Route.CrossFlux
public import AhlbergHoffman.A2.PartE.Route.CrossVelocity
public import AhlbergHoffman.A2.PartE.Route.CrossMeasurable

/-!
# `P_+` is a probability measure preserved and inverted by `S`

Write `M = crossMeasure P D Ω`, `S = crossStep D`, `S⁻¹ = crossBack D` and `Σ_cross^+ = plusSet D Ω u`. The
velocity `V` of the crossing sequence has `∫ V dM = ∫ z_1 dM = |b - a| u` (the flux identity), so
`∫ (V · u) dM = |b - a| |u|² > 0` and `{V · u > 0}` has positive measure. Almost surely `Σ_cross^+` is the set
`{V · u > 0}` (a velocity is unique), and `V ∘ S = V` (almost surely), so `Σ_cross^+` is invariant modulo `M`
under `S` and `S⁻¹` (both preserve `M`, and they invert each other almost surely). A measure
preserving map of a finite measure restricts, after normalization, to a measure preserving map of an
almost surely invariant set of positive measure (`plusMeasure_cond_measurePreserving`).
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-- A measure preserving map preserves the normalized restriction to a measurable set that it leaves invariant
modulo the measure. -/
theorem plusMeasure_cond_measurePreserving {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α}
    (hT : MeasurePreserving T μ μ) {A : Set α} (hA : MeasurableSet A) (hinv : T ⁻¹' A =ᵐ[μ] A) :
    MeasurePreserving T μ[|A] μ[|A] := by
  have h := hT.restrict_preimage hA
  rw [Measure.restrict_congr_set hinv] at h
  refine ⟨hT.measurable, ?_⟩
  rw [ProbabilityTheory.cond, Measure.map_smul _ h.aemeasurable, h.map_eq]

/-- The limit of a sequence is unique: the velocity of the crossing sequence of a state is unique. -/
theorem plusMeasure_hasCrossVelocity_unique {D : VarData} {ξ : CrossState D} {v w : Plane}
    (hv : HasCrossVelocity D ξ v) (hw : HasCrossVelocity D ξ w) : v = w :=
  tendsto_nhds_unique hv.1 hw.1

/-- The direction `u_J` is nonzero (indeed a unit vector, `u = p/|p|` with `μ p = 1`). -/
theorem plusMeasure_gapDirection_ne_zero {μ : PlaneNorm} {a b : Plane →L[ℝ] ℝ} {u : Plane}
    (hu : IsGapDirection μ a b u) : u ≠ 0 := by
  obtain ⟨p, hp1, -, rfl⟩ := hu
  have hp : p ≠ 0 := by
    rintro rfl
    rw [map_zero] at hp1
    exact zero_ne_one hp1
  exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hp)) hp

/-- `M(Σ_cross^+) > 0`, and `Σ_cross^+` is `S`- and `S⁻¹`-invariant (`M`-almost surely). -/
theorem plusSet_measure_pos_invariant_route (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    0 < crossMeasure P D Ω (plusSet D Ω u) ∧
      ∀ᵐ ξ ∂(crossMeasure P D Ω),
        (crossStep D ξ ∈ plusSet D Ω u ↔ ξ ∈ plusSet D Ω u) ∧
          (crossBack D ξ ∈ plusSet D Ω u ↔ ξ ∈ plusSet D Ω u) := by
  obtain ⟨hfin, hS, hR, hinv⟩ := crossMeasure_finite_measurePreserving_route P hP hD hΩ
  obtain ⟨V, hVm, hVint, hVvel, hVS, hVflux⟩ := exists_crossVelocity_route P hP hD hΩ
  obtain ⟨hzint, hzval⟩ := integral_zPos_crossMeasure_route P hP hab hGa hGb hD hΩ hμ hu
  obtain ⟨hcrossMeas, hAmeas, -⟩ := measurableSet_crossSet_plusSet_route hD hΩ u
  have hcross : ∀ᵐ ξ ∂(crossMeasure P D Ω), ξ ∈ crossSet D Ω :=
    ae_restrict_mem hcrossMeas
  -- almost surely `Σ_cross^+ = {V · u > 0}`
  have hmem : ∀ᵐ ξ ∂(crossMeasure P D Ω), (ξ ∈ plusSet D Ω u ↔ 0 < inner ℝ (V ξ) u) := by
    filter_upwards [hcross, hVvel] with ξ hξ hv
    constructor
    · rintro ⟨-, w, hw, hpos⟩
      rwa [plusMeasure_hasCrossVelocity_unique hv hw]
    · exact fun h => ⟨hξ, V ξ, hv, h⟩
  refine ⟨?_, ?_⟩
  · -- positivity
    have hu0 : u ≠ 0 := plusMeasure_gapDirection_ne_zero hu
    have hba : b - a ≠ 0 := sub_ne_zero.2 hab.2.2.1.symm
    have hint : ∫ ξ, inner ℝ u (V ξ) ∂(crossMeasure P D Ω) = ‖b - a‖ * ‖u‖ ^ 2 := by
      rw [integral_inner hVint u, hVflux, hzval, inner_smul_right, real_inner_self_eq_norm_sq]
    have hpos : 0 < ‖b - a‖ * ‖u‖ ^ 2 :=
      mul_pos (norm_pos_iff.2 hba) (pow_pos (norm_pos_iff.2 hu0) 2)
    by_contra hzero
    have hz : crossMeasure P D Ω (plusSet D Ω u) = 0 := by
      by_contra h
      exact hzero (pos_iff_ne_zero.2 h)
    have hae : ∀ᵐ ξ ∂(crossMeasure P D Ω), ξ ∉ plusSet D Ω u := by
      rw [ae_iff]
      simpa using hz
    have hnonpos : ∫ ξ, inner ℝ u (V ξ) ∂(crossMeasure P D Ω) ≤ 0 := by
      refine integral_nonpos_of_ae ?_
      filter_upwards [hae, hmem] with ξ h1 h2
      rw [real_inner_comm]
      by_contra h3
      exact h1 (h2.2 (not_le.1 h3))
    linarith
  · -- invariance
    have hSv := hS.quasiMeasurePreserving.ae hVvel
    have hSmem := hS.quasiMeasurePreserving.ae hmem
    have hRmem := hR.quasiMeasurePreserving.ae hmem
    have hRS := hR.quasiMeasurePreserving.ae hVS
    filter_upwards [hmem, hSmem, hRmem, hVS, hRS, hinv] with ξ h0 h1 h2 h3 h4 h5
    have hV1 : V (crossStep D ξ) = V ξ := h3
    have hV2 : V (crossBack D ξ) = V ξ := by
      have : V (crossStep D (crossBack D ξ)) = V (crossBack D ξ) := h4
      rw [h5.2] at this
      exact this.symm
    refine ⟨?_, ?_⟩
    · rw [h1, hV1, h0]
    · rw [h2, hV2, h0]

/-- `P_+ = M(· | Σ_cross^+)` is a probability measure. -/
theorem isProbabilityMeasure_plusMeasure_route (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    IsProbabilityMeasure (plusMeasure P D Ω u) := by
  obtain ⟨hfin, -, -, -⟩ := crossMeasure_finite_measurePreserving_route P hP hD hΩ
  have hpos := (plusSet_measure_pos_invariant_route P hP hab hGa hGb hD hΩ hμ hu).1
  exact cond_isProbabilityMeasure_of_finite hpos.ne' (measure_ne_top _ _)

/-- `S` and `S⁻¹` preserve `P_+`. -/
theorem measurePreserving_crossStep_plus_route (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    MeasurePreserving (crossStep D) (plusMeasure P D Ω u) (plusMeasure P D Ω u) ∧
      MeasurePreserving (crossBack D) (plusMeasure P D Ω u) (plusMeasure P D Ω u) := by
  obtain ⟨-, hS, hR, -⟩ := crossMeasure_finite_measurePreserving_route P hP hD hΩ
  obtain ⟨-, hAinv⟩ := plusSet_measure_pos_invariant_route P hP hab hGa hGb hD hΩ hμ hu
  have hA : MeasurableSet (plusSet D Ω u) := (measurableSet_crossSet_plusSet_route hD hΩ u).2.1
  refine ⟨plusMeasure_cond_measurePreserving hS hA ?_,
    plusMeasure_cond_measurePreserving hR hA ?_⟩
  · refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [hAinv] with ξ h
    exact h.1
  · refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [hAinv] with ξ h
    exact h.2

/-- `S⁻¹` inverts
`S`, `P_+`-almost surely on both sides. -/
theorem ae_crossBack_crossStep_plus_route (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {Gm Ga Gb : Config → Vertex → Ray} {D : VarData}
    (hD : IsVarParam P Ga Gb D) {G : ContourField} {Ω : Set Config}
    (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {u : Plane} :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), crossBack D (crossStep D ξ) = ξ ∧ crossStep D (crossBack D ξ) = ξ := by
  obtain ⟨-, -, -, hinv⟩ := crossMeasure_finite_measurePreserving_route P hP hD hΩ
  exact (cond_absolutelyContinuous (μ := crossMeasure P D Ω)).ae_le hinv

end AhlbergHoffman.A2.PartE
