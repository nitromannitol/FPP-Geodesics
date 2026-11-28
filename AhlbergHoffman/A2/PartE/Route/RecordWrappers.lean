/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.PartE.Route.ReturnIndexAe
public import AhlbergHoffman.A2.PartE.Route.CrossSection
public import AhlbergHoffman.A2.PartE.Route.StepCocycleMeasurable
public import AhlbergHoffman.A2.PartE.Route.StepCocycle
public import AhlbergHoffman.A2.PartE.Route.StepAsymptotics

/-!
# The one-term wrappers of the return-time layer

Facts for the last step of the gap-emptiness theorem.

* `stepCocycle_add_route`: the cocycle identity of the step cocycle `K_U^{(m)}` along the orbit of
  `S_U`; the lemma `stepCocycle_add_route_of_h172` applied to `returnIndex_crossSection_route`.
* `tendsto_wPos_returnIndex_route`, `tendsto_busemann_wPos_returnIndex_route`, `tendsto_stepCocycle_route`:
  the asymptotics along the return times; the lemmas `tendsto_wPos_returnIndex_route_of_returnIndex`,
  `tendsto_busemann_wPos_returnIndex_route_of_returnIndex` and `tendsto_stepCocycle_route_of_returnIndex` of
  `Route/StepAsymptotics` applied to `returnIndex_crossSection_route`.
* `recordSet_recurrent_route`: the record set is visited infinitely often in both directions and has
  positive measure; `recordSet_recurrent_route_of_h172_h171_h178_hback` applied to `returnIndex_crossSection_route`, the first-return map of the cross-section
  (`inducedMap_crossSection_measurePreserving_route`), `tendsto_stepCocycle_route` and `inducedBack_iterate_crossSection_route`.
* `inducedMap_recordSet_measurePreserving_route`: the facts of the first-return map of the record
  set `Ũ`; `inducedMap_recordSet_measurePreserving_route_of_measurableSet` applied to the Borel measurability of
  `Ũ` from `measurable_stepCocycle_route`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

theorem stepCocycle_add_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) :
    ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ → ∀ i j : ℤ,
      stepCocycle D G Gm Ga Gb Ω u σ R₀ ξ (i + j) = stepCocycle D G Gm Ga Gb Ω u σ R₀ ξ i + stepCocycle D G Gm Ga Gb Ω u σ R₀ (crossIter D (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ i) ξ) j :=
  stepCocycle_add_route_of_h172 P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀
    (returnIndex_crossSection_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀)

theorem tendsto_wPos_returnIndex_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) :
    ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ → ∃ c : ℝ, 0 < c ∧
      Tendsto (fun m : ℕ => ((returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (m : ℤ) : ℤ) : ℝ)⁻¹ • toPlane (wPos D G σ ξ (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (m : ℤ))))
        atTop (𝓝 (c • u)) ∧
      Tendsto (fun m : ℕ => ((returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (-(m : ℤ)) : ℤ) : ℝ)⁻¹ • toPlane (wPos D G σ ξ (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (-(m : ℤ)))))
        atTop (𝓝 (c • u)) :=
  tendsto_wPos_returnIndex_route_of_returnIndex P σ R₀
    (returnIndex_crossSection_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀)

theorem tendsto_busemann_wPos_returnIndex_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) :
    ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ → ∃ c : ℝ, 0 < c ∧
      Tendsto (fun m : ℕ => ((returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (m : ℤ) : ℤ) : ℝ)⁻¹ *
          D.b ξ.ω (sideTime D ξ σ) (wPos D G σ ξ 0) (wPos D G σ ξ (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (m : ℤ))))
        atTop (𝓝 (c * μ.1 u)) ∧
      Tendsto (fun m : ℕ => ((returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (-(m : ℤ)) : ℤ) : ℝ)⁻¹ *
          D.b ξ.ω (sideTime D ξ σ) (wPos D G σ ξ 0) (wPos D G σ ξ (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (-(m : ℤ)))))
        atTop (𝓝 (c * μ.1 u)) :=
  tendsto_busemann_wPos_returnIndex_route_of_returnIndex P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀
    (returnIndex_crossSection_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀)

theorem tendsto_stepCocycle_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) :
    ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ →
      Tendsto (fun m : ℕ => stepCocycle D G Gm Ga Gb Ω u σ R₀ ξ (m : ℤ)) atTop atTop ∧
        Tendsto (fun m : ℕ => stepCocycle D G Gm Ga Gb Ω u σ R₀ ξ (-(m : ℤ))) atTop atBot :=
  tendsto_stepCocycle_route_of_returnIndex P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀
    (returnIndex_crossSection_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀)

theorem recordSet_recurrent_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) (hR₀ : 0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀)) :
    (∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ →
      (∃ᶠ m : ℕ in atTop, (inducedMap (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀))^[m] ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀) ∧
        ∃ᶠ m : ℕ in atTop, (inducedBack (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀))^[m] ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀) ∧
      0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (recordSet D G Gm Ga Gb Ω u σ R₀) :=
  recordSet_recurrent_route_of_h172_h171_h178_hback P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀ hR₀
    (returnIndex_crossSection_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀)
    (inducedMap_crossSection_measurePreserving_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀)
    (tendsto_stepCocycle_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀)
    (inducedBack_iterate_crossSection_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀)

theorem inducedMap_recordSet_measurePreserving_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) :
    MeasurePreserving (inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀)) ((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀]) ((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀]) ∧
      (∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀ →
        (1 ≤ returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ ∧ inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀ ∧
          ∀ j : ℕ, 1 ≤ j → j < returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ → (crossStep D)^[j] ξ ∉ recordSet D G Gm Ga Gb Ω u σ R₀) ∧
        inducedBack (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) (inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ) = ξ ∧
        inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) (inducedBack (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ) = ξ) ∧
      ∫⁻ ξ in recordSet D G Gm Ga Gb Ω u σ R₀, (returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ : ENNReal) ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ) ≤ 1 ∧
      Integrable (fun ξ : CrossState D => (returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ : ℝ)) ((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀]) :=
  inducedMap_recordSet_measurePreserving_route_of_measurableSet P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀
    (measurable_stepCocycle_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ R₀).2.2

end AhlbergHoffman.A2.PartE
