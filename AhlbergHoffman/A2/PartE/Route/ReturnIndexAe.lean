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
public import AhlbergHoffman.A2.PartE.Route.AeInverse
public import AhlbergHoffman.A2.PartE.Route.ReturnIndexEquiv
public import AhlbergHoffman.A2.PartE.Route.SigmaMeasure
public import AhlbergHoffman.A2.PartE.Route.StepCocycleMeasurable

/-!
# The two-sided return times of the cross-section

`S = crossStep D` and `S⁻¹ = crossBack D` preserve `P_σ` and invert each other only `P_σ`-almost surely
(`sigmaMeasure_invariant_route`), so the two-sided return times of `Route/ReturnIndexEquiv` (for a measurable
equivalence) are transferred through the almost sure inverse layer of `Route/AeInverse`.

* `returnIndex_spec_of_aeInv`: for measure preserving `T`, `R` of a finite measure space that invert each other
  almost surely and a measurable `U`, almost every `x ∈ U` has the seven properties of the two-sided return times
  `n_m(x)` (`returnIndex T R U x m`): `T^{n_m} x ∈ U`, strict monotonicity, `n_m ≥ m` and `n_{-m} ≤ -m`, the
  orbit times in `U` are the `n_m`, the iterates of `T_U` and `T_U⁻¹` are the orbit points at times `n_m` and `n_{-m}`,
  and the cocycle identity.
* `returnIndex_crossSection_route`: the six properties for `U` the cross-section and `S`.
* `returnIndex_recordSet_route`, `inducedBack_iterate_crossSection_route`: the same for the record
  set `Ũ`, and the backward iterates of the inverse first-return map for the cross-section.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

section Generic

variable {X : Type*} [MeasurableSpace X]

private theorem retAsm_pairIter_congr {μ : Measure X} {T R : X → X} (hT : MeasurePreserving T μ μ)
    (hR : MeasurePreserving R μ μ) {x : X} (hx : x ∈ aeInvSet μ T R) (n : ℤ) :
    pairIter T R n x = pairIter (aeInvEquiv hT hR) (aeInvEquiv hT hR).symm n x := by
  unfold pairIter
  split_ifs
  · exact (iterate_aeInvEquiv_of_mem hT hR hx _).symm
  · exact (iterate_aeInvEquiv_symm_of_mem hT hR hx _).symm

private theorem retAsm_pairIter_mem {μ : Measure X} {T R : X → X} {x : X} (hx : x ∈ aeInvSet μ T R)
    (n : ℤ) : pairIter T R n x ∈ aeInvSet μ T R := by
  unfold pairIter
  split_ifs
  · exact iterate_mem_aeInvSet_left hx _
  · exact iterate_mem_aeInvSet_right hx _

omit [MeasurableSpace X] in
private theorem retAsm_iterate_eq_of_mapsTo {f g : X → X} {A : Set X} (hf : MapsTo f A A)
    (h : ∀ y ∈ A, f y = g y) {x : X} (hx : x ∈ A) (n : ℕ) : f^[n] x = g^[n] x ∧ f^[n] x ∈ A := by
  induction n with
  | zero => exact ⟨rfl, hx⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih.1]
    exact ⟨h _ ih.2, hf ih.2⟩

end Generic

theorem returnIndex_spec_of_aeInv {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {T R : X → X}
    (hT : MeasurePreserving T μ μ) (hR : MeasurePreserving R μ μ) (hinv : ∀ᵐ x ∂μ, R (T x) = x ∧ T (R x) = x)
    {U : Set X} (hU : MeasurableSet U) :
    ∀ᵐ x ∂μ, x ∈ U →
      (∀ m : ℤ, pairIter T R (returnIndex T R U x m) x ∈ U) ∧
      StrictMono (returnIndex T R U x) ∧
      (∀ m : ℕ, (m : ℤ) ≤ returnIndex T R U x m ∧ returnIndex T R U x (-(m : ℤ)) ≤ -(m : ℤ)) ∧
      (∀ n : ℤ, pairIter T R n x ∈ U ↔ ∃ m : ℤ, returnIndex T R U x m = n) ∧
      (∀ m : ℕ, (inducedMap T U)^[m] x = pairIter T R (returnIndex T R U x m) x) ∧
      (∀ m : ℕ, (inducedBack R U)^[m] x = pairIter T R (returnIndex T R U x (-(m : ℤ))) x) ∧
      ∀ i j : ℤ, returnIndex T R U x (i + j) =
        returnIndex T R U x i + returnIndex T R U (pairIter T R (returnIndex T R U x i) x) j := by
  set e : X ≃ᵐ X := aeInvEquiv hT hR
  filter_upwards [ae_mem_aeInvSet hT hR hinv, ae_mem_biRecurrentSet_aeInvEquiv hT hR hinv hU] with x hx hbi hxU
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := returnIndex_spec_of_equiv e (hbi hxU)
  have hri : returnIndex T R U x = returnIndex e e.symm U x := returnIndex_aeInvEquiv_of_mem hT hR hx U
  have hpi : ∀ n : ℤ, pairIter T R n x = pairIter e e.symm n x := retAsm_pairIter_congr hT hR hx
  have hF : ∀ y ∈ aeInvSet μ T R, inducedMap T U y = inducedMap e U y := fun y hy => by
    rw [inducedMap_eq_firstReturnMap e U]
    exact inducedMap_aeInvEquiv_of_mem hT hR hy U
  have hB : ∀ y ∈ aeInvSet μ T R, inducedBack R U y = inducedBack e.symm U y := fun y hy => by
    rw [inducedBack_eq_firstReturnMap e.symm U]
    exact inducedBack_aeInvEquiv_of_mem hT hR hy U
  have hmF : MapsTo (inducedMap T U) (aeInvSet μ T R) (aeInvSet μ T R) := fun y hy =>
    iterate_mem_aeInvSet_left hy _
  have hmB : MapsTo (inducedBack R U) (aeInvSet μ T R) (aeInvSet μ T R) := fun y hy =>
    iterate_mem_aeInvSet_right hy _
  refine ⟨fun m => ?_, ?_, ?_, fun n => ?_, fun m => ?_, fun m => ?_, fun i j => ?_⟩
  · rw [hri, hpi]
    exact h1 m
  · rw [hri]
    exact h2
  · intro m
    rw [hri]
    exact h3 m
  · rw [hri, hpi]
    exact h4 n
  · rw [(retAsm_iterate_eq_of_mapsTo hmF hF hx m).1, hri, hpi]
    exact h5 m
  · rw [(retAsm_iterate_eq_of_mapsTo hmB hB hx m).1, hri, hpi]
    exact h6 m
  · have hmem : pairIter T R (returnIndex T R U x i) x ∈ aeInvSet μ T R := retAsm_pairIter_mem hx _
    have e1 : returnIndex T R U x (i + j) = returnIndex e e.symm U x (i + j) := congrFun hri _
    have e2 : returnIndex T R U x i = returnIndex e e.symm U x i := congrFun hri _
    have e3 : returnIndex T R U (pairIter T R (returnIndex T R U x i) x) j =
        returnIndex e e.symm U (pairIter e e.symm (returnIndex e e.symm U x i) x) j := by
      rw [congrFun (returnIndex_aeInvEquiv_of_mem hT hR hmem U) j, e2, hpi]
    rw [e1, e3, e2]
    exact h7 i j

theorem returnIndex_crossSection_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) :
    ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ →
      (∀ m : ℤ, crossIter D (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ m) ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀) ∧
      StrictMono (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ) ∧
      (∀ m : ℕ, (m : ℤ) ≤ returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ m ∧ returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (-(m : ℤ)) ≤ -(m : ℤ)) ∧
      (∀ n : ℤ, crossIter D n ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ ↔ ∃ m : ℤ, returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ m = n) ∧
      (∀ m : ℕ, (inducedMap (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀))^[m] ξ = crossIter D (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ m) ξ) ∧
      ∀ i j : ℤ, returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (i + j) =
        returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ i + returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) (crossIter D (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ i) ξ) j := by
  obtain ⟨hprob, -, hS, hR, hinv, -⟩ :=
    sigmaMeasure_invariant_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos
  have := hprob
  obtain ⟨hUm, -, hVm⟩ := measurable_stepCocycle_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ R₀
  filter_upwards [returnIndex_spec_of_aeInv hS hR hinv hUm] with ξ h hξ
  obtain ⟨h1, h2, h3, h4, h5, -, h7⟩ := h hξ
  exact ⟨h1, h2, h3, h4, h5, h7⟩

theorem returnIndex_recordSet_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) :
    ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀ →
      (∀ m : ℤ, crossIter D (returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ m) ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀) ∧
      StrictMono (returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ) ∧
      (∀ m : ℕ, (m : ℤ) ≤ returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ m ∧ returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ (-(m : ℤ)) ≤ -(m : ℤ)) ∧
      (∀ n : ℤ, crossIter D n ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀ ↔ ∃ m : ℤ, returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ m = n) ∧
      (∀ m : ℕ, (inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[m] ξ = crossIter D (returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ m) ξ) ∧
      ∀ i j : ℤ, returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ (i + j) =
        returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ i + returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) (crossIter D (returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ i) ξ) j := by
  obtain ⟨hprob, -, hS, hR, hinv, -⟩ :=
    sigmaMeasure_invariant_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos
  have := hprob
  obtain ⟨hUm, -, hVm⟩ := measurable_stepCocycle_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ R₀
  filter_upwards [returnIndex_spec_of_aeInv hS hR hinv hVm] with ξ h hξ
  obtain ⟨h1, h2, h3, h4, h5, -, h7⟩ := h hξ
  exact ⟨h1, h2, h3, h4, h5, h7⟩

theorem inducedBack_iterate_crossSection_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) :
    ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ → ∀ m : ℕ,
      (inducedBack (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀))^[m] ξ =
        crossIter D (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (-(m : ℤ))) ξ := by
  obtain ⟨hprob, -, hS, hR, hinv, -⟩ :=
    sigmaMeasure_invariant_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos
  have := hprob
  obtain ⟨hUm, -, hVm⟩ := measurable_stepCocycle_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ R₀
  filter_upwards [returnIndex_spec_of_aeInv hS hR hinv hUm] with ξ h hξ
  intro m
  exact (h hξ).2.2.2.2.2.1 m

end AhlbergHoffman.A2.PartE
