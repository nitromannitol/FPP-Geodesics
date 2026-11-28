/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.LabelIndependence
public import AhlbergHoffman.A2.PartD.Route.NonAffine.MixtureLimit.ShiftBound
public import AhlbergHoffman.A2.PartA.Obligations.Cocycle

/-!
# The slope of a stationary calibrated law

The stationary cocycle slope theorem applies to the coordinate cocycle of the stationary
extension `(Ω × 𝒞, Q, θ, π_Ω)`, and independence of an invariant map gives the independence of the slope from `ω̃`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartD

/-- The state space `Ω × 𝒞` with the joint shifts is a stationary extension of `P`. -/
theorem isStationaryExtension_of_stationaryLaw (P : Measure Config) [IsProbabilityMeasure P]
    (Q : Measure (Config × CocycleSpace)) [IsProbabilityMeasure Q] (hst : IsStationaryLaw P Q) :
    R418.IsStationaryExtension P Q jointShift Prod.fst where
  measurePreserving_act z :=
    ⟨(continuous_jointShift_cocycle z).measurable, hst.2 z⟩
  act_zero p := by
    refine Prod.ext (AhlbergHoffman.A2.latticeShift_zero p.1) (Prod.ext ?_ ?_)
    · funext x y; simp [jointShift, cocycleShift]
    · funext x; simp [jointShift, cocycleShift]
  act_add z w p := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [add_comm z w]
      exact (AhlbergHoffman.A2.latticeShift_latticeShift w z p.1).symm
    · funext x y; simp [jointShift, cocycleShift, add_assoc, add_comm z w]
    · funext x; simp [jointShift, cocycleShift, add_assoc, add_comm z w]
  measurePreserving_factor := ⟨measurable_fst, hst.1⟩
  factor_act z p := by
    show latticeShift z p.1 = R418.envAct z p.1
    rw [AhlbergHoffman.A2.latticeShift_eq_shift]

/-- **The slope of the limit cocycle.** -/
theorem exists_slope_of_stationaryLaw_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) (Q : Measure (Config × CocycleSpace)) [IsProbabilityMeasure Q]
    (hst : IsStationaryLaw P Q) (hcal : IsCalibratedGraphLaw Q) :
    ∃ R : Config × CocycleSpace → Plane →L[ℝ] ℝ, (∀ v, Measurable fun p => R p v) ∧
      (∀ z, ∀ᵐ p ∂Q, R (jointShift z p) = R p) ∧
      (∀ᵐ p ∂Q, Tendsto (fun z : ℤ × ℤ => |p.2.1 0 z - R p (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0)) ∧
      (∀ z : ℤ × ℤ, ∫ p, R p (toPlane z) ∂Q = ∫ p, p.2.1 0 z ∂Q) ∧
      ∀ (B' : Set Config) (T : Set (ℝ × ℝ)), MeasurableSet B' → MeasurableSet T →
        Q (Prod.fst ⁻¹' B' ∩ {p | slopeCoords (R p) ∈ T}) = P B' * Q {p | slopeCoords (R p) ∈ T} := by
  have hE := isStationaryExtension_of_stationaryLaw P Q hst
  have hcal' := hcal
  obtain ⟨R, hRm, hRinv, hRasym, hRint⟩ := PartA.exists_stationaryCocycle_slope hP hE
    (b := fun w => w.2.1)
    (fun x y => (measurable_pi_apply y).comp ((measurable_pi_apply x).comp
      (measurable_fst.comp measurable_snd)))
    (Eventually.of_forall fun w z x y => rfl)
    (by filter_upwards [hcal] with p hp using hp.1)
    (by filter_upwards [hcal] with p hp using hp.2.1)
  refine ⟨R, hRm, hRinv, hRasym, hRint, ?_⟩
  intro B' T hB' hT
  have hρ : Measurable fun p : Config × CocycleSpace => slopeCoords (R p) :=
    (hRm _).prodMk (hRm _)
  exact indep_of_invariant_proof P hP hE hρ
    (fun z => by
      filter_upwards [hRinv z] with p hp
      simp only [hp]) B' T hB' hT

end AhlbergHoffman.A2.PartD
