/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneCornerCrossing.ShiftMeasure

/-!
# Almost everywhere versions and preservation of the crossing measure

Replace the countably many level coordinates by one
Borel vertex function, apply the edge-piece calculation, and transfer the
result back. The inverse crossing shifts then transfer preservation from the backward to the
forward shift. The finiteness of the crossing measure is unnecessary.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace OneCornerCrossingAux

variable {A B : Config → Vertex → ℝ}

theorem crossMeasure_congr_environment {P : Measure Config} (he : A =ᵐ[P] B) :
    crossMeasure A P = crossMeasure B P := by
  unfold crossMeasure
  apply Finset.sum_congr rfl
  intro i hi
  have hs : {p : Config × ℝ | IsCrossing A ⟨p.1, p.2, 0, i⟩} =ᵐ[P.prod volume]
      {p : Config × ℝ | IsCrossing B ⟨p.1, p.2, 0, i⟩} := by
    apply Filter.eventuallyEqSet_iff.mpr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae he] with p hp
    change (_ ∧ _ < A p.1 (corner 0 i) ∧ A p.1 (corner 0 (i + 1)) < _) ↔ _
    simp only [hp]
    rfl
  rw [Measure.restrict_congr_set hs]

theorem crossing_shifts_congr_environment {P : Measure Config} (he : A =ᵐ[P] B) :
    crossStep A =ᵐ[crossMeasure A P] crossStep B ∧
      crossBack A =ᵐ[crossMeasure A P] crossBack B := by
  have he' : ∀ᵐ ξ ∂crossMeasure A P, A ξ.ω = B ξ.ω := ae_crossMeasure_environment he
  constructor
  · filter_upwards [he'] with ξ hξ
    simp only [crossStep, crossNext, moveBack, hξ]
  · filter_upwards [he'] with ξ hξ
    simp only [crossBack, crossPrev, moveBack, hξ]

theorem covariance_measurable_version {P : Measure Config} [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (he : A =ᵐ[P] B)
    (hc : ∀ᵐ ω ∂P, ∀ z x, A (latticeShift z ω) x = A ω (x + z) - A ω z) :
    ∀ᵐ ω ∂P, ∀ z x, B (latticeShift z ω) x = B ω (x + z) - B ω z := by
  have hs : ∀ᵐ ω ∂P, ∀ z : Vertex, A (latticeShift z ω) = B (latticeShift z ω) := by
    apply ae_all_iff.mpr
    intro z
    have hm : MeasurePreserving (latticeShift z) P P := by
      rw [latticeShift_eq_shift]
      exact hP.ergodic.1.measurePreserving_shift z
    exact hm.quasiMeasurePreserving.ae he
  filter_upwards [he, hs, hc] with ω heω hsω hcω z x
  rw [← hsω z, ← heω, hcω]

theorem crossing_shifts_aemeasurable_map_back {P : Measure Config} [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (hA : ∀ x, AEMeasurable (fun ω => A ω x) P)
    (hc : ∀ᵐ ω ∂P, ∀ z x, A (latticeShift z ω) x = A ω (x + z) - A ω z) :
    AEMeasurable (crossStep A) (crossMeasure A P) ∧
      AEMeasurable (crossBack A) (crossMeasure A P) ∧
      (crossMeasure A P).map (crossBack A) = crossMeasure A P := by
  have hm : AEMeasurable A P := AEMeasurable.of_eval hA
  let B := hm.mk A
  have hB : ∀ x, Measurable (fun ω => B ω x) := fun x => hm.measurable_mk.eval
  have he : A =ᵐ[P] B := hm.ae_eq_mk
  have hM := crossMeasure_congr_environment he
  have hmaps := crossing_shifts_congr_environment he
  have hmeas := measurable_crossing_shifts hB
  refine ⟨hmeas.1.aemeasurable.congr hmaps.1.symm,
    hmeas.2.aemeasurable.congr hmaps.2.symm, ?_⟩
  rw [Measure.map_congr hmaps.2, hM]
  exact map_crossBack_eq_measurable hP hB (covariance_measurable_version hP he hc)

end OneCornerCrossingAux

theorem Route.F107 (hF101 : Stmt.F101) (hF106 : Stmt.F106) : Stmt.F107 := by
  intro P inst hP C hC r₁ r₂ hr₁ hr₂
  have hm := OneCornerCrossingAux.crossing_shifts_aemeasurable_map_back hP
    (OneCornerCrossingAux.aemeasurable_level_coordinate hC hr₁ hr₂)
    ((OneCornerCrossingAux.ae_level_covariance hF101 P hP hC hr₁ hr₂).mono fun _ h => h.2)
  refine ⟨⟨hm.1, ?_⟩, hm.2⟩
  calc
    (crossMeasure (level C r₁ r₂) P).map (crossStep (level C r₁ r₂)) =
        ((crossMeasure (level C r₁ r₂) P).map (crossBack (level C r₁ r₂))).map
          (crossStep (level C r₁ r₂)) := by rw [hm.2.2]
    _ = (crossMeasure (level C r₁ r₂) P).map
        (crossStep (level C r₁ r₂) ∘ crossBack (level C r₁ r₂)) :=
      AEMeasurable.map_map_of_aemeasurable (by rw [hm.2.2]; exact hm.1) hm.2.1
    _ = (crossMeasure (level C r₁ r₂) P).map id := by
      apply Measure.map_congr
      filter_upwards [hF106 P hP hC hr₁ hr₂] with ξ hξ using hξ.2
    _ = crossMeasure (level C r₁ r₂) P := Measure.map_id

end AhlbergHoffman.A2.PartF
