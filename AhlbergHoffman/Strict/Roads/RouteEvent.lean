/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.RectangleDefects
import AhlbergHoffman.Infra.Shape.Radial

/-! # The complete-input event used for the lower-road likelihood transfer

The event recomputes the current
comparison route and compares its actual cost to the passage time between
its current endpoints. Original calibration domination yields its Markov
bound; calibration of the output law is never assumed.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace AhlbergHoffman.Strict.Roads

local instance routeEventCountableSIPath : Countable SIPath := countable_siPath
local instance routeEventMeasurableOptionSIPath : MeasurableSpace (Option SIPath) := ⊤

def routeExcess (ω : Config) (p : SIPath) : ℝ :=
  (walkCost ω p.walk : ℝ) - (passageTime ω p.start p.finish : ℝ)

def routeSavingEvent {V : Type*} (σ : Config × V → Option SIPath) (saving : ℝ) : Set (Config × V) :=
  {o | ∃ p : SIPath, σ o = some p ∧ saving ≤ routeExcess o.1 p}

theorem measurable_routeExcess (p : SIPath) : Measurable (fun ω => routeExcess ω p) :=
  (Shape.measurable_walkCost p.walk).coe_nnreal_real.sub
    (Shape.measurable_passageTime_real p.start p.finish)

theorem measurableSet_routeSavingEvent {V : Type*} [MeasurableSpace V]
    {σ : Config × V → Option SIPath} (hσ : Measurable σ) (saving : ℝ) :
    MeasurableSet (routeSavingEvent σ saving) := by
  have he : routeSavingEvent σ saving =
      ⋃ p : SIPath, {o | σ o = some p} ∩ {o | saving ≤ routeExcess o.1 p} := by
    ext o
    simp only [routeSavingEvent, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
  rw [he]
  apply MeasurableSet.iUnion
  intro p
  exact (hσ (measurableSet_singleton _)).inter
    (measurableSet_le measurable_const ((measurable_routeExcess p).comp measurable_fst))

theorem measureReal_routeSavingEvent_le_integral_div
    {V : Type*} [MeasurableSpace V] {P : Measure Config} [IsProbabilityMeasure P]
    (ν : Measure V) [IsProbabilityMeasure ν] {h : Plane →L[ℝ] ℝ}
    {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ} (hB : Calibration.IsCalibration P h B)
    (σ : Config × V → Option SIPath) {X : Config × V → ℝ}
    (hX : Integrable X (P.prod ν)) (hX0 : 0 ≤ᵐ[P.prod ν] X)
    (hdom : ∀ᵐ o ∂(P.prod ν), ∀ p : SIPath, σ o = some p → walkDefect B o.1 p.walk ≤ X o)
    {saving : ℝ} (hsaving : 0 < saving) :
    (P.prod ν).real (routeSavingEvent σ saving) ≤ (∫ o, X o ∂(P.prod ν)) / saving := by
  have hfst : MeasurePreserving Prod.fst (P.prod ν) P := measurePreserving_fst
  have hae : ∀ᵐ o ∂(P.prod ν), o ∈ routeSavingEvent σ saving → saving ≤ X o := by
    filter_upwards [hfst.quasiMeasurePreserving.ae hB.identities, hdom] with o hω ho
    rintro ⟨p, hp, hsave⟩
    have hcal : B o.1 0 p.finish - B o.1 0 p.start ≤ (passageTime o.1 p.start p.finish : ℝ) := by
      have he := hω.1 0 p.start p.finish
      have hd := (le_abs_self _).trans (hω.2.1 p.start p.finish)
      linarith only [he, hd]
    exact hsave.trans ((excess_le_walkDefect B o.1 p.walk hcal).trans (ho p hp))
  have hm := measure_mono_ae hae
  have hmr : (P.prod ν).real (routeSavingEvent σ saving) ≤
      (P.prod ν).real {o | saving ≤ X o} := ENNReal.toReal_mono (measure_ne_top _ _) hm
  apply hmr.trans
  apply (le_div_iff₀ hsaving).mpr
  simpa only [mul_comm] using mul_meas_ge_le_integral_of_nonneg hX0 hX saving

end AhlbergHoffman.Strict.Roads
