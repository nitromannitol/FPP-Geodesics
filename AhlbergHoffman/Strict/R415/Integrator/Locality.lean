/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.Integrability
public import AhlbergHoffman.Strict.R415.Recipes.Access.PhaseTemplates
import Mathlib.Tactic

/-! # Pointwise finite-phase dependence of the actual product gauge

Calibration uses weights only. A
physical anchor uses one wall phase; each gauge projection uses that
anchor and its reference anchor. The product integral keeps this
dependence at every sample, including fixed phase templates.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Gauges

open AhlbergHoffman.Strict.R415.Integrator

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The single phase key of a road copy; non-wall copies ignore this key. -/
def phaseKey (I : Run P p S) (r : RoadCopy I.periods I.plan.phaseSize) : WorldKey × (ℤ × ℤ) :=
  (r.1.1, copyOrigin I r)

theorem road_eq_of_spatial_phase (I : Run P p S) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (x y : I.Ω)
    (hsp : ∀ i ∈ Access.spatialSet I, x i = y i)
    (hphase : phase I r x = phase I r y) : road I w r x = road I w r y := by
  have he (T : Set Edge) (w : WorldKey) : World.environment T w x = World.environment T w y := by
    funext e
    exact hsp _ (by simp [Access.spatialSet, Access.phaseCoord, World.environmentCoordinate])
  have hs (r : RoadCopy I.periods I.plan.phaseSize) : World.seeds r x = World.seeds r y := by
    funext i
    exact hsp _ (by simp [Access.spatialSet, Access.phaseCoord])
  unfold road
  rw [hphase]
  cases hr : r.2 <;> simp only [roadAtPhase, hr, World.road, World.input, he, hs]

/-- The potential can be globally spatial but has only ONE phase key.
This is an exact statement, not merely an a.e. support assertion. -/
theorem potential_dependsOn (I : Run P p S) (l : I.Λ) :
    Access.DependsOn I (potential hPF hp hMoment hμ I l)
      (Access.spatialSet I ∪ {Access.phaseCoord I (phaseKey I l.2.1)}) := by
  intro x y hxy
  have hsp : ∀ i ∈ Access.spatialSet I, x i = y i := fun i hi => hxy i (Or.inl hi)
  have hphase : phase I l.2.1 x = phase I l.2.1 y := by
    unfold phase
    split
    · exact hxy _ (Or.inr rfl)
    · rfl
  have hR := road_eq_of_spatial_phase I (labelWorld l) l.2.1 x y hsp hphase
  have he : environment I (labelWorld l) x = environment I (labelWorld l) y := by
    funext e
    exact hsp _ (by simp [Access.spatialSet, Access.phaseCoord, World.environmentCoordinate])
  have ha : anchor I l x = anchor I l y := by
    unfold anchor anchorParameter
    rw [hR]
  simp only [potential, he, ha]

/-- All offset rows lie in one fundamental interval. -/
theorem phaseFraction_mem_Ico (I : Run P p S) (a : Fin (I.plan.phaseSize : ℕ)) :
    0 ≤ phaseFraction I a ∧ phaseFraction I a < 1 := by
  have hm : (0 : ℝ) < I.plan.phaseSize := by positivity
  exact ⟨div_nonneg (Nat.cast_nonneg _) hm.le,
    (div_lt_one hm).mpr (by exact_mod_cast a.isLt)⟩

private theorem floor_offset_le_one (x δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    |⌊x - δ⌋ - ⌊x⌋| ≤ (1 : ℤ) := by
  have h₁ := Int.floor_mono (sub_le_self x hδ)
  have h₂ := Int.floor_mono (show x ≤ x - δ + 1 by linarith only [hδ'])
  rw [Int.floor_add_one] at h₂
  rw [abs_le]
  omega

private theorem ceil_offset_le_one (x δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    |⌈x - δ⌉ - ⌈x⌉| ≤ (1 : ℤ) := by
  have h₁ := Int.ceil_mono (sub_le_self x hδ)
  have h₂ := Int.ceil_mono (show x ≤ x - δ + 1 by linarith only [hδ'])
  rw [Int.ceil_add_one] at h₂
  rw [abs_le]
  omega

end AhlbergHoffman.Strict.R415.Recipes.Gauges
