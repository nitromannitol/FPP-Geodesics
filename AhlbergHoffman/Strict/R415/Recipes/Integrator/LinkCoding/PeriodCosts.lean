/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.Codes
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.Integrability
import AhlbergHoffman.Strict.Roads.CostReindex
import AhlbergHoffman.Strict.R415.Recipes.Primary.Measurable

/-! # Integrable physical periods of the actual walls

Each fixed-phase
wall reads a measure-preserving translated input. Finite phase selection
preserves integrability without an independence assumption.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding

theorem integrable_finite_selection {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [Fintype A] [MeasurableSingletonClass A] (Q : Measure Ω)
    (f : A → Ω → ℝ) (hf : ∀ a, Measurable (f a)) (hi : ∀ a, Integrable (f a) Q)
    (a : Ω → A) (ha : Measurable a) : Integrable (fun ω => f (a ω) ω) Q := by
  have hsum : Integrable (fun ω => ∑ b, |f b ω|) Q :=
    integrable_finsetSum _ (fun b _ => (hi b).abs)
  apply hsum.mono' (measurable_diagonal f hf a ha).aestronglyMeasurable
  filter_upwards [] with ω
  simpa only [Real.norm_eq_abs] using
    Finset.single_le_sum (fun b _ => abs_nonneg (f b ω)) (Finset.mem_univ (a ω))

theorem roadPeriodCost_translate (env : Config) (R : ParametrizedWalk) (z : ℤ × ℤ) (i : ℤ) :
    roadPeriodCost env (P1.translateRoad R z) i = roadPeriodCost (Shape.shift z env) R i := by
  have h := Roads.roadPeriodCost_reindex env (R := P1.translateRoad R z) (S := R) 0 z 0
    (by intro k; simp only [P1.translateRoad, add_zero])
    (by intro u; simp only [P1.translateRoad_clock, Int.cast_zero, add_zero]) i
  simpa only [sub_zero, roadPeriodCost, Roads.fractionalOccurrenceCost,
    Roads.occurrenceOverlap, Int.cast_add, Int.cast_one] using h

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]

open AhlbergHoffman.Strict.R415.Integrator

theorem integrable_world_roadPeriodCost (hPF : IsIIDWeights P F) (I : Run P p S)
    {n : ℕ+} {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {d : Plane} {radius : ℝ}
    (R : AdmissibleRoad P n frame d radius I.U) (T : Set Edge) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (z : ℤ × ℤ) (i : ℤ) :
    Integrable (fun ω : I.Ω => roadPeriodCost (World.environment T w ω)
      (World.road R T w r z ω) i) (I.Q F) := by
  let := I.U.sampleMeasurable
  have hm := World.measurePreserving_translated_input (U := I.U) hPF T w r z
  have hi := hm.integrable_comp_of_integrable (R.finite_period_mean i)
  apply hi.congr
  filter_upwards [] with ω
  exact (roadPeriodCost_translate _ _ z i).symm

theorem inputWorld_wallCopy (I : Run P p S) (w : WorldKey) (j : ℤ) :
    Gauges.inputWorld I w (Gauges.wallCopy I w j) = w := by
  have hw : (Gauges.wallCopy I w j).1.1 = w := rfl
  unfold Gauges.inputWorld
  rw [hw]
  exact ite_self w

theorem integrable_wallAtPhase_periodCost (hPF : IsIIDWeights P F) (I : Run P p S)
    (w : WorldKey) (j : ℤ) (a : Fin (I.plan.phaseSize : ℕ)) (i : ℤ) :
    Integrable (fun ω => roadPeriodCost (Gauges.environment I w ω)
      (Gauges.roadAtPhase I w (Gauges.wallCopy I w j) a ω) i) (I.Q F) := by
  unfold Gauges.roadAtPhase
  rw [inputWorld_wallCopy]
  cases (Gauges.wallCopy I w j).2 with
  | inl q =>
    exact integrable_world_roadPeriodCost hPF I I.roads.2.1 _ _ _ _ i
  | inr q =>
    exact integrable_world_roadPeriodCost hPF I I.roads.2.2 _ _ _ _ i

theorem measurable_wallAtPhase_periodCost (I : Run P p S)
    (w : WorldKey) (j : ℤ) (a : Fin (I.plan.phaseSize : ℕ)) (i : ℤ) :
    Measurable (fun ω => roadPeriodCost (Gauges.environment I w ω)
      (Gauges.roadAtPhase I w (Gauges.wallCopy I w j) a ω) i) := by
  have he : Measurable (Gauges.environment I w) := World.measurable_environment _ _
  have hR := measurable_roadAtPhase I w (Gauges.wallCopy I w j) a
  have hm := Primary.measurable_rawOccurrenceCost (0 : Plane →L[ℝ] ℝ) he hR
    (Primary.measurable_cutParameter_int hR (measurable_const (a := i)))
    (Primary.measurable_cutParameter_succ hR (measurable_const (a := i)))
  have heq : (fun ω => roadPeriodCost (Gauges.environment I w ω)
      (Gauges.roadAtPhase I w (Gauges.wallCopy I w j) a ω) i) =
      fun ω => P2.rawOccurrenceCost (0 : Plane →L[ℝ] ℝ) (Gauges.environment I w ω)
        (Gauges.roadAtPhase I w (Gauges.wallCopy I w j) a ω)
        (cutParameter (Gauges.roadAtPhase I w (Gauges.wallCopy I w j) a ω) i)
        (cutParameter (Gauges.roadAtPhase I w (Gauges.wallCopy I w j) a ω) ((i : ℝ) + 1)) := by
    funext ω
    rw [P2.rawOccurrenceCost_eq _ _ _ (P1.cutParameter_mono _ (by linarith))]
    simp only [roadPeriodCost, Roads.fractionalOccurrenceCost, Roads.occurrenceOverlap,
      zero_apply, sub_zero]
  rw [heq]
  exact hm

theorem integrable_wall_periodCost (hPF : IsIIDWeights P F) (I : Run P p S)
    (w : WorldKey) (j i : ℤ) :
    Integrable (fun ω => roadPeriodCost (Gauges.environment I w ω) (Links.wall I w j ω) i) (I.Q F) :=
  integrable_finite_selection (I.Q F) _ (fun a => measurable_wallAtPhase_periodCost I w j a i)
    (fun a => integrable_wallAtPhase_periodCost hPF I w j a i)
    (Gauges.phase I (Gauges.wallCopy I w j)) (Gauges.measurable_phase I _)

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding
