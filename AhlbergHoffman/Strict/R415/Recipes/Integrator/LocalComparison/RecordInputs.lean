/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Nominal
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Records.P1_Coding_RecordCost

/-! # The locality field pulled back to the common world

The original
completion can differ from the comparison completion; every coordinate
used by either completion remains a primitive of I.Ω.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison

open AhlbergHoffman.Strict.R415.Integrator Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

theorem measurable_record_from_restrictions (I : Run P p S)
    (m : MeasurableSpace I.Ω) {d : Plane} {radius : ℝ}
    (R : AdmissibleRoad P I.n I.plan.g.frame d radius I.U)
    (a b : ℝ) (hab : a ≤ b) (q : I.Ω → Config × (I.U.Index → I.U.Sample))
    (hE : ∀ e : nominalTubeEdges I.n I.plan.g.frame d a b,
      Measurable[m] (fun ω => (q ω).1 e.1))
    (hJ : letI := I.U.sampleMeasurable; ∀ i : {i : I.U.Index |
      (1 / (I.n : ℝ)) • I.U.location i ∈ nominalTube I.plan.g.frame d a b},
      Measurable[m] (fun ω => (q ω).2 i.1)) :
    Measurable[m] (fun ω => roadRecord (R.rule (q ω)) a b hab) := by
  let := I.U.sampleMeasurable
  let E := nominalTubeEdges I.n I.plan.g.frame d a b
  let J := {i : I.U.Index | (1 / (I.n : ℝ)) • I.U.location i ∈ nominalTube I.plan.g.frame d a b}
  have hq : Measurable[m, MeasurableSpace.comap
      (fun v : Config × (I.U.Index → I.U.Sample) =>
        ((fun e : E => v.1 e.1), fun i : J => v.2 i.1)) inferInstance] q :=
    measurable_comap_iff.mpr ((measurable_pi_iff.mpr hE).prodMk (measurable_pi_iff.mpr hJ))
  have hm := (R.locality a b hab).comp hq
  have hborel : borel ((Plane × Plane) × List P1.RoadEntry) =
      (inferInstance : MeasurableSpace ((Plane × Plane) × List P1.RoadEntry)) :=
    BorelSpace.measurable_eq.symm
  rw [hborel] at hm
  exact hm

theorem continuous_translateEntry (z : ℤ × ℤ) : Continuous (P1.translateEntry z 0) := by
  unfold P1.translateEntry
  exact ((continuous_fst.fst.add continuous_const).prodMk
    (continuous_fst.snd.add continuous_const)).prodMk
    (continuous_snd.fst.prodMk (continuous_snd.snd.add continuous_const))

theorem measurable_worldRecord (I : Run P p S) (J : Set I.Coord)
    {d : Plane} {radius : ℝ} (R : AdmissibleRoad P I.n I.plan.g.frame d radius I.U)
    (T : Set Edge) (w : WorldKey) (r : RoadCopy I.periods I.plan.phaseSize)
    (z : ℤ × ℤ) (a b : ℝ) (hab : a ≤ b)
    (hE : ∀ e ∈ nominalTubeEdges I.n I.plan.g.frame d a b,
      World.environmentCoordinate T w (Bridge.edgeShift z e) ∈ J)
    (hJ : ∀ i : I.U.Index,
      (1 / (I.n : ℝ)) • I.U.location i ∈ nominalTube I.plan.g.frame d a b →
      (.inr (.inl (r, I.U.shift z i)) : I.Coord) ∈ J) :
    Measurable[World.observation J]
      (fun ω => (roadRecord (World.road R T w r z ω) a b hab).2) := by
  let := I.U.sampleMeasurable
  have he : ∀ e : nominalTubeEdges I.n I.plan.g.frame d a b,
      Measurable[World.observation J] (fun ω : I.Ω => (World.input T w r z ω).1 e.1) := by
    intro e
    have hmem := hE e.1 e.2
    by_cases ht : Bridge.edgeShift z e.1 ∈ T
    · have hm : Measurable[World.observation J]
          (fun ω : I.Ω => edgeValue I ω none (Bridge.edgeShift z e.1)) :=
        World.measurable_coordinate (by simpa only [World.environmentCoordinate, ht, ite_true] using hmem)
      have heq : (fun ω : I.Ω => (World.input T w r z ω).1 e.1) =
          (fun ω : I.Ω => edgeValue I ω none (Bridge.edgeShift z e.1)) := by
        funext ω
        simp only [World.input, inputShift, Shape.shift_apply_apply, environment_edgeValue, ht, ite_true]
      rw [heq]
      exact hm
    · have hm : Measurable[World.observation J]
          (fun ω : I.Ω => edgeValue I ω (some w) (Bridge.edgeShift z e.1)) :=
        World.measurable_coordinate (by simpa only [World.environmentCoordinate, ht, ite_false] using hmem)
      have heq : (fun ω : I.Ω => (World.input T w r z ω).1 e.1) =
          (fun ω : I.Ω => edgeValue I ω (some w) (Bridge.edgeShift z e.1)) := by
        funext ω
        simp only [World.input, inputShift, Shape.shift_apply_apply, environment_edgeValue, ht, ite_false]
      rw [heq]
      exact hm
  have hj : ∀ i : {i : I.U.Index | (1 / (I.n : ℝ)) • I.U.location i ∈
      nominalTube I.plan.g.frame d a b},
      Measurable[World.observation J] (fun ω : I.Ω => (World.input T w r z ω).2 i.1) := by
    intro i
    exact World.measurable_coordinate (hJ i.1 i.2)
  have hm := (P1.continuous_list_map _ (continuous_translateEntry z)).measurable.comp
    (measurable_snd.comp (measurable_record_from_restrictions I (World.observation J)
      R a b hab (World.input T w r z) he hj))
  simpa only [World.road, P1.roadRecord_translate, Function.comp_def] using hm

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison
