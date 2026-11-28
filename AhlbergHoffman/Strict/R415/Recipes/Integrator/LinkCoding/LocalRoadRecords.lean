/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.RecordCost
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.ComparisonFrame

/-! # Local records of actual translated input rules

The rule locality is pulled back to the actual primitive observation on I.Ω.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Classical NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

open AhlbergHoffman.Strict.R415.Integrator Roads RecordData

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

abbrev LocalRecord := (Plane × Plane) × List P1.RoadEntry

def localityTube (I : Run P p S) (v : Plane) (a b : ℝ) : Set Plane :=
  {x | ∃ t ∈ Icc a b, ‖I.plan.g.frame (x-t • v)‖ ≤ 10}

def localityEdges (I : Run P p S) (v : Plane) (a b : ℝ) : Set Edge :=
  {e | ∃ x y : ℤ × ℤ, e.1 = s(x,y) ∧ ∃ θ : unitInterval,
    (1/(I.n : ℝ)) • ((1-(θ : ℝ)) • toPlane x+(θ : ℝ) • toPlane y) ∈ localityTube I v a b}

def localityPrivate (I : Run P p S) (v : Plane) (a b : ℝ) : Set I.U.Index :=
  {i | (1/(I.n : ℝ)) • I.U.location i ∈ localityTube I v a b}

def translatedRecord (z : ℤ × ℤ) (r : LocalRecord) : LocalRecord :=
  ((r.1.1+toPlane z,r.1.2+toPlane z),r.2.map (P1.translateEntry z 0))

theorem measurable_translatedRecord (z : ℤ × ℤ) : Measurable (translatedRecord z) := by
  have hc : Continuous (P1.translateEntry z 0) := by unfold P1.translateEntry; fun_prop
  exact (((continuous_fst.fst.add_const _).prodMk (continuous_fst.snd.add_const _)).prodMk
    ((continuous_list_map _ hc).comp continuous_snd)).measurable

theorem measurable_world_record_of_support (I : Run P p S) {v : Plane} {radius : ℝ}
    (R : AdmissibleRoad P I.n I.plan.g.frame v radius I.U) (T : Set Edge) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (z : ℤ × ℤ) (a b : ℝ) (hab : a ≤ b)
    (J : Set I.Coord)
    (hE : ∀ e ∈ localityEdges I v a b, World.environmentCoordinate T w (Bridge.edgeShift z e) ∈ J)
    (hJ : ∀ i ∈ localityPrivate I v a b, (.inr (.inl (r,I.U.shift z i)) : I.Coord) ∈ J) :
    Measurable[World.observation J] (World.record R T w r z a b hab) := by
  let : MeasurableSpace I.Ω := World.observation J
  let := I.U.sampleMeasurable
  let E := localityEdges I v a b
  let V := localityPrivate I v a b
  let obs := fun q : Config × (I.U.Index → I.U.Sample) =>
    ((fun e : E => q.1 e.val),fun i : V => q.2 i.val)
  have he : Measurable (fun ω : I.Ω => fun e : E => (World.input T w r z ω).1 e.val) := by
    apply measurable_pi_iff.mpr
    intro e
    have hc := World.measurable_coordinate (hE e.val e.property)
    change @Measurable I.Ω ℝ≥0 (World.observation J) inferInstance
      (fun ω => ω (World.environmentCoordinate T w (Bridge.edgeShift z e.val))) at hc
    simpa only [World.input,inputShift,Shape.shift_apply_apply,World.environment] using hc
  have hv : Measurable (fun ω : I.Ω => fun i : V => (World.input T w r z ω).2 i.val) := by
    apply measurable_pi_iff.mpr
    intro i
    exact World.measurable_coordinate (hJ i.val i.property)
  have hin : Measurable[World.observation J,MeasurableSpace.comap obs inferInstance]
      (World.input (U := I.U) T w r z) := measurable_comap_iff.mpr (he.prodMk hv)
  have hr := (R.locality a b hab).comp hin
  rw [← (BorelSpace.measurable_eq (α := LocalRecord))] at hr
  have ht := (measurable_translatedRecord z).comp hr
  have heq : World.record R T w r z a b hab = fun ω =>
      translatedRecord z (roadRecord (R.rule (World.input T w r z ω)) a b hab) := by
    funext ω
    exact P1.roadRecord_translate _ z a b hab
  rw [heq]
  exact ht

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
