/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Records.P1_Coding_RecordCost
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Records.P1_Network_RealCost

/-! # Local fractional marks and their actual signed costs

A prescribed local
mark is an entry position and a fraction of its retained piece. It
uses the full stored boundary fractions, including cropped entries.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical

namespace AhlbergHoffman.Strict.R415.P1

abbrev RecordMark := ℕ × unitInterval

theorem measurable_recordEntry_joint : Measurable (fun x : List RoadEntry × ℕ => recordEntry x.1 x.2) :=
  measurable_from_prod_countable_left measurable_recordEntry

def markFraction (xs : List RoadEntry) (m : RecordMark) : ℝ :=
  (recordEntry xs m.1).2.1.1+(m.2 : ℝ)*((recordEntry xs m.1).2.1.2-(recordEntry xs m.1).2.1.1)

def recordMarkPoint (xs : List RoadEntry) (m : RecordMark) : Plane :=
  (1-markFraction xs m) • toPlane (recordEntry xs m.1).1.1+
    markFraction xs m • toPlane (recordEntry xs m.1).1.2

def recordMarkPrimitive (ω : Config) (xs : List RoadEntry) (m : RecordMark) : ℝ :=
  labelPrefixCost ω (entryLabels xs) m.1+markFraction xs m*labelWeight ω (recordEntry xs m.1).1

theorem measurable_markFraction : Measurable (fun x : List RoadEntry × RecordMark => markFraction x.1 x.2) := by
  have hl : Measurable (fun x : List RoadEntry × RecordMark => recordEntry x.1 x.2.1) :=
    measurable_recordEntry_joint.comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have ht : Measurable (fun x : List RoadEntry × RecordMark => (x.2.2 : ℝ)) :=
    measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)
  exact (measurable_fst.comp (measurable_fst.comp (measurable_snd.comp hl))).fun_add
    (ht.fun_mul ((measurable_snd.comp (measurable_fst.comp (measurable_snd.comp hl))).fun_sub
      (measurable_fst.comp (measurable_fst.comp (measurable_snd.comp hl)))))

theorem measurable_recordMarkPoint : Measurable (fun x : List RoadEntry × RecordMark => recordMarkPoint x.1 x.2) := by
  have hl : Measurable (fun x : List RoadEntry × RecordMark => recordEntry x.1 x.2.1) :=
    measurable_recordEntry_joint.comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have h0 := (measurable_of_countable toPlane).comp (measurable_fst.comp (measurable_fst.comp hl))
  have h1 := (measurable_of_countable toPlane).comp (measurable_snd.comp (measurable_fst.comp hl))
  exact ((measurable_const.fun_sub measurable_markFraction).fun_smul h0).fun_add
    (measurable_markFraction.fun_smul h1)

theorem measurable_recordMarkPrimitive :
    Measurable (fun x : (Config × List RoadEntry) × RecordMark => recordMarkPrimitive x.1.1 x.1.2 x.2) := by
  have hx : Measurable (fun x : (Config × List RoadEntry) × RecordMark => (x.1.2,x.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hk : Measurable (fun x : (Config × List RoadEntry) × RecordMark => x.2.1) :=
    measurable_fst.comp measurable_snd
  have hl : Measurable (fun x : (Config × List RoadEntry) × RecordMark => recordEntry x.1.2 x.2.1) :=
    measurable_recordEntry_joint.comp
    ((measurable_snd.comp measurable_fst).prodMk hk)
  exact (measurable_labelPrefixCost.comp ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_entryLabels.comp (measurable_snd.comp measurable_fst)).prodMk hk))).fun_add
      ((measurable_markFraction.comp hx).fun_mul
        (measurable_labelWeight.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp hl))))

def recordMarkParameter (R : ParametrizedWalk) (a b : ℝ) (m : RecordMark) : ℝ :=
  occurrenceLeft (R,cutParameter R a,lastParameter R b) m.1+
    (m.2 : ℝ)*(occurrenceRight (R,cutParameter R a,lastParameter R b) m.1-
      occurrenceLeft (R,cutParameter R a,lastParameter R b) m.1)

theorem recordMarkParameter_bounds (R : ParametrizedWalk) {a b : ℝ} (hab : a < b)
    (m : RecordMark) (hm : m.1 < (roadRecord R a b hab.le).2.length) :
    ((⌊cutParameter R a⌋+(m.1 : ℤ) : ℤ) : ℝ) ≤ recordMarkParameter R a b m ∧
      recordMarkParameter R a b m ≤ ((⌊cutParameter R a⌋+(m.1 : ℤ) : ℤ) : ℝ)+1 := by
  rw [roadRecord_length R hab] at hm
  have hp := occurrence_positive R (cutParameter_lt_lastParameter R hab) m.1 hm
  have hL : ((⌊cutParameter R a⌋+(m.1 : ℤ) : ℤ) : ℝ) ≤ occurrenceLeft (R,cutParameter R a,lastParameter R b) m.1 :=
    le_max_right _ _
  have hU : occurrenceRight (R,cutParameter R a,lastParameter R b) m.1 ≤
      ((⌊cutParameter R a⌋+(m.1 : ℤ) : ℤ) : ℝ)+1 := min_le_right _ _
  dsimp only [recordMarkParameter]
  have ht0 := mul_nonneg m.2.2.1 (sub_nonneg.mpr hp.le)
  have ht1 := mul_le_mul_of_nonneg_right m.2.2.2 (sub_nonneg.mpr hp.le)
  constructor <;> linarith only [hL,hU,ht0,ht1]

theorem markFraction_roadRecord (R : ParametrizedWalk) {a b : ℝ} (hab : a < b)
    (m : RecordMark) (hm : m.1 < (roadRecord R a b hab.le).2.length) :
    markFraction (roadRecord R a b hab.le).2 m =
      recordMarkParameter R a b m-((⌊cutParameter R a⌋+(m.1 : ℤ) : ℤ) : ℝ) := by
  rw [roadRecord_length R hab] at hm
  rw [markFraction,recordEntry_roadRecord R hab m.1 hm]
  dsimp only [occurrenceEntry,recordMarkParameter,occurrenceIndex]
  ring

theorem recordMarkPrimitive_roadRecord (ω : Config) (R : ParametrizedWalk) {a b : ℝ} (hab : a < b)
    (m : RecordMark) (hm : m.1 < (roadRecord R a b hab.le).2.length) :
    recordMarkPrimitive ω (roadRecord R a b hab.le).2 m =
      Roads.interpolateSequence (Roads.costPrimitive ω R) (recordMarkParameter R a b m)-
        Roads.costPrimitive ω R ⌊cutParameter R a⌋ := by
  rw [recordMarkPrimitive,labelPrefixCost_roadRecord ω R hab _ hm.le,markFraction_roadRecord R hab m hm,
    recordEntry_labelWeight ω R hab m.1 hm,
    Roads.interpolateSequence_on_interval _ (⌊cutParameter R a⌋+(m.1 : ℤ)) (recordMarkParameter_bounds R hab m hm)]
  rw [Roads.costPrimitive,Roads.integerPrimitive_add_one]
  change _ = (1-_) * Roads.costPrimitive ω R _+_*(Roads.costPrimitive ω R _+_)-_
  simp only [Roads.costPrimitive]
  ring

theorem walkPoint_on_unit_interval (R : ParametrizedWalk) (k : ℤ) {u : ℝ}
    (hu : u ∈ Icc (k : ℝ) ((k : ℝ)+1)) :
    walkPoint R u = (1-(u-k)) • toPlane (R.1.1 k)+(u-k) • toPlane (R.1.1 (k+1)) := by
  by_cases he : u = (k : ℝ)+1
  · rw [he]
    have hh := Roads.walkPoint_int R (k+1)
    simp only [Int.cast_add,Int.cast_one] at hh
    rw [hh]
    simp only [add_sub_cancel_left,sub_self,zero_smul,one_smul,zero_add]
  · have hf : ⌊u⌋ = k := Int.floor_eq_iff.mpr ⟨hu.1,lt_of_le_of_ne hu.2 he⟩
    rw [walkPoint,hf]

theorem recordMarkPoint_roadRecord (R : ParametrizedWalk) {a b : ℝ} (hab : a < b)
    (m : RecordMark) (hm : m.1 < (roadRecord R a b hab.le).2.length) :
    recordMarkPoint (roadRecord R a b hab.le).2 m = walkPoint R (recordMarkParameter R a b m) := by
  rw [recordMarkPoint,markFraction_roadRecord R hab m hm,
    walkPoint_on_unit_interval R _ (recordMarkParameter_bounds R hab m hm)]
  have hm' := hm
  rw [roadRecord_length R hab] at hm'
  rw [recordEntry_roadRecord R hab m.1 hm']
  rfl

theorem recordMarkPrimitive_congr (ω ω' : Config) (xs : List RoadEntry) (m : RecordMark)
    (hm : m.1 < xs.length) (hweights : ∀ e ∈ xs, labelWeight ω e.1 = labelWeight ω' e.1) :
    recordMarkPrimitive ω xs m = recordMarkPrimitive ω' xs m := by
  have hlookup : recordEntry xs m.1 ∈ xs := by
    rw [recordEntry_eq_getElem xs m.1 hm]
    exact List.getElem_mem hm
  have hlabels : ∀ p ∈ entryLabels xs, labelWeight ω p = labelWeight ω' p := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
    exact hweights e he
  rw [recordMarkPrimitive,recordMarkPrimitive,labelPrefixCost_congr ω ω' _ _ hlabels,hweights _ hlookup]

end AhlbergHoffman.Strict.R415.P1
