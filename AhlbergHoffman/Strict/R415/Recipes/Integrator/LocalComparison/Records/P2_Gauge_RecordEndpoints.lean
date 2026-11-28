/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Records.P1_Coding_MarkedCost

/-! # First-cut costs computed without selecting an absolute occurrence

Two records ending at the same last cut give the primitive at the first
cut of the second record, relative to the first record's integer origin.
The entire terminal pause is kept in both records and cancels.
-/

@[expose] public noncomputable section

open Set List MeasureTheory

namespace AhlbergHoffman.Strict.R415.P2

def lastRecordMark (xs : List P1.RoadEntry) : P1.RecordMark := (xs.length-1,1)

theorem measurable_lastRecordMark : Measurable lastRecordMark := by
  have hl : Measurable (fun xs : List P1.RoadEntry => xs.length) :=
    (continuous_iff_continuousAt.mpr List.continuousAt_length).measurable
  exact ((measurable_of_countable (fun n : ℕ => n-1)).comp hl).prodMk measurable_const

theorem roadRecord_length_pos (R : ParametrizedWalk) {a b : ℝ} (hab : a < b) :
    0 < (roadRecord R a b hab.le).2.length := by
  rw [P1.roadRecord_length R hab]
  have hp := Int.floor_lt_ceil_of_lt (P1.cutParameter_lt_lastParameter R hab)
  dsimp only [P1.portionLength]
  omega

theorem first_record_mark_parameter (R : ParametrizedWalk) (a b : ℝ) :
    P1.recordMarkParameter R a b (0,0) = cutParameter R a := by
  simp only [P1.recordMarkParameter,P1.occurrenceLeft,P1.occurrenceIndex,
    Nat.cast_zero,add_zero,show ((0 : unitInterval) : ℝ) = 0 from rfl,zero_mul,
    max_eq_left (Int.floor_le _)]

theorem last_record_mark_parameter (R : ParametrizedWalk) {a b : ℝ} (hab : a < b) :
    P1.recordMarkParameter R a b (lastRecordMark (roadRecord R a b hab.le).2) = P1.lastParameter R b := by
  let N := (roadRecord R a b hab.le).2.length
  have hp : 0 < N := roadRecord_length_pos R hab
  have hN : (N : ℤ) = ⌈P1.lastParameter R b⌉-⌊cutParameter R a⌋ := by
    dsimp only [N]
    rw [P1.roadRecord_length R hab]
    exact P1.portionLength_cast (P1.cutParameter_lt_lastParameter R hab)
  have hi : ⌊cutParameter R a⌋+((N-1 : ℕ) : ℤ)+1 = ⌈P1.lastParameter R b⌉ := by omega
  have hi' : ((⌊cutParameter R a⌋ : ℤ) : ℝ)+(N-1 : ℕ)+1 = (⌈P1.lastParameter R b⌉ : ℤ) := by
    exact_mod_cast hi
  change P1.occurrenceLeft (R,cutParameter R a,P1.lastParameter R b) (N-1)+(1 : ℝ)*
    (P1.occurrenceRight (R,cutParameter R a,P1.lastParameter R b) (N-1)-
      P1.occurrenceLeft (R,cutParameter R a,P1.lastParameter R b) (N-1)) = _
  rw [one_mul,add_sub_cancel]
  simp only [P1.occurrenceRight,P1.occurrenceIndex,Int.cast_add,Int.cast_natCast]
  rw [hi',min_eq_left (Int.le_ceil _)]

/-- The physical cost from the first cut to the last cut of one record. -/
def recordIntervalCost (ω : Config) (xs : List P1.RoadEntry) : ℝ :=
  P1.recordMarkPrimitive ω xs (lastRecordMark xs)-P1.recordMarkPrimitive ω xs (0,0)

theorem recordIntervalCost_eq (ω : Config) (R : ParametrizedWalk) {a b : ℝ} (hab : a < b) :
    recordIntervalCost ω (roadRecord R a b hab.le).2 =
      Roads.interpolateSequence (Roads.costPrimitive ω R) (P1.lastParameter R b)-
      Roads.interpolateSequence (Roads.costPrimitive ω R) (cutParameter R a) := by
  have hp := roadRecord_length_pos R hab
  rw [recordIntervalCost,P1.recordMarkPrimitive_roadRecord ω R hab _ (by dsimp only [lastRecordMark]; omega),
    P1.recordMarkPrimitive_roadRecord ω R hab _ hp,last_record_mark_parameter R hab,first_record_mark_parameter]
  ring

def recordCutPrimitive (ω : Config) (whole after : List P1.RoadEntry) : ℝ :=
  P1.recordMarkPrimitive ω whole (lastRecordMark whole)-recordIntervalCost ω after

theorem recordCutPrimitive_eq (ω : Config) (R : ParametrizedWalk) {a b t : ℝ}
    (hab : a < b) (ht : t < b) :
    recordCutPrimitive ω (roadRecord R a b hab.le).2 (roadRecord R t b ht.le).2 =
      Roads.interpolateSequence (Roads.costPrimitive ω R) (cutParameter R t)-
      Roads.costPrimitive ω R ⌊cutParameter R a⌋ := by
  rw [recordCutPrimitive,P1.recordMarkPrimitive_roadRecord ω R hab _ (by
    have hp := roadRecord_length_pos R hab
    dsimp only [lastRecordMark]; omega),last_record_mark_parameter R hab,recordIntervalCost_eq ω R ht]
  ring

theorem measurable_recordCutPrimitive {Ω : Type*} [MeasurableSpace Ω]
    (obs : Ω → Config) (ho : Measurable obs) (xs ys : Ω → List P1.RoadEntry)
    (hx : Measurable xs) (hy : Measurable ys) :
    Measurable (fun ω => recordCutPrimitive (obs ω) (xs ω) (ys ω)) := by
  have hxl := measurable_lastRecordMark.comp hx
  have hyl := measurable_lastRecordMark.comp hy
  exact (P1.measurable_recordMarkPrimitive.comp ((ho.prodMk hx).prodMk hxl)).sub
    ((P1.measurable_recordMarkPrimitive.comp ((ho.prodMk hy).prodMk hyl)).sub
      (P1.measurable_recordMarkPrimitive.comp ((ho.prodMk hy).prodMk measurable_const)))

theorem recordCutPrimitive_congr (ω ω' : Config) (xs ys : List P1.RoadEntry)
    (hxs : 0 < xs.length) (hys : 0 < ys.length)
    (hx : ∀ e ∈ xs, P1.labelWeight ω e.1 = P1.labelWeight ω' e.1)
    (hy : ∀ e ∈ ys, P1.labelWeight ω e.1 = P1.labelWeight ω' e.1) :
    recordCutPrimitive ω xs ys = recordCutPrimitive ω' xs ys := by
  rw [recordCutPrimitive,recordCutPrimitive,recordIntervalCost,recordIntervalCost,
    P1.recordMarkPrimitive_congr ω ω' xs (lastRecordMark xs) (by dsimp only [lastRecordMark]; omega) hx,
    P1.recordMarkPrimitive_congr ω ω' ys (lastRecordMark ys) (by dsimp only [lastRecordMark]; omega) hy,
    P1.recordMarkPrimitive_congr ω ω' ys (0,0) hys hy]

end AhlbergHoffman.Strict.R415.P2
