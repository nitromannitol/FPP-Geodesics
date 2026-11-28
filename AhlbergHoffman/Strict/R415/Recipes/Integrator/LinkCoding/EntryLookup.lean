/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.Portion

/-! # Measurable finite-record lookup

Lookup is used only
at positions explicitly bounded by the record length in the selectors.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.RecordData

open AhlbergHoffman.Strict.R415.P1

theorem continuous_list_getD {X : Type*} [TopologicalSpace X] (x₀ : X) (k : ℕ) :
    Continuous (fun xs : List X => xs[k]?.getD x₀) := by
  induction k with
  | zero =>
    apply continuous_iff_continuousAt.mpr
    intro xs
    cases xs with
    | nil => rw [ContinuousAt,nhds_nil]; exact tendsto_pure_nhds _ _
    | cons x xs =>
      rw [ContinuousAt,List.tendsto_cons_iff]
      exact tendsto_fst
  | succ k ih =>
    apply continuous_iff_continuousAt.mpr
    intro xs
    cases xs with
    | nil => rw [ContinuousAt,nhds_nil]; exact tendsto_pure_nhds _ _
    | cons x xs =>
      rw [ContinuousAt,List.tendsto_cons_iff]
      exact Filter.Tendsto.comp ih.continuousAt tendsto_snd

def recordEntry (xs : List RoadEntry) (k : ℕ) : RoadEntry := xs[k]?.getD default

theorem measurable_recordEntry (k : ℕ) : Measurable (fun xs => recordEntry xs k) :=
  (continuous_list_getD (default : RoadEntry) k).measurable

theorem recordEntry_eq_getElem (xs : List RoadEntry) (k : ℕ) (hk : k < xs.length) :
    recordEntry xs k = xs[k] := by
  simp only [recordEntry,List.getElem?_eq_getElem hk,Option.getD_some]

theorem recordEntry_roadRecord (R : ParametrizedWalk) {a b : ℝ} (hab : a < b)
    (k : ℕ) (hk : k < portionLength (cutParameter R a) (lastParameter R b)) :
    recordEntry (roadRecord R a b hab.le).2 k =
      occurrenceEntry (R,cutParameter R a,lastParameter R b) k := by
  rw [roadRecord_eq_occurrenceRecord,recordEntry_eq_getElem _ k
    (by rw [occurrenceRecord_length R (cutParameter_lt_lastParameter R hab)]; exact hk)]
  exact occurrenceRecord_getElem R (cutParameter_lt_lastParameter R hab) k hk

theorem roadRecord_length (R : ParametrizedWalk) {a b : ℝ} (hab : a < b) :
    (roadRecord R a b hab.le).2.length = portionLength (cutParameter R a) (lastParameter R b) := by
  rw [roadRecord_eq_occurrenceRecord,occurrenceRecord_length R (cutParameter_lt_lastParameter R hab)]

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.RecordData
