/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.WindowVertices
public import AhlbergHoffman.Strict.Roads.CornerMeeting

/-! # Corner vertices selected from the two local finite records

Select the first common physical
vertex in the first record's traversal order. This deterministic local tie
rule retains repeated traversals; its existence is proved from planarity.
The option is empty precisely when the two finite vertex lists are disjoint.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace AhlbergHoffman.Strict.Roads

open R415.P1

local instance cornerSelectionCountableSIPath : Countable SIPath := countable_siPath
local instance cornerSelectionMeasurableSIPath : MeasurableSpace SIPath := ⊤
local instance cornerSelectionMeasurableOptionVertex : MeasurableSpace (Option (ℤ × ℤ)) := ⊤

theorem measurable_recordWalk {α : Type*} [MeasurableSpace α]
    {R : α → ParametrizedWalk} {a b : ℝ} (hab : a < b)
    (hR : Measurable (fun q => roadRecord (R q) a b hab.le)) :
    Measurable (fun q => recordWalk (R q) a b) :=
  measurable_to_countable' (measurableSet_recordWalk_fibre hab hR)

def firstCommonVertex (p q : SIPath) : Option (ℤ × ℤ) :=
  p.walk.support.find? (fun v => decide (v ∈ q.walk.support))

theorem firstCommonVertex_spec {p q : SIPath} {v : ℤ × ℤ}
    (h : firstCommonVertex p q = some v) : v ∈ p.walk.support ∧ v ∈ q.walk.support := by
  change p.walk.support.find? (fun v => decide (v ∈ q.walk.support)) = some v at h
  exact ⟨List.mem_of_find?_eq_some h,
    of_decide_eq_true (List.find?_some (p := fun v => decide (v ∈ q.walk.support)) h)⟩

theorem exists_firstCommonVertex {p q : SIPath}
    (h : ∃ v, v ∈ p.walk.support ∧ v ∈ q.walk.support) :
    ∃ v, firstCommonVertex p q = some v := by
  have hh : (firstCommonVertex p q).isSome := by
    exact List.find?_isSome.mpr (by simpa only [decide_eq_true_eq] using h)
  exact Option.isSome_iff_exists.mp hh

/-- Both inputs are literal closed-window records of the incident roads. -/
def cornerVertex (R S : ParametrizedWalk) (a b c d : ℝ) : Option (ℤ × ℤ) :=
  firstCommonVertex (recordWalk R a b) (recordWalk S c d)

theorem measurable_cornerVertex {α : Type*} [MeasurableSpace α]
    {R S : α → ParametrizedWalk} {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hR : Measurable (fun q => roadRecord (R q) a b hab.le))
    (hS : Measurable (fun q => roadRecord (S q) c d hcd.le)) :
    Measurable (fun q => cornerVertex (R q) (S q) a b c d) :=
  (measurable_of_countable (fun pq : SIPath × SIPath => firstCommonVertex pq.1 pq.2)).comp
    ((measurable_recordWalk hab hR).prodMk (measurable_recordWalk hcd hS))

theorem cornerVertex_eq_of_records_eq {R S R' S' : ParametrizedWalk}
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hR : roadRecord R a b hab.le = roadRecord R' a b hab.le)
    (hS : roadRecord S c d hcd.le = roadRecord S' c d hcd.le) :
    cornerVertex R S a b c d = cornerVertex R' S' a b c d := by
  unfold cornerVertex
  rw [recordWalk_eq_of_record_eq hab hR, recordWalk_eq_of_record_eq hcd hS]

theorem exists_cornerVertex_of_windowMeeting (R S : ParametrizedWalk)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : ∃ i j, windowMeeting a b c d (R, S) i j) :
    ∃ v, cornerVertex R S a b c d = some v := by
  obtain ⟨i, j, hi0, hi1, hj0, hj1, hij⟩ := h
  apply exists_firstCommonVertex
  exact ⟨R.1.1 i, mem_recordWalk_support_of_clock R hab i ⟨hi0, hi1⟩,
    hij ▸ mem_recordWalk_support_of_clock S hcd j ⟨hj0, hj1⟩⟩

theorem exists_cornerVertex {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f)
    (R S : ParametrizedWalk) {n r : ℝ} (hn : 0 < n) (hr : 0 ≤ r) (col row : ℝ)
    (hR : ∀ u : ℝ, ‖g.frame ((1 / n) • walkPoint R u -
      (row • directionB g + R.1.2 u • directionA g))‖ ≤ r)
    (hS : ∀ u : ℝ, ‖g.frame ((1 / n) • walkPoint S u -
      (col • directionA g + S.1.2 u • directionB g))‖ ≤ r) :
    ∃ v, cornerVertex R S (col - 4*r) (col + 4*r) (row - 4*r) (row + 4*r) = some v := by
  exact exists_cornerVertex_of_windowMeeting R S (by linarith only [hr])
    (by linarith only [hr]) (exists_cornerMeeting g R S hn col row hR hS)

end AhlbergHoffman.Strict.Roads
