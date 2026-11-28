/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.RecordEdges
public import AhlbergHoffman.Strict.Interfaces.SI
public import AhlbergHoffman.Strict.Roads.LocalRecordEquality
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-! # Measurable physical finite walks from local records

The endpoints and every traversal
are recovered from the record; no absolute occurrence index is selected.
-/

@[expose] public noncomputable section

open MeasureTheory SimpleGraph Filter
open scoped Topology

namespace AhlbergHoffman.Strict.Roads

open R415.P1

theorem continuous_list_map {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} (hf : Continuous f) : Continuous (List.map f) := by
  apply continuous_iff_continuousAt.2
  apply List.tendsto_nhds
  · exact tendsto_pure_nhds _ _
  · intro l a ih
    exact (Filter.Tendsto.comp hf.continuousAt tendsto_fst).cons
      (Filter.Tendsto.comp ih tendsto_snd)

theorem siPath_support_injective : Function.Injective (fun p : SIPath => p.walk.support) := by
  rintro ⟨u, v, p⟩ ⟨u', v', q⟩ heq
  have hu : u = u' := by
    have hh := congrArg (fun l : List (ℤ × ℤ) => l.headD 0) heq
    cases p <;> cases q <;> exact hh
  have hv : v = v' := by
    have hh := congrArg (fun l : List (ℤ × ℤ) => l.getLast?) heq
    simpa only [List.getLast?_eq_some_getLast p.support_ne_nil,
      List.getLast?_eq_some_getLast q.support_ne_nil,
      Walk.getLast_support, Option.some.injEq] using hh
  subst u'
  subst v'
  have hpq := Walk.support_injective heq
  cases hpq
  rfl

theorem countable_siPath : Countable SIPath := siPath_support_injective.countable

/-- A list of directed edges determines the complete vertex list when nonempty. -/
def verticesOfEdges (es : List ((ℤ × ℤ) × (ℤ × ℤ))) : List (ℤ × ℤ) :=
  match es with
  | [] => []
  | e :: es => e.1 :: e.2 :: es.map Prod.snd

theorem verticesOfEdges_darts {u v : ℤ × ℤ} (p : grid.Walk u v)
    (hp : 0 < p.length) : verticesOfEdges (p.darts.map Dart.toProd) = p.support := by
  cases p with
  | nil => simp only [Walk.length_nil] at hp; omega
  | cons h p =>
    simp only [Walk.darts_cons, List.map_cons, verticesOfEdges, List.map_map,
      Walk.support_cons]
    exact congrArg (fun l => _ :: l) p.cons_map_snd_darts

/-- The finite walk containing all complete edges meeting a nondegenerate window. -/
def recordWalk (R : ParametrizedWalk) (a b : ℝ) : SIPath :=
  ⟨_, _, windowWalk R (cutParameter R a) (lastParameter R b)⟩

def recordVertices (rec : (Plane × Plane) × List RoadEntry) : List (ℤ × ℤ) :=
  verticesOfEdges (rec.2.map Prod.fst)

theorem recordWalk_support (R : ParametrizedWalk) {a b : ℝ} (hab : a < b) :
    (recordWalk R a b).walk.support = recordVertices (roadRecord R a b hab.le) := by
  unfold recordVertices
  rw [roadRecord_edges R hab]
  apply (verticesOfEdges_darts _ _).symm
  change 0 < (occurrenceWalk R _ _).length
  rw [occurrenceWalk_length]
  have hfc := Int.floor_lt_ceil_of_lt (cutParameter_lt_lastParameter R hab)
  omega

theorem measurable_recordVertices : Measurable[inferInstance, borel _] recordVertices := by
  let : MeasurableSpace (List ((ℤ × ℤ) × (ℤ × ℤ))) := borel _
  let : BorelSpace (List ((ℤ × ℤ) × (ℤ × ℤ))) := ⟨rfl⟩
  let : MeasurableSpace (List (ℤ × ℤ)) := borel _
  let : BorelSpace (List (ℤ × ℤ)) := ⟨rfl⟩
  exact (measurable_of_countable verticesOfEdges).comp
    ((continuous_list_map continuous_fst).measurable.comp measurable_snd)

theorem recordWalk_eq_of_record_eq {R S : ParametrizedWalk} {a b : ℝ} (hab : a < b)
    (heq : roadRecord R a b hab.le = roadRecord S a b hab.le) :
    recordWalk R a b = recordWalk S a b := by
  apply siPath_support_injective
  change (recordWalk R a b).walk.support = (recordWalk S a b).walk.support
  rw [recordWalk_support R hab, recordWalk_support S hab, heq]

theorem measurableSet_recordWalk_fibre {α : Type*} [MeasurableSpace α]
    {R : α → ParametrizedWalk} {a b : ℝ} (hab : a < b)
    (hR : Measurable (fun q => roadRecord (R q) a b hab.le)) (p : SIPath) :
    MeasurableSet {q | recordWalk (R q) a b = p} := by
  let : MeasurableSpace (List (ℤ × ℤ)) := borel _
  let : BorelSpace (List (ℤ × ℤ)) := ⟨rfl⟩
  have heq : {q | recordWalk (R q) a b = p} =
      (fun q => recordVertices (roadRecord (R q) a b hab.le)) ⁻¹' {p.walk.support} := by
    ext q
    change recordWalk (R q) a b = p ↔
      recordVertices (roadRecord (R q) a b hab.le) = p.walk.support
    rw [← recordWalk_support (R q) hab]
    exact ⟨fun h => congrArg (fun p : SIPath => p.walk.support) h,
      fun h => siPath_support_injective h⟩
  rw [heq]
  exact (measurable_recordVertices.comp hR) (measurableSet_singleton _)

end AhlbergHoffman.Strict.Roads
