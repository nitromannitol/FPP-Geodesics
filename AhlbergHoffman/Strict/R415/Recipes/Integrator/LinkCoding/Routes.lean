/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkBounds

/-! # Finite ordered edge descriptions of fractional physical routes

Every physical
traversal retains its oriented edge and both fractions. Internal endpoints
are not rounded, and repeated traversals are not discarded.
-/

@[expose] public noncomputable section

open Set
open scoped Classical NNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding

theorem get_eq_ofFn {A : Type*} {ss : List A} {n : ℕ} {f : Fin n → A}
    (h : ss = List.ofFn f) (i : Fin ss.length) :
    ss.get i = f (Fin.cast (by rw [h, List.length_ofFn]) i) := by
  subst ss
  exact List.get_ofFn f i

/-- An oriented nearest-neighbor lattice edge. -/
abbrev OrientedEdge := {e : (ℤ × ℤ) × (ℤ × ℤ) // grid.Adj e.1 e.2}

/-- Geometric point at a fraction of an oriented edge. -/
def edgePoint (e : OrientedEdge) (t : unitInterval) : MetricGraphPoint :=
  ⟨(1 - (t : ℝ)) • toPlane e.val.1 + (t : ℝ) • toPlane e.val.2,
    e.val.1, e.val.2, e.property,
    by simpa only [AffineMap.lineMap_apply_module] using
      lineMap_mem_segment ℝ (toPlane e.val.1) (toPlane e.val.2) t.property⟩

/-- The two endpoint fractions of one physical step. -/
abbrev StepDescription := OrientedEdge × unitInterval × unitInterval

def StepDescription.start (s : StepDescription) : MetricGraphPoint := edgePoint s.1 s.2.1

def StepDescription.finish (s : StepDescription) : MetricGraphPoint := edgePoint s.1 s.2.2

def StepDescription.step (s : StepDescription) : MetricGraphStep s.start s.finish where
  startVertex := s.1.val.1
  endVertex := s.1.val.2
  adjacent := s.1.property
  startFraction := s.2.1
  endFraction := s.2.2
  start_eq := rfl
  end_eq := rfl

def StepDescription.cost (s : StepDescription) (env : Config) : ℝ≥0 :=
  metricGraphStepCost env s.step

/-- Compatibility tests all intervening endpoints, including an empty route. -/
def Compatible : MetricGraphPoint → MetricGraphPoint → List StepDescription → Prop
  | x, y, [] => x = y
  | x, y, s :: ss => x = s.start ∧ Compatible s.finish y ss

/-- A compatible finite description gives an actual metric-graph walk. -/
def realize {x y : MetricGraphPoint} (ss : List StepDescription)
    (h : Compatible x y ss) : MetricGraphWalk x y :=
  match ss with
  | [] => h ▸ MetricGraphWalk.nil x
  | s :: rest => h.1 ▸ MetricGraphWalk.cons s.step (realize rest h.2)

theorem cost_realize {x y : MetricGraphPoint} (ss : List StepDescription)
    (h : Compatible x y ss) (env : Config) :
    metricGraphWalkCost env (realize ss h) = (ss.map (fun s => s.cost env)).sum := by
  induction ss generalizing x with
  | nil =>
    change x = y at h
    subst y
    rfl
  | cons s rest ih =>
    rcases h with ⟨hx, ht⟩
    subst x
    change s.cost env + metricGraphWalkCost env (realize rest ht) = _
    rw [ih]
    rfl

theorem segments_realize {x y : MetricGraphPoint} (ss : List StepDescription)
    (h : Compatible x y ss) :
    Links.segments (realize ss h) = ss.map (fun s => (s.start.val, s.finish.val)) := by
  induction ss generalizing x with
  | nil =>
    change x = y at h
    subst y
    rfl
  | cons s rest ih =>
    rcases h with ⟨hx, ht⟩
    subst x
    change (s.start.val, s.finish.val) :: Links.segments (realize rest ht) = _
    rw [ih]
    rfl

/-- Exact description of a supplied walk, with no positivity or simplicity assumption. -/
def describe : {x y : MetricGraphPoint} → MetricGraphWalk x y → List StepDescription
  | _, _, .nil _ => []
  | _, _, .cons s rest =>
    (⟨(s.startVertex, s.endVertex), s.adjacent⟩, s.startFraction, s.endFraction) :: describe rest

theorem compatible_describe {x y : MetricGraphPoint} (r : MetricGraphWalk x y) :
    Compatible x y (describe r) := by
  induction r with
  | nil => rfl
  | @cons x y z s rest ih =>
    have hs : StepDescription.start (⟨(s.startVertex, s.endVertex), s.adjacent⟩,
        s.startFraction, s.endFraction) = x :=
      Subtype.ext s.start_eq.symm
    have ht : StepDescription.finish (⟨(s.startVertex, s.endVertex), s.adjacent⟩,
        s.startFraction, s.endFraction) = y :=
      Subtype.ext s.end_eq.symm
    change x = _ ∧ Compatible _ z (describe rest)
    exact ⟨hs.symm, ht.symm ▸ ih⟩

theorem cost_describe {x y : MetricGraphPoint} (r : MetricGraphWalk x y) (env : Config) :
    ((describe r).map (fun s => s.cost env)).sum = metricGraphWalkCost env r := by
  induction r with
  | nil => rfl
  | cons s rest ih =>
    exact congrArg (fun z => metricGraphStepCost env s + z) ih

theorem segments_describe {x y : MetricGraphPoint} (r : MetricGraphWalk x y) :
    (describe r).map (fun s => (s.start.val, s.finish.val)) = Links.segments r := by
  induction r with
  | nil => rfl
  | @cons x y z s rest ih =>
    change (_, _) :: (describe rest).map _ = (x.val, y.val) :: Links.segments rest
    rw [ih]
    congr 2
    · exact s.start_eq.symm
    · exact s.end_eq.symm

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding
