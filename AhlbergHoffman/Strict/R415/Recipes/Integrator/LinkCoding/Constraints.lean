/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.Routes
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.Compact
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.FunProp

/-! # Closed constraints for the full fractional crossing class

A finite route's
geometric data comprise two nominal clock differences, its attachment
points and all ordered segment endpoints. The original continuum band,
strip and all-pairs conditions define a closed set of these data.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical NNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding

/-- Continuous zero test for a closed set, including the empty set. -/
def closedSetTest {E : Type*} [PseudoMetricSpace E] (s : Set E) : E → ℝ :=
  if s.Nonempty then fun x => Metric.infDist x s else fun _ => 1

theorem continuous_closedSetTest {E : Type*} [PseudoMetricSpace E] (s : Set E) :
    Continuous (closedSetTest s) := by
  unfold closedSetTest
  split
  · exact Metric.continuous_infDist_pt s
  · exact continuous_const

theorem closedSetTest_eq_zero_iff {E : Type*} [PseudoMetricSpace E] (s : Set E)
    (hs : IsClosed s) (x : E) : closedSetTest s x = 0 ↔ x ∈ s := by
  unfold closedSetTest
  split_ifs with hn
  · exact (hs.mem_iff_infDist_zero hn).symm
  · simp only [one_ne_zero, false_iff]
    exact fun hx => hn ⟨x, hx⟩

/-- Two wall clock differences, attachment points, and ordered segment endpoints. -/
abbrev RouteState (n : ℕ) := (ℝ × ℝ) × (Plane × Plane) × (Fin n → Plane × Plane)

def stateSegments {n : ℕ} (d : RouteState n) : List (Plane × Plane) := List.ofFn d.2.2

/-- The geometric compatibility predicate also handles the empty route. -/
def Joined : Plane → Plane → List (Plane × Plane) → Prop
  | x, y, [] => x = y
  | x, y, s :: ss => x = s.1 ∧ Joined s.2 y ss

theorem joined_iff_compatible {x y : MetricGraphPoint} (ss : List StepDescription) :
    Joined x.val y.val (ss.map (fun s => (s.start.val, s.finish.val))) ↔
      Compatible x y ss := by
  induction ss generalizing x with
  | nil => exact Subtype.val_inj
  | cons s rest ih =>
    constructor
    · rintro ⟨hx, ht⟩
      exact ⟨Subtype.ext hx, ih.mp ht⟩
    · rintro ⟨hx, ht⟩
      exact ⟨congrArg Subtype.val hx, ih.mpr ht⟩

theorem isClosed_joined {n : ℕ} :
    IsClosed {d : (Plane × Plane) × (Fin n → Plane × Plane) |
      Joined d.1.1 d.1.2 (List.ofFn d.2)} := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero, Joined]
    exact isClosed_eq continuous_fst.fst continuous_fst.snd
  | succ n ih =>
    have ht : Continuous (fun d : (Plane × Plane) × (Fin (n + 1) → Plane × Plane) =>
        (((d.2 0).2, d.1.2), fun i : Fin n => d.2 i.succ)) := by fun_prop
    have hh : IsClosed {d : (Plane × Plane) × (Fin (n + 1) → Plane × Plane) |
        d.1.1 = (d.2 0).1} := isClosed_eq (by fun_prop) (by fun_prop)
    simpa only [List.ofFn_succ, Joined, ofPred_and, preimage_ofPred_eq] using hh.inter (ih.preimage ht)

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}

open AhlbergHoffman.Strict.R415.Integrator

theorem continuous_coordinates (I : Run P p S) (w : WorldKey) : Continuous (Links.coordinates I w) := by
  unfold Links.coordinates
  fun_prop

/-- The literal crossing restrictions as a closed condition on finite data. -/
def AdmissibleState (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ)
    {n : ℕ} (d : RouteState n) : Prop :=
  |d.1.1| ≤ (I.plan.g.s : ℝ) / 25 ∧
  |d.1.2| ≤ (I.plan.g.s : ℝ) / 25 ∧
  Joined d.2.1.1 d.2.1.2 (stateSegments d) ∧
  (∀ x ∈ ({d.2.1.1, d.2.1.2} : Set Plane),
    |(Links.coordinates I w x).2 - row| ≤ (I.plan.g.s : ℝ) / 50) ∧
  (∀ x ∈ ({d.2.1.1, d.2.1.2} : Set Plane),
    (Links.columnCoordinate I w j) * (1 - (I.plan.g.s : ℝ)^2) - (I.plan.g.s : ℝ) / 20 ≤ (Links.coordinates I w x).1 ∧
    (Links.coordinates I w x).1 ≤ ((Links.columnCoordinate I w j) + 1) * (1 - (I.plan.g.s : ℝ)^2) + (I.plan.g.s : ℝ) / 20) ∧
  (Links.coordinates I w d.2.1.1).1 - (I.plan.g.s : ℝ) / 20 ≤ (Links.coordinates I w d.2.1.2).1 ∧
  (∀ (i : Fin n) (θ : unitInterval),
    |(Links.coordinates I w (Links.segmentPoint (d.2.2 i) θ)).2 - row| ≤ (I.plan.g.s : ℝ) / 50) ∧
  (∀ (i : Fin n) (θ : unitInterval),
    (Links.columnCoordinate I w j) * (1 - (I.plan.g.s : ℝ)^2) - (I.plan.g.s : ℝ) / 20 ≤
      (Links.coordinates I w (Links.segmentPoint (d.2.2 i) θ)).1 ∧
    (Links.coordinates I w (Links.segmentPoint (d.2.2 i) θ)).1 ≤
      ((Links.columnCoordinate I w j) + 1) * (1 - (I.plan.g.s : ℝ)^2) + (I.plan.g.s : ℝ) / 20) ∧
  (∀ (i k : Fin n) (θ φ : unitInterval),
    (i.val < k.val ∨ (i = k ∧ θ ≤ φ)) →
    (Links.coordinates I w (Links.segmentPoint (d.2.2 i) θ)).1 - (I.plan.g.s : ℝ) / 20 ≤
      (Links.coordinates I w (Links.segmentPoint (d.2.2 k) φ)).1)

theorem isClosed_setOf_forall {E : Type*} {A : Sort*} [TopologicalSpace E] (r : E → A → Prop)
    (hr : ∀ a, IsClosed {x | r x a}) : IsClosed {x | ∀ a, r x a} := by
  simpa only [ofPred_forall] using isClosed_iInter hr

theorem isClosed_admissibleState (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (n : ℕ) :
    IsClosed {d : RouteState n | AdmissibleState I w j row d} := by
  have hx (x : RouteState n → Plane) (h : Continuous x) : Continuous (fun d => Links.coordinates I w (x d)) :=
    (continuous_coordinates I w).comp h
  have hp (i : Fin n) (θ : unitInterval) :
      Continuous (fun d : RouteState n => Links.coordinates I w (Links.segmentPoint (d.2.2 i) θ)) := by
    apply hx
    unfold Links.segmentPoint
    fun_prop
  have hb (x : RouteState n → Plane) (h : Continuous x) :
      IsClosed {d | |(Links.coordinates I w (x d)).2 - row| ≤ (I.plan.g.s : ℝ) / 50} :=
    isClosed_le (((hx x h).snd.sub continuous_const).abs) continuous_const
  have hs (x : RouteState n → Plane) (h : Continuous x) :
      IsClosed {d | (Links.columnCoordinate I w j) * (1 - (I.plan.g.s : ℝ)^2) - (I.plan.g.s : ℝ) / 20 ≤
        (Links.coordinates I w (x d)).1 ∧ (Links.coordinates I w (x d)).1 ≤
          ((Links.columnCoordinate I w j) + 1) * (1 - (I.plan.g.s : ℝ)^2) + (I.plan.g.s : ℝ) / 20} :=
    (isClosed_le continuous_const (hx x h).fst).inter (isClosed_le (hx x h).fst continuous_const)
  have hendb : IsClosed {d : RouteState n | ∀ x ∈ ({d.2.1.1, d.2.1.2} : Set Plane),
      |(Links.coordinates I w x).2 - row| ≤ (I.plan.g.s : ℝ) / 50} := by
    simpa only [forall_mem_insert, forall_mem_singleton, ← ofPred_and] using
      (hb (fun d => d.2.1.1) (by fun_prop)).inter (hb (fun d => d.2.1.2) (by fun_prop))
  have hends : IsClosed {d : RouteState n | ∀ x ∈ ({d.2.1.1, d.2.1.2} : Set Plane),
      (Links.columnCoordinate I w j) * (1 - (I.plan.g.s : ℝ)^2) - (I.plan.g.s : ℝ) / 20 ≤ (Links.coordinates I w x).1 ∧
      (Links.coordinates I w x).1 ≤ ((Links.columnCoordinate I w j) + 1) * (1 - (I.plan.g.s : ℝ)^2) + (I.plan.g.s : ℝ) / 20} := by
    simpa only [forall_mem_insert, forall_mem_singleton, ← ofPred_and] using
      (hs (fun d => d.2.1.1) (by fun_prop)).inter (hs (fun d => d.2.1.2) (by fun_prop))
  have hband : IsClosed {d : RouteState n | ∀ i θ,
      |(Links.coordinates I w (Links.segmentPoint (d.2.2 i) θ)).2 - row| ≤ (I.plan.g.s : ℝ) / 50} :=
    isClosed_setOf_forall _ fun i => isClosed_setOf_forall _ fun θ =>
      isClosed_le (((hp i θ).snd.sub continuous_const).abs) continuous_const
  have hstrip : IsClosed {d : RouteState n | ∀ i θ,
      (Links.columnCoordinate I w j) * (1 - (I.plan.g.s : ℝ)^2) - (I.plan.g.s : ℝ) / 20 ≤
        (Links.coordinates I w (Links.segmentPoint (d.2.2 i) θ)).1 ∧
      (Links.coordinates I w (Links.segmentPoint (d.2.2 i) θ)).1 ≤
        ((Links.columnCoordinate I w j) + 1) * (1 - (I.plan.g.s : ℝ)^2) + (I.plan.g.s : ℝ) / 20} :=
    isClosed_setOf_forall _ fun i => isClosed_setOf_forall _ fun θ =>
      (isClosed_le continuous_const (hp i θ).fst).inter (isClosed_le (hp i θ).fst continuous_const)
  have hdraw : IsClosed {d : RouteState n | ∀ i k θ φ,
      (i.val < k.val ∨ (i = k ∧ θ ≤ φ)) →
      (Links.coordinates I w (Links.segmentPoint (d.2.2 i) θ)).1 - (I.plan.g.s : ℝ) / 20 ≤
        (Links.coordinates I w (Links.segmentPoint (d.2.2 k) φ)).1} :=
    isClosed_setOf_forall _ fun i => isClosed_setOf_forall _ fun k =>
      isClosed_setOf_forall _ fun θ => isClosed_setOf_forall _ fun φ =>
        isClosed_setOf_forall (A := i.val < k.val ∨ (i = k ∧ θ ≤ φ)) _ fun _ =>
          isClosed_le ((hp i θ).fst.sub continuous_const) (hp k φ).fst
  have hwL : IsClosed {d : RouteState n | |d.1.1| ≤ (I.plan.g.s : ℝ) / 25} :=
    isClosed_le (by fun_prop) continuous_const
  have hwR : IsClosed {d : RouteState n | |d.1.2| ≤ (I.plan.g.s : ℝ) / 25} :=
    isClosed_le (by fun_prop) continuous_const
  have hj : IsClosed {d : RouteState n | Joined d.2.1.1 d.2.1.2 (stateSegments d)} :=
    isClosed_joined.preimage (show Continuous (fun d : RouteState n => (d.2.1, d.2.2)) by fun_prop)
  have hedraw : IsClosed {d : RouteState n |
      (Links.coordinates I w d.2.1.1).1 - (I.plan.g.s : ℝ) / 20 ≤ (Links.coordinates I w d.2.1.2).1} :=
    isClosed_le (((hx (fun d => d.2.1.1) (by fun_prop)).fst).sub continuous_const)
      (hx (fun d => d.2.1.2) (by fun_prop)).fst
  exact hwL.inter (hwR.inter (hj.inter (hendb.inter (hends.inter
    (hedraw.inter (hband.inter (hstrip.inter hdraw)))))))

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding
