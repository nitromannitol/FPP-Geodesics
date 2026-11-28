/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Core.Crossing
public import AhlbergHoffman.Infra.Shape.Cylinder

/-!
# Helpers for the first-level estimate: events of paths

Source: Part I, Section 5 ((5.1), the decision up through the first success and
the continuation use only bonds on one side of a level).

A path event is the set of configurations admitting a vertex sequence `z` of some length `l` with `z` a lattice path,
conditions on its start, its end, each of its vertices and each of its steps, and a condition on its cost depending on
its start and its end:

* `FirstLevelAux.pathEv`: the event;
* `FirstLevelAux.measurableSet_pathEv`: it is measurable (a countable union over finite vertex lists);
* `FirstLevelAux.dependsOn_pathEv`: it only depends on a set of bonds containing every step the conditions allow.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.Ordinary.FirstLevelAux

/-- The conditions of a path event on the vertex sequence `z` of length `l` in the configuration `ω`: `z` is a
lattice path, `A` holds at its start, `B` at its end, `Eb` at every step, `D` at every vertex, and the cost lies in
`T (z 0) (z l)`. -/
def PathCond (A B D : ℤ × ℤ → Prop) (Eb : ℤ × ℤ → ℤ × ℤ → Prop) (T : ℤ × ℤ → ℤ × ℤ → Set ℝ)
    (ω : Config) (z : ℕ → ℤ × ℤ) (l : ℕ) : Prop :=
  R413.IsLPath z l ∧ A (z 0) ∧ B (z l) ∧ (∀ k < l, Eb (z k) (z (k + 1))) ∧ (∀ k ≤ l, D (z k)) ∧
    R413.segCost ω z 0 l ∈ T (z 0) (z l)

/-- The event that some path satisfies `PathCond`. -/
def pathEv (A B D : ℤ × ℤ → Prop) (Eb : ℤ × ℤ → ℤ × ℤ → Prop) (T : ℤ × ℤ → ℤ × ℤ → Set ℝ) : Set Config :=
  {ω | ∃ (z : ℕ → ℤ × ℤ) (l : ℕ), PathCond A B D Eb T ω z l}

/-- The conditions only see the first `l + 1` vertices (one direction). -/
theorem PathCond.of_eq {A B D : ℤ × ℤ → Prop} {Eb : ℤ × ℤ → ℤ × ℤ → Prop} {T : ℤ × ℤ → ℤ × ℤ → Set ℝ}
    {ω : Config} {z z' : ℕ → ℤ × ℤ} {l : ℕ} (h : ∀ k ≤ l, z k = z' k) (hz : PathCond A B D Eb T ω z l) :
    PathCond A B D Eb T ω z' l := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hz
  have hc : R413.segCost ω z' 0 l = R413.segCost ω z 0 l := by
    unfold R413.segCost
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := (Finset.mem_Ico.1 hk).2
    rw [h k hk'.le, h (k + 1) hk']
  refine ⟨fun k hk => ?_, ?_, ?_, fun k hk => ?_, fun k hk => ?_, ?_⟩
  · have := h1 k hk
    rwa [h k hk.le, h (k + 1) hk] at this
  · rwa [← h 0 (Nat.zero_le _)]
  · rwa [← h l le_rfl]
  · have := h4 k hk
    rwa [h k hk.le, h (k + 1) hk] at this
  · have := h5 k hk
    rwa [h k hk] at this
  · rwa [hc, ← h 0 (Nat.zero_le _), ← h l le_rfl]

/-- The conditions only see the first `l + 1` vertices. -/
theorem PathCond.congr {A B D : ℤ × ℤ → Prop} {Eb : ℤ × ℤ → ℤ × ℤ → Prop} {T : ℤ × ℤ → ℤ × ℤ → Set ℝ}
    {ω : Config} {z z' : ℕ → ℤ × ℤ} {l : ℕ} (h : ∀ k ≤ l, z k = z' k) :
    PathCond A B D Eb T ω z l ↔ PathCond A B D Eb T ω z' l :=
  ⟨PathCond.of_eq h, PathCond.of_eq fun k hk => (h k hk).symm⟩

/-- A path event is measurable when the cost conditions are measurable sets. -/
theorem measurableSet_pathEv (A B D : ℤ × ℤ → Prop) (Eb : ℤ × ℤ → ℤ × ℤ → Prop)
    (T : ℤ × ℤ → ℤ × ℤ → Set ℝ) (hT : ∀ y y', MeasurableSet (T y y')) :
    MeasurableSet (pathEv A B D Eb T) := by
  let ext : (l : ℕ) → (Fin (l + 1) → ℤ × ℤ) → ℕ → ℤ × ℤ := fun l w k => w ⟨min k l, by omega⟩
  have hext : pathEv A B D Eb T = ⋃ (l : ℕ) (w : Fin (l + 1) → ℤ × ℤ),
      {ω : Config | PathCond A B D Eb T ω (ext l w) l} := by
    ext ω
    simp only [pathEv, Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, l, hz⟩
      refine ⟨l, fun i => z i, PathCond.of_eq (fun k hk => ?_) hz⟩
      simp [ext, Nat.min_eq_left hk]
    · rintro ⟨l, w, hz⟩
      exact ⟨ext l w, l, hz⟩
  rw [hext]
  refine MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun w => ?_
  have hpc : {ω : Config | PathCond A B D Eb T ω (ext l w) l} =
      {_ω : Config | R413.IsLPath (ext l w) l ∧ A (ext l w 0) ∧ B (ext l w l) ∧
        (∀ k < l, Eb (ext l w k) (ext l w (k + 1))) ∧ (∀ k ≤ l, D (ext l w k))} ∩
      {ω : Config | R413.segCost ω (ext l w) 0 l ∈ T (ext l w 0) (ext l w l)} := by
    ext ω
    simp only [PathCond, Set.mem_ofPred_eq, Set.mem_inter_iff, and_assoc]
  rw [hpc]
  exact (MeasurableSet.const _).inter (measurable_segCost (ext l w) 0 l (hT _ _))

/-- A path event only depends on the bonds of a set `S` containing every step `y y'` of a lattice path whose vertices
satisfy `D` and whose steps satisfy `Eb`. -/
theorem dependsOn_pathEv (A B D : ℤ × ℤ → Prop) (Eb : ℤ × ℤ → ℤ × ℤ → Prop) (T : ℤ × ℤ → ℤ × ℤ → Set ℝ)
    (S : Set Edge)
    (hS : ∀ y y', grid.Adj y y' → D y → D y' → Eb y y' → R413.toEdge y y' ∈ S) :
    DependsOn (· ∈ pathEv A B D Eb T) S := by
  have key : ∀ ω ω' : Config, (∀ e ∈ S, ω e = ω' e) → ω ∈ pathEv A B D Eb T →
      ω' ∈ pathEv A B D Eb T := by
    rintro ω ω' hω ⟨z, l, h1, h2, h3, h4, h5, h6⟩
    refine ⟨z, l, h1, h2, h3, h4, h5, ?_⟩
    have hc : R413.segCost ω' z 0 l = R413.segCost ω z 0 l := by
      unfold R413.segCost
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := (Finset.mem_Ico.1 hk).2
      rw [hω _ (hS _ _ (h1 k hk') (h5 k hk'.le) (h5 (k + 1) hk') (h4 k hk')) |>.symm]
    rw [hc]
    exact h6
  intro ω ω' h
  exact propext ⟨key ω ω' h, key ω' ω fun e he => (h e he).symm⟩

end AhlbergHoffman.Ordinary.FirstLevelAux
