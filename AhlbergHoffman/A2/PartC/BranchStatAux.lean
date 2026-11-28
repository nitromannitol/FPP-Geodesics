/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Defs

/-!
# Measurable branch events for stationary forests

The event that a vertex has three distinct incident edges is a countable union
of finite-coordinate edge events. On configurations where all edges of a graph
belong to the square lattice, it is equivalent to degree at least three.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartC

/-- The event that `H` has three distinct edges incident to `x`. -/
def branchEvent {Ω : Type*} (H : Ω → SimpleGraph (ℤ × ℤ)) (x : ℤ × ℤ) : Set Ω :=
  ⋃ y, ⋃ z, ⋃ t,
    if y ≠ z ∧ y ≠ t ∧ z ≠ t then
      {w | (H w).Adj x y ∧ (H w).Adj x z ∧ (H w).Adj x t}
    else ∅

/-- The branch event is measurable from the edge-coordinate tests. -/
theorem measurableSet_branchEvent {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → SimpleGraph (ℤ × ℤ)) (hHm : ∀ x y, MeasurableSet {w | (H w).Adj x y})
    (x : ℤ × ℤ) : MeasurableSet (branchEvent H x) := by
  classical
  unfold branchEvent
  refine MeasurableSet.iUnion fun y => MeasurableSet.iUnion fun z =>
    MeasurableSet.iUnion fun t => ?_
  split_ifs with h
  · exact (hHm x y).inter ((hHm x z).inter (hHm x t))
  · exact MeasurableSet.empty

/-- Membership in the event is witnessed by three distinct incident edges. -/
theorem mem_branchEvent_iff {Ω : Type*} (H : Ω → SimpleGraph (ℤ × ℤ))
    (w : Ω) (x : ℤ × ℤ) :
    w ∈ branchEvent H x ↔ ∃ y z t, y ≠ z ∧ y ≠ t ∧ z ≠ t ∧
      (H w).Adj x y ∧ (H w).Adj x z ∧ (H w).Adj x t := by
  classical
  simp only [branchEvent, mem_iUnion]
  constructor
  · rintro ⟨y, z, t, hmem⟩
    by_cases h : y ≠ z ∧ y ≠ t ∧ z ≠ t
    · simp [h] at hmem
      exact ⟨y, z, t, h.1, h.2.1, h.2.2, hmem.1, hmem.2.1, hmem.2.2⟩
    · simp [h] at hmem
  · rintro ⟨y, z, t, hyz, hyt, hzt, hy, hz, ht⟩
    refine ⟨y, z, t, ?_⟩
    simp [hyz, hyt, hzt, hy, hz, ht]

/-- The square-lattice neighbors of a vertex form a finite set. -/
theorem finite_grid_neighborSet (u : ℤ × ℤ) : (grid.neighborSet u).Finite := by
  have hsub : grid.neighborSet u ⊆
      ({u + (1, 0), u + (0, 1), u - (1, 0), u - (0, 1)} : Set (ℤ × ℤ)) := by
    intro v hv
    change grid.Adj u v at hv
    change u ≠ v ∧
      ((v = u + (1, 0) ∨ v = u + (0, 1)) ∨ (u = v + (1, 0) ∨ u = v + (0, 1))) at hv
    rcases hv.2 with h | h
    · rcases h with h | h
      · simp [h]
      · simp [h]
    · rcases h with h | h
      · simp [h]
      · simp [h]
  exact (by simp : ({u + (1, 0), u + (0, 1), u - (1, 0), u - (0, 1)} : Set (ℤ × ℤ)).Finite).subset hsub

/-- When the graph uses only square-lattice edges, three incident edges are
equivalent to degree at least three. -/
theorem mem_branchEvent_iff_degree {Ω : Type*} {H : Ω → SimpleGraph (ℤ × ℤ)}
    {w : Ω} {x : ℤ × ℤ}
    (hgrid : ∀ x y, (H w).Adj x y → grid.Adj x y) :
    w ∈ branchEvent H x ↔ 3 ≤ ((H w).neighborSet x).ncard := by
  classical
  have hNfin : ((H w).neighborSet x).Finite := by
    apply (finite_grid_neighborSet x).subset
    intro y hy
    change (H w).Adj x y at hy
    exact hgrid x y hy
  constructor
  · intro h
    obtain ⟨y, z, t, hyz, hyt, hzt, hy, hz, ht⟩ := (mem_branchEvent_iff H w x).mp h
    have hsub : ({y, z, t} : Set (ℤ × ℤ)) ⊆ (H w).neighborSet x := by
      intro a ha
      simp only [mem_insert_iff, mem_singleton_iff] at ha
      rcases ha with ha | ha | ha
      · rw [ha]
        change (H w).Adj x y
        exact hy
      · rw [ha]
        change (H w).Adj x z
        exact hz
      · rw [ha]
        change (H w).Adj x t
        exact ht
    have hcard : ({y, z, t} : Set (ℤ × ℤ)).ncard = 3 := by
      simp [hyz, hyt, hzt]
    have hle := Set.ncard_le_ncard hsub hNfin
    omega
  · intro hdeg
    have htwo : 2 < ((H w).neighborSet x).ncard := by omega
    obtain ⟨y, hy, z, hz, t, ht, hyz, hyt, hzt⟩ := (Set.two_lt_ncard hNfin).mp htwo
    change (H w).Adj x y at hy
    change (H w).Adj x z at hz
    change (H w).Adj x t at ht
    apply (mem_branchEvent_iff H w x).mpr
    exact ⟨y, z, t, hyz, hyt, hzt, hy, hz, ht⟩

/-- Translating the vertex and graph together transports the three-edge event. -/
theorem branchEvent_covariant {Ω : Type*} {H : Ω → SimpleGraph (ℤ × ℤ)}
    {σ : Ω → Ω} {η : ℤ × ℤ}
    (hHcov : ∀ w x y, (H (σ w)).Adj x y ↔ (H w).Adj (x + η) (y + η))
    (w : Ω) (x : ℤ × ℤ) :
    σ w ∈ branchEvent H x ↔ w ∈ branchEvent H (x + η) := by
  classical
  rw [mem_branchEvent_iff H (σ w) x, mem_branchEvent_iff H w (x + η)]
  constructor
  · rintro ⟨y, z, t, hyz, hyt, hzt, hy, hz, ht⟩
    refine ⟨y + η, z + η, t + η, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro he
      exact hyz (add_right_cancel he)
    · intro he
      exact hyt (add_right_cancel he)
    · intro he
      exact hzt (add_right_cancel he)
    · exact (hHcov w x y).mp hy
    · exact (hHcov w x z).mp hz
    · exact (hHcov w x t).mp ht
  · rintro ⟨y, z, t, hyz, hyt, hzt, hy, hz, ht⟩
    refine ⟨y - η, z - η, t - η, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro he
      exact hyz (by simpa using congrArg (fun q : ℤ × ℤ => q + η) he)
    · intro he
      exact hyt (by simpa using congrArg (fun q : ℤ × ℤ => q + η) he)
    · intro he
      exact hzt (by simpa using congrArg (fun q : ℤ × ℤ => q + η) he)
    · apply (hHcov w x (y - η)).mpr
      simpa using hy
    · apply (hHcov w x (z - η)).mpr
      simpa using hz
    · apply (hHcov w x (t - η)).mpr
      simpa using ht

end AhlbergHoffman.A2.PartC
