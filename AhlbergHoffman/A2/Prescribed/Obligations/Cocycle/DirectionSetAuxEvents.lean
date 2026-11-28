/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Surface.IsCoalescingFamily
public import AhlbergHoffman.A2.Shape.Basic
public import AhlbergHoffman.A2.PartC.Barrier.InvariantEvents
public import AhlbergHoffman.A2.Prescribed.Obligations.Cocycle.DirTranslation
public import AhlbergHoffman.A2.Prescribed.Obligations.Cocycle.DirectionSetAux

/-!
# Helpers for the deterministic direction set: the events and their invariance

For a family `G` the events `dirSetAuxEvent G q` say that the unit directions of `G ω 0` visit a closed
ball of the `q`-th ball's neighbourhood infinitely often. They are measurable, and on the almost sure
event where `G` is a covariant coalescing family of rays on a metric configuration they detect when the
direction set of every ray meets the `q`-th ball. This set is invariant under every lattice shift
(coalescence and translation invariance of direction sets), hence has probability `0` or `1`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- The event that the unit directions of `G ω 0` visit, for some `n`, the closed ball
`B̄(c_q, ρ_q - 1/(n+1))` infinitely often. -/
def dirSetAuxEvent (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (q : ℕ × ℚ) : Set Config :=
  {ω | ∃ n : ℕ, ∃ᶠ k in atTop, unitDir (G ω 0 k) ∈
    Metric.closedBall (TopologicalSpace.denseSeq Plane q.1) ((q.2 : ℝ) - 1 / ((n : ℝ) + 1))}

theorem measurableSet_dirSetAuxEvent {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : Measurable G)
    (q : ℕ × ℚ) : MeasurableSet (dirSetAuxEvent G q) := by
  have hk : ∀ k, Measurable (fun ω => unitDir (G ω 0 k)) := fun k =>
    (measurable_of_countable (unitDir)).comp
      ((measurable_pi_apply k).comp ((measurable_pi_apply (0 : ℤ × ℤ)).comp hG))
  have h : dirSetAuxEvent G q = ⋃ n : ℕ, ⋂ N : ℕ, ⋃ k : ℕ, ⋃ (_ : N ≤ k),
      {ω | unitDir (G ω 0 k) ∈ Metric.closedBall (TopologicalSpace.denseSeq Plane q.1)
        ((q.2 : ℝ) - 1 / ((n : ℝ) + 1))} := by
    ext ω
    simp only [dirSetAuxEvent, Filter.frequently_atTop, mem_ofPred_eq, mem_iUnion, mem_iInter,
      exists_prop]
  rw [h]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun N => MeasurableSet.iUnion fun k =>
    MeasurableSet.iUnion fun _ => (hk k) Metric.isClosed_closedBall.measurableSet

/-- Coalescence: the direction set of the ray from `x` is that of the ray from `0`. -/
theorem dirSetAux_dir_root_eq {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {ω : Config}
    (hω : IsMetricConfig ω) (hrays : ∀ x, G ω x ∈ rays ω x)
    (hcoal : ∀ x y, Coalesce (G ω x) (G ω y)) (x : ℤ × ℤ) :
    dir (G ω x) = dir (G ω 0) :=
  (dir_sub_const_and_dir_eq_of_coalesce ω hω x (G ω x) (hrays x)).2 (G ω 0) (hcoal x 0)

/-- Covariance and translation invariance: the direction set of `G (θ_z ω) 0` is that of `G ω 0`. -/
theorem dirSetAux_dir_shift_eq {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {ω : Config}
    (hω : IsMetricConfig ω) (hrays : ∀ x, G ω x ∈ rays ω x)
    (hcoal : ∀ x y, Coalesce (G ω x) (G ω y))
    (hcov : ∀ x z : ℤ × ℤ, G (latticeShift z ω) x = fun k => G ω (x + z) k - z) (z : ℤ × ℤ) :
    dir (G (latticeShift z ω) 0) = dir (G ω 0) := by
  rw [hcov 0 z, zero_add,
    (dir_sub_const_and_dir_eq_of_coalesce ω hω z (G ω z) (hrays z)).1 z]
  exact dirSetAux_dir_root_eq hω hrays hcoal z

/-- On a good configuration the event `dirSetAuxEvent G q` holds iff the direction set meets the
`q`-th ball. -/
theorem mem_dirSetAuxEvent_iff {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {ω : Config}
    (hω : IsMetricConfig ω) (hrays : ∀ x, G ω x ∈ rays ω x) (q : ℕ × ℚ) :
    ω ∈ dirSetAuxEvent G q ↔ (dir (G ω 0) ∩ dirSetAuxBall q).Nonempty :=
  (dirSetAux_inter_ball_nonempty_iff hω (hrays 0) _ _).symm

/-- The event `dirSetAuxEvent G q` has probability `0` or `1`. -/
theorem measure_dirSetAuxEvent_zero_or_one (P : Measure Config) [IsProbabilityMeasure P]
    (hP : IsTranslationErgodic P) {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : Measurable G)
    (hgood : ∀ᵐ ω ∂P, IsMetricConfig ω ∧ (∀ x, G ω x ∈ rays ω x) ∧
      (∀ x y, Coalesce (G ω x) (G ω y)) ∧
      ∀ x z : ℤ × ℤ, G (latticeShift z ω) x = fun k => G ω (x + z) k - z) (q : ℕ × ℚ) :
    P (dirSetAuxEvent G q) = 0 ∨ P (dirSetAuxEvent G q) = 1 := by
  refine PartC.Barrier.measure_zero_or_one_of_ae_latticeShift P hP
    (measurableSet_dirSetAuxEvent hG q) fun z => ?_
  have hgood_z := (hP.1 z).quasiMeasurePreserving.ae hgood
  refine Filter.eventuallyEqSet_iff.2 ?_
  filter_upwards [hgood, hgood_z] with ω h h'
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h1', h2', -, -⟩ := h'
  change latticeShift z ω ∈ dirSetAuxEvent G q ↔ ω ∈ dirSetAuxEvent G q
  rw [mem_dirSetAuxEvent_iff h1' h2', mem_dirSetAuxEvent_iff h1 h2,
    dirSetAux_dir_shift_eq h1 h2 h3 h4 z]

end AhlbergHoffman.A2.Prescribed
