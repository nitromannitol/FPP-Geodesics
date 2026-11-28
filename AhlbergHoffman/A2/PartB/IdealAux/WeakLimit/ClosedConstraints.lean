/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE
Authors: Scott Armstrong and Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.Prokhorov

/-!
# Closed constraints for weak limits

The cocycle identity and walk domination are closed coordinate conditions. They hold for every
finite-target sample, hence also almost surely under any weak limit. This file also records the
closed local condition that a marked arrow is a tight calibrated successor.
-/

@[expose] public section

open MeasureTheory Topology Set
open AhlbergHoffman
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartB.Ideal

/-- The edge weight read from a marked state, as a real-valued coordinate map. -/
def weakStateEdgeWeight (x : WeakVertex) (k : Fin 4) (w : WeakState) : ℝ :=
  (weakStateEnv w (R418.Exist.nbrEdge x k) : ℝ)

theorem continuous_weakStateEdgeWeight (x : WeakVertex) (k : Fin 4) :
    Continuous (weakStateEdgeWeight x k) := by
  exact NNReal.continuous_coe.comp
    ((continuous_apply (R418.Exist.nbrEdge x k)).comp continuous_weakStateEnv)

/-- States for which the cocycle identity holds at a fixed triple. -/
def weakCocycleConstraint (x y z : WeakVertex) : Set WeakState :=
  {w | weakStateCocycle w x z = weakStateCocycle w x y + weakStateCocycle w y z}

theorem isClosed_weakCocycleConstraint (x y z : WeakVertex) :
    IsClosed (weakCocycleConstraint x y z) := by
  have hleft : Continuous fun w : WeakState => weakStateCocycle w x z :=
    continuous_weakStateCocycleAt x z
  have hright : Continuous fun w : WeakState =>
      weakStateCocycle w x y + weakStateCocycle w y z := by
    exact (continuous_weakStateCocycleAt x y).add (continuous_weakStateCocycleAt y z)
  exact isClosed_eq hleft hright

/-- States for which one fixed walk witnesses the cocycle domination inequality. -/
def weakWalkDominationConstraint (x y : WeakVertex) (p : grid.Walk x y) : Set WeakState :=
  {w | |weakStateCocycle w x y| ≤ (walkCost (weakStateEnv w) p : ℝ)}

theorem continuous_weakStateWalkCost {x y : WeakVertex} (p : grid.Walk x y) :
    Continuous fun w : WeakState => (walkCost (weakStateEnv w) p : ℝ) := by
  induction p with
  | nil =>
      simp only [Shape.walkCost_nil, NNReal.coe_zero]
      exact continuous_const
  | @cons u v w hadj q ih =>
      simp only [Shape.walkCost_cons, NNReal.coe_add]
      let e : Edge := ⟨s(u, v), hadj⟩
      have hweight : Continuous fun w : WeakState =>
          (weakStateEnv w e : ℝ) := by
        exact NNReal.continuous_coe.comp
          ((continuous_apply (i := e)).comp continuous_weakStateEnv)
      convert hweight.add ih using 1

theorem isClosed_weakWalkDominationConstraint (x y : WeakVertex) (p : grid.Walk x y) :
    IsClosed (weakWalkDominationConstraint x y p) := by
  have hleft : Continuous fun w : WeakState => |weakStateCocycle w x y| :=
    (continuous_weakStateCocycleAt x y).abs
  have hright := continuous_weakStateWalkCost p
  exact isClosed_le hleft hright

theorem finiteTargetSample_cocycleConstraint
    (G : Config → WeakVertex → ℕ → WeakVertex) (N : ℕ) (ω : Config)
    (z x y q : WeakVertex) :
    weakStateShift z (finiteTargetState G N ω) ∈ weakCocycleConstraint x y q := by
  change weakStateCocycle (weakStateShift z (finiteTargetState G N ω)) x q = _
  simp only [weakStateCocycle_shift, finiteTargetState_cocycle]
  exact finiteTargetCocycle_isCocycle G ω N (x + z) (y + z) (q + z)

theorem finiteTargetSample_walkDominationConstraint
    (G : Config → WeakVertex → ℕ → WeakVertex) (N : ℕ) (ω : Config)
    (z x y : WeakVertex) (p : grid.Walk x y) :
    weakStateShift z (finiteTargetState G N ω) ∈ weakWalkDominationConstraint x y p := by
  change |weakStateCocycle (weakStateShift z (finiteTargetState G N ω)) x y| ≤ _
  rw [weakStateCocycle_shift, finiteTargetState_cocycle,
    weakStateEnv_shift, finiteTargetState_env]
  have hdom := finiteTargetCocycle_isDominated G ω N (x + z) (y + z)
  have hpt : passageTime ω (x + z) (y + z) = passageTime (latticeShift z ω) x y :=
    (A2.passageTime_latticeShift z ω x y).symm
  rw [hpt] at hdom
  have hwalk := Shape.passageTime_le_walkCost (latticeShift z ω) p
  exact le_trans hdom hwalk

theorem averagedFiniteTargetLaw_cocycleConstraint_eq_one
    {P : Measure Config} [IsProbabilityMeasure P]
    {G : Config → WeakVertex → ℕ → WeakVertex} (hG : Measurable G)
    (x y z : WeakVertex) {N : ℕ → ℕ} (n : ℕ) :
    (averagedFiniteTargetLaw P G (N n) n : Measure WeakState)
      (weakCocycleConstraint x y z) = 1 := by
  have hA : MeasurableSet (weakCocycleConstraint x y z) :=
    (isClosed_weakCocycleConstraint x y z).measurableSet
  rw [averagedFiniteTargetLaw_apply hG (N n) n hA]
  have hterm (v : WeakVertex) :
      P ((fun ω => weakStateShift v (finiteTargetState G (N n) ω)) ⁻¹'
          weakCocycleConstraint x y z) = 1 := by
    have hpre : (fun ω => weakStateShift v (finiteTargetState G (N n) ω)) ⁻¹'
        weakCocycleConstraint x y z = Set.univ := by
      ext ω
      change weakStateShift v (finiteTargetState G (N n) ω) ∈
        weakCocycleConstraint x y z ↔ True
      exact ⟨fun h => trivial, fun _ => finiteTargetSample_cocycleConstraint G (N n) ω v x y z⟩
    rw [hpre, measure_univ]
  have hsum : ∑ v ∈ weakSquare n,
      P ((fun ω => weakStateShift v (finiteTargetState G (N n) ω)) ⁻¹'
        weakCocycleConstraint x y z) = (weakSquare n).card := by
    simp [hterm]
  rw [hsum]
  have hcard : ((weakSquare n).card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (weakSquare_nonempty n).card_pos)
  exact ENNReal.inv_mul_cancel hcard (by simp)

theorem averagedFiniteTargetLaw_walkDominationConstraint_eq_one
    {P : Measure Config} [IsProbabilityMeasure P]
    {G : Config → WeakVertex → ℕ → WeakVertex} (hG : Measurable G)
    (x y : WeakVertex) (p : grid.Walk x y) {N : ℕ → ℕ} (n : ℕ) :
    (averagedFiniteTargetLaw P G (N n) n : Measure WeakState)
      (weakWalkDominationConstraint x y p) = 1 := by
  have hA : MeasurableSet (weakWalkDominationConstraint x y p) :=
    (isClosed_weakWalkDominationConstraint x y p).measurableSet
  rw [averagedFiniteTargetLaw_apply hG (N n) n hA]
  have hterm (v : WeakVertex) :
      P ((fun ω => weakStateShift v (finiteTargetState G (N n) ω)) ⁻¹'
          weakWalkDominationConstraint x y p) = 1 := by
    have hpre : (fun ω => weakStateShift v (finiteTargetState G (N n) ω)) ⁻¹'
        weakWalkDominationConstraint x y p = Set.univ := by
      ext ω
      change weakStateShift v (finiteTargetState G (N n) ω) ∈
        weakWalkDominationConstraint x y p ↔ True
      exact ⟨fun h => trivial,
        fun _ => finiteTargetSample_walkDominationConstraint G (N n) ω v x y p⟩
    rw [hpre, measure_univ]
  have hsum : ∑ v ∈ weakSquare n,
      P ((fun ω => weakStateShift v (finiteTargetState G (N n) ω)) ⁻¹'
        weakWalkDominationConstraint x y p) = (weakSquare n).card := by
    simp [hterm]
  rw [hsum]
  have hcard : ((weakSquare n).card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (weakSquare_nonempty n).card_pos)
  exact ENNReal.inv_mul_cancel hcard (by simp)

/-- A countable index for all cocycle constraints on a marked state. -/
abbrev WeakCocycleConstraintIndex := WeakVertex × WeakVertex × WeakVertex

/-- A countable index for every finite walk domination constraint. -/
abbrev WeakWalkConstraintIndex :=
  Σ x : WeakVertex, Σ y : WeakVertex, grid.Walk x y

def weakCocycleConstraintAt (i : WeakCocycleConstraintIndex) : Set WeakState :=
  weakCocycleConstraint i.1 i.2.1 i.2.2

def weakWalkDominationConstraintAt (i : WeakWalkConstraintIndex) : Set WeakState :=
  weakWalkDominationConstraint i.1 i.2.1 i.2.2

theorem isClosed_weakCocycleConstraintAt (i : WeakCocycleConstraintIndex) :
    IsClosed (weakCocycleConstraintAt i) :=
  isClosed_weakCocycleConstraint i.1 i.2.1 i.2.2

theorem isClosed_weakWalkDominationConstraintAt (i : WeakWalkConstraintIndex) :
    IsClosed (weakWalkDominationConstraintAt i) :=
  isClosed_weakWalkDominationConstraint i.1 i.2.1 i.2.2

theorem ae_weakState_cocycle_and_walk_bounds_of_closed_limits
    {μ : ℕ → ProbabilityMeasure WeakState} {ν : ProbabilityMeasure WeakState}
    (hμ : Filter.Tendsto μ Filter.atTop (𝓝 ν))
    (hC : ∀ n i, (μ n : Measure WeakState) (weakCocycleConstraintAt i) = 1)
    (hD : ∀ n i, (μ n : Measure WeakState) (weakWalkDominationConstraintAt i) = 1) :
    ∀ᵐ w ∂(ν : Measure WeakState),
      IsCocycle (weakStateCocycle w) ∧
        ∀ x y (p : grid.Walk x y),
          |weakStateCocycle w x y| ≤ (walkCost (weakStateEnv w) p : ℝ) := by
  let : Countable WeakCocycleConstraintIndex := inferInstance
  let : Countable WeakWalkConstraintIndex := inferInstance
  have hcae : ∀ᵐ w ∂(ν : Measure WeakState), ∀ i,
      w ∈ weakCocycleConstraintAt i :=
    AhlbergHoffman.WeakLimit.ae_forall_mem_of_tendsto hμ isClosed_weakCocycleConstraintAt
      (fun i => Filter.Eventually.of_forall fun n => hC n i)
  have hdae : ∀ᵐ w ∂(ν : Measure WeakState), ∀ i,
      w ∈ weakWalkDominationConstraintAt i :=
    AhlbergHoffman.WeakLimit.ae_forall_mem_of_tendsto hμ isClosed_weakWalkDominationConstraintAt
      (fun i => Filter.Eventually.of_forall fun n => hD n i)
  filter_upwards [hcae, hdae] with w hwc hwd
  refine ⟨?_, ?_⟩
  · intro x y z
    exact hwc (x, y, z)
  · intro x y p
    exact hwd ⟨x, y, p⟩

theorem ae_weakLimit_averagedFiniteTarget_cocycle_and_walk_bounds
    {P : Measure Config} [IsProbabilityMeasure P]
    {G : Config → WeakVertex → ℕ → WeakVertex} (hG : Measurable G)
    {N : ℕ → ℕ} {ν : ProbabilityMeasure WeakState} {φ : ℕ → ℕ}
    (hlim : Filter.Tendsto (fun n => averagedFiniteTargetLaw P G (N (φ n)) (φ n))
      Filter.atTop (𝓝 ν)) :
    ∀ᵐ w ∂(ν : Measure WeakState),
      IsCocycle (weakStateCocycle w) ∧
        ∀ x y (p : grid.Walk x y),
          |weakStateCocycle w x y| ≤ (walkCost (weakStateEnv w) p : ℝ) := by
  apply ae_weakState_cocycle_and_walk_bounds_of_closed_limits hlim
  · intro n i
    exact averagedFiniteTargetLaw_cocycleConstraint_eq_one hG i.1 i.2.1 i.2.2 (φ n)
  · intro n i
    exact averagedFiniteTargetLaw_walkDominationConstraint_eq_one hG i.1 i.2.1 i.2.2 (φ n)

end AhlbergHoffman.A2.PartB.Ideal
