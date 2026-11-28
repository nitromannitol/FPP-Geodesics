/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE
Authors: Scott Armstrong and Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.ArrowConstraints

/-!
# Rays from a calibrated arrow field

The proof below uses only the finite segment definition and the additive cocycle identity. It
proves directly that a path whose steps are tight successors of a dominated cocycle is a geodesic
ray and that the cocycle equals passage time along every forward segment.
-/

@[expose] public section

open MeasureTheory Set
open AhlbergHoffman
open scoped NNReal

namespace AhlbergHoffman.A2.PartB.Ideal

theorem walkCost_raySegment_eq_cocycle_of_tightSteps
    {ω : Config} {b : WeakVertex → WeakVertex → ℝ} {g : ℕ → WeakVertex}
    (hb : IsCocycle b)
    (hstep : ∀ k, IsTightSuccessor ω b (g k) (g (k + 1)))
    (i n : ℕ) :
    (walkCost ω (raySegment g (fun k => (hstep k).choose) i n) : ℝ) =
      b (g i) (g (i + n)) := by
  let hadj : ∀ k, grid.Adj (g k) (g (k + 1)) := fun k => (hstep k).choose
  have hweight (k : ℕ) :
      b (g k) (g (k + 1)) = (ω ⟨s(g k, g (k + 1)), hadj k⟩ : ℝ) :=
    (hstep k).choose_spec
  induction n with
  | zero =>
      simp only [raySegment, Shape.walkCost_nil, Nat.add_zero, NNReal.coe_zero]
      have hdiag := hb (g i) (g i) (g i)
      linarith
  | succ n ih =>
      have hrec :
          (walkCost ω (raySegment g hadj i (n + 1)) : ℝ) =
            (walkCost ω (raySegment g hadj i n) : ℝ) +
              (ω ⟨s(g (i + n), g (i + (n + 1))), hadj (i + n)⟩ : ℝ) := by
        rw [raySegment, SimpleGraph.Walk.concat_eq_append, Glue.walkCost_append,
          NNReal.coe_add]
        simp only [Shape.walkCost_cons, Shape.walkCost_nil, add_zero]
      simp only [Nat.add_succ] at hrec ⊢
      rw [hrec, ih, ← hweight (i + n)]
      exact (hb (g i) (g (i + n)) (g ((i + n) + 1))).symm

theorem ray_and_calibration_of_tightSteps
    {ω : Config} {b : WeakVertex → WeakVertex → ℝ} {g : ℕ → WeakVertex}
    (hb : IsCocycle b) (hdom : IsDominated ω b)
    (hstep : ∀ k, IsTightSuccessor ω b (g k) (g (k + 1))) :
    g ∈ rays ω (g 0) ∧
      ∀ i j, i ≤ j → b (g i) (g j) = (passageTime ω (g i) (g j) : ℝ) := by
  let hadj : ∀ k, grid.Adj (g k) (g (k + 1)) := fun k => (hstep k).choose
  have hsum (i n : ℕ) :
      (walkCost ω (raySegment g hadj i n) : ℝ) = b (g i) (g (i + n)) :=
    walkCost_raySegment_eq_cocycle_of_tightSteps hb hstep i n
  have hcost (i n : ℕ) :
      (walkCost ω (raySegment g hadj i n) : ℝ) =
        (passageTime ω (g i) (g (i + n)) : ℝ) := by
    have hupper := (le_abs_self (b (g i) (g (i + n)))).trans (hdom _ _)
    rw [← hsum] at hupper
    have hlower : passageTime ω (g i) (g (i + n)) ≤
        walkCost ω (raySegment g hadj i n) := Shape.passageTime_le_walkCost ω _
    have hlower' : (passageTime ω (g i) (g (i + n)) : ℝ) ≤
        (walkCost ω (raySegment g hadj i n) : ℝ) := by exact_mod_cast hlower
    exact le_antisymm hupper hlower'
  have hgeo (i n : ℕ) : IsGeodesic ω (raySegment g hadj i n) := by
    exact_mod_cast hcost i n
  refine ⟨?_, ?_⟩
  · change g 0 = g 0 ∧ IsRay ω g
    exact ⟨rfl, ⟨hadj, hgeo⟩⟩
  · intro i j hij
    have hindex : i + (j - i) = j := Nat.add_sub_of_le hij
    have hbindex : b (g i) (g (i + (j - i))) = b (g i) (g j) :=
      congrArg (fun t => b (g i) (g t)) hindex
    have hTindex : (passageTime ω (g i) (g (i + (j - i))) : ℝ) =
        (passageTime ω (g i) (g j) : ℝ) :=
      congrArg (fun t => (passageTime ω (g i) (g t) : ℝ)) hindex
    calc
      b (g i) (g j) = b (g i) (g (i + (j - i))) := hbindex.symm
      _ = (walkCost ω (raySegment g hadj i (j - i)) : ℝ) := (hsum i (j - i)).symm
      _ = (passageTime ω (g i) (g (i + (j - i))) : ℝ) := hcost i (j - i)
      _ = (passageTime ω (g i) (g j) : ℝ) := hTindex

theorem weakState_tightSuccessor_of_arrowCalibration
    (w : WeakState) (x : WeakVertex)
    (hx : w ∈ weakArrowCalibrationConstraint x) :
    IsTightSuccessor (weakStateEnv w) (weakStateCocycle w)
      x (x + weakStateArrow w x) := by
  rcases Set.mem_iUnion.mp hx with ⟨k, hk⟩
  have hy : x + weakStateArrow w x = x + Planar.unitVec k := congrArg (fun v => x + v) hk.1
  rw [hy]
  refine ⟨R418.Exist.grid_adj_add_unitVec x k, ?_⟩
  simpa [weakStateEdgeWeight, R418.Exist.nbrEdge] using hk.2

theorem weakState_arrowPath_rays_of_calibration
    {w : WeakState}
    (hcocycle : IsCocycle (weakStateCocycle w))
    (hdom : IsDominated (weakStateEnv w) (weakStateCocycle w))
    (harrow : ∀ x, w ∈ weakArrowCalibrationConstraint x) (x : WeakVertex) :
    arrowPath (weakStateArrow w) x ∈ rays (weakStateEnv w) x ∧
      ∀ i j, i ≤ j →
        weakStateCocycle w (arrowPath (weakStateArrow w) x i)
            (arrowPath (weakStateArrow w) x j) =
          (passageTime (weakStateEnv w) (arrowPath (weakStateArrow w) x i)
            (arrowPath (weakStateArrow w) x j) : ℝ) := by
  have hstep (k : ℕ) : IsTightSuccessor (weakStateEnv w) (weakStateCocycle w)
      (arrowPath (weakStateArrow w) x k) (arrowPath (weakStateArrow w) x (k + 1)) := by
    rw [arrowPath_succ]
    exact weakState_tightSuccessor_of_arrowCalibration w _ (harrow _)
  exact ray_and_calibration_of_tightSteps hcocycle hdom hstep

end AhlbergHoffman.A2.PartB.Ideal
