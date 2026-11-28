/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.PartA.EndOrderAux
public import AhlbergHoffman.Infra.Planar.TreeOrder

/-!
# Helpers for the joined line

A tight step `x → y` for a Busemann function `B` followed by a `B`-calibrated ray from `y` is a
geodesic ray from `x` (`joinedLineAux_cat_mem_rays`); the part of a ray meeting the line formed by
two rays from a common root is finite as soon as it coalesces with neither
(`joinedLineAux_finite_inter`).
-/

public section

open Filter Set

namespace AhlbergHoffman.A2.Faces

theorem joinedLineAux_coalesce_symm {g h : ℕ → ℤ × ℤ} (hc : Coalesce g h) : Coalesce h g := by
  obtain ⟨i, j, hij⟩ := hc
  exact ⟨j, i, fun k => (hij k).symm⟩

theorem joinedLineAux_coalesce_trans {g h k : ℕ → ℤ × ℤ} (h₁ : Coalesce g h)
    (h₂ : Coalesce h k) : Coalesce g k := by
  obtain ⟨i, j, hij⟩ := h₁
  obtain ⟨j', l, hjl⟩ := h₂
  refine ⟨i + j', j + l, fun m => ?_⟩
  have e1 := hij (j' + m)
  have e2 := hjl (j + m)
  rw [show i + j' + m = i + (j' + m) by omega, e1, show j + (j' + m) = j' + (j + m) by omega, e2,
    show j + l + m = l + (j + m) by omega]

/-- A Busemann function of one path is a Busemann function of every path coalescing with it. -/
theorem joinedLineAux_isBusemann_of_coalesce {ω : Config} {g h : ℕ → ℤ × ℤ}
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω g B) (hc : Coalesce g h) : IsBusemann ω h B := by
  obtain ⟨a, c, hac⟩ := hc
  intro x y
  have h1 := (hB x y).comp (tendsto_add_atTop_nat a)
  rw [← tendsto_add_atTop_iff_nat c]
  refine h1.congr fun n => ?_
  simp only [Function.comp_apply, add_comm _ a, add_comm _ c, hac n]

/-- The cost of a segment of a path with tight steps is the increment of the cocycle. -/
theorem joinedLineAux_walkCost_eq {ω : Config} {b : ℤ × ℤ → ℤ × ℤ → ℝ} {g : ℕ → ℤ × ℤ}
    (hb : IsCocycle b) (hstep : ∀ k, IsTightSuccessor ω b (g k) (g (k + 1))) (i n : ℕ) :
    (walkCost ω (raySegment g (fun k => (hstep k).choose) i n) : ℝ) = b (g i) (g (i + n)) := by
  let hadj : ∀ k, grid.Adj (g k) (g (k + 1)) := fun k => (hstep k).choose
  have hweight (k : ℕ) : b (g k) (g (k + 1)) = (ω ⟨s(g k, g (k + 1)), hadj k⟩ : ℝ) :=
    (hstep k).choose_spec
  induction n with
  | zero =>
      have h0 : walkCost ω (SimpleGraph.Walk.nil : grid.Walk (g i) (g i)) = 0 := rfl
      simp only [raySegment, h0, Nat.add_zero, NNReal.coe_zero]
      have hdiag := hb (g i) (g i) (g i)
      linarith
  | succ n ih =>
      have hrec : (walkCost ω (raySegment g hadj i (n + 1)) : ℝ) =
          (walkCost ω (raySegment g hadj i n) : ℝ) +
            (ω ⟨s(g (i + n), g (i + (n + 1))), hadj (i + n)⟩ : ℝ) := by
        rw [raySegment, SimpleGraph.Walk.concat_eq_append, Glue.walkCost_append, NNReal.coe_add]
        have h1 : walkCost ω (SimpleGraph.Walk.cons (hadj (i + n)) SimpleGraph.Walk.nil :
            grid.Walk (g (i + n)) (g (i + n + 1))) = ω ⟨s(g (i + n), g (i + n + 1)), hadj (i + n)⟩ := by
          rw [Glue.walkCost_cons]
          simp [walkCost]
        rw [h1]
        rfl
      simp only [Nat.add_succ] at hrec ⊢
      rw [hrec, ih, ← hweight (i + n)]
      exact (hb (g i) (g (i + n)) (g ((i + n) + 1))).symm

/-- A path whose steps are tight for a dominated cocycle is a geodesic ray. -/
theorem joinedLineAux_isRay_of_tightSteps {ω : Config} {b : ℤ × ℤ → ℤ × ℤ → ℝ} {g : ℕ → ℤ × ℤ}
    (hb : IsCocycle b) (hdom : IsDominated ω b)
    (hstep : ∀ k, IsTightSuccessor ω b (g k) (g (k + 1))) : IsRay ω g := by
  let hadj : ∀ k, grid.Adj (g k) (g (k + 1)) := fun k => (hstep k).choose
  refine ⟨hadj, fun i n => ?_⟩
  have hsum := joinedLineAux_walkCost_eq hb hstep i n
  have hupper := (le_abs_self (b (g i) (g (i + n)))).trans (hdom _ _)
  rw [← hsum] at hupper
  have hlower : passageTime ω (g i) (g (i + n)) ≤ walkCost ω (raySegment g hadj i n) :=
    Glue.passageTime_le ω _
  have hlower' : (passageTime ω (g i) (g (i + n)) : ℝ) ≤
      (walkCost ω (raySegment g hadj i n) : ℝ) := by exact_mod_cast hlower
  exact_mod_cast le_antisymm hupper hlower'

/-- Every step of a calibrated ray is tight for the Busemann function. -/
theorem joinedLineAux_tightStep {ω : Config} {g : ℕ → ℤ × ℤ} {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    (hRay : IsRay ω g) (hB : IsBusemann ω g B) (k : ℕ) :
    IsTightSuccessor ω B (g k) (g (k + 1)) := by
  have hcal := R418.isBusemann_calibration hB hRay (Nat.le_succ k)
  obtain ⟨hadj, hgeo⟩ := hRay
  have hgeo1 := congrArg (fun t : NNReal => (t : ℝ)) (hgeo k 1)
  have hcost : (walkCost ω (raySegment g hadj k 1) : ℝ) =
      (ω ⟨s(g k, g (k + 1)), hadj k⟩ : ℝ) := by
    have h1 : walkCost ω (raySegment g hadj k 1) = ω ⟨s(g k, g (k + 1)), hadj k⟩ := by
      change walkCost ω (SimpleGraph.Walk.cons (hadj k) SimpleGraph.Walk.nil) = _
      rw [Glue.walkCost_cons]
      simp [walkCost]
    rw [h1]
  refine ⟨hadj k, ?_⟩
  calc B (g k) (g (k + 1)) = passageTime ω (g k) (g (k + 1)) := hcal
    _ = (walkCost ω (raySegment g hadj k 1) : ℝ) := hgeo1.symm
    _ = (ω ⟨s(g k, g (k + 1)), hadj k⟩ : ℝ) := hcost

/-- The tight step `x → y` followed by the `B`-calibrated ray `g` from `y` is a geodesic ray from `x`. -/
theorem joinedLineAux_cat_mem_rays {ω : Config} {B : ℤ × ℤ → ℤ × ℤ → ℝ} {x y : ℤ × ℤ}
    {g : ℕ → ℤ × ℤ} (hB : IsBusemann ω g B) (hg : g ∈ rays ω y)
    (hxy : IsTightSuccessor ω B x y) :
    (fun k : ℕ => if k = 0 then x else g (k - 1)) ∈ rays ω x := by
  refine ⟨by simp, joinedLineAux_isRay_of_tightSteps (R418.isBusemann_add hB)
    (fun u v => R418.isBusemann_abs_le hB u v) fun k => ?_⟩
  rcases k with _ | k
  · have h0 : g 0 = y := hg.1
    simpa [h0] using hxy
  · simpa using joinedLineAux_tightStep hg.2 hB k

/-- A ray that coalesces with neither of two rays from a common root meets the line they form
(with the root and the second ray replaced by a step from `x` into a ray from `y`) only finitely
often. -/
theorem joinedLineAux_finite_inter {ω : Config} (hω : IsMetricConfig ω) {x y : ℤ × ℤ}
    {a b d : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x) (hb : b ∈ rays ω y) (hd : d ∈ rays ω (d 0))
    (hda : ¬ Coalesce d a) (hdb : ¬ Coalesce d b) :
    (range d ∩ range (Planar.lineOfRays a
      (fun k : ℕ => if k = 0 then x else b (k - 1)))).Finite := by
  have ha' : a ∈ rays ω (a 0) := by rw [ha.1]; exact ha
  have hb' : b ∈ rays ω (b 0) := by rw [hb.1]; exact hb
  have h1 := PartA.finite_range_inter_of_not_coalesce hω hd ha' hda
  have h2 := PartA.finite_range_inter_of_not_coalesce hω hd hb' hdb
  refine ((h1.union h2).union (Set.finite_singleton x)).subset ?_
  rintro z ⟨hzd, hzl⟩
  rcases Planar.range_lineOfRays_subset _ _ hzl with hza | ⟨k, hk⟩
  · exact Or.inl (Or.inl ⟨hzd, hza⟩)
  · by_cases hk0 : k = 0
    · right
      simpa [hk0] using hk.symm
    · left; right
      refine ⟨hzd, k - 1, ?_⟩
      simpa [hk0] using hk

end AhlbergHoffman.A2.Faces
