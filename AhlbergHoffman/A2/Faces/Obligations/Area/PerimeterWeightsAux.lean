/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.TimeConstant
public import AhlbergHoffman.A2.Statements.Main.MovingRoots
public import AhlbergHoffman.A2.Shape.Moments
public import AhlbergHoffman.A2.Shape.NormAux

/-!
# Helpers for `perimeter_passageTimes`

Passage times of unit steps (Part II, Section 5.2).

* `perimeterWeightsAux_adj_cases`: the difference of two adjacent lattice points is a unit vector;
* `perimeterWeightsAux_integral_eq`: by translation invariance `E T(x, y) = E T(0, y - x)`;
* `perimeterWeightsAux_exists_bound`: a uniform bound on the means over unit steps;
* `perimeterWeightsAux_timeConstant_le`: `μ(z) ≤ E T(0, z)`;
* `perimeterWeightsAux_part_two`: the almost sure smallness of unit-step passage times in a box.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- The difference of two adjacent lattice points is one of the four unit vectors. -/
theorem perimeterWeightsAux_adj_cases {x y : ℤ × ℤ} (h : grid.Adj x y) :
    y - x = (1, 0) ∨ y - x = (-1, 0) ∨ y - x = (0, 1) ∨ y - x = (0, -1) := by
  simp only [grid, SimpleGraph.fromRel_adj] at h
  obtain ⟨-, h | h⟩ := h
  · rcases h with rfl | rfl
    · left; simp
    · right; right; left; simp
  · rcases h with rfl | rfl
    · right; left; simp
    · right; right; right; simp

/-- By translation invariance, the mean passage time of a step `x → y` is that of `0 → y - x`. -/
theorem perimeterWeightsAux_integral_eq {P : Measure Config} (hinv : IsTranslationInvariant P)
    (x y : ℤ × ℤ) :
    ∫ ω, (passageTime ω x y : ℝ) ∂P = meanPT P (y - x) := by
  have h := integral_passageTime_add_eq_meanPT hinv x (y - x)
  rwa [add_sub_cancel] at h

/-- The time constant is at most the mean passage time `E T(0, z)` (the term `n = 0`). -/
theorem perimeterWeightsAux_timeConstant_le {P : Measure Config} (hinv : IsTranslationInvariant P)
    (z : ℤ × ℤ) : timeConstant P z ≤ meanPT P z := by
  unfold timeConstant
  have hb : BddBelow (Set.range fun n : ℕ =>
      (∫ ω, (passageTime ω 0 ((n + 1) • z) : ℝ) ∂P) / ((n : ℝ) + 1)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (integral_nonneg fun _ => NNReal.coe_nonneg _) (by positivity)
  refine (ciInf_le hb 0).trans (le_of_eq ?_)
  have h := integral_passageTime_add_eq_meanPT hinv 0 z
  simpa only [zero_add, Nat.cast_zero, one_smul, div_one] using h

/-- A uniform bound for the mean passage times of unit steps, and their integrability. -/
theorem perimeterWeightsAux_exists_bound (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    ∃ C : ℝ, ∀ x y : ℤ × ℤ, grid.Adj x y →
      Integrable (fun ω => (passageTime ω x y : ℝ)) P ∧ ∫ ω, (passageTime ω x y : ℝ) ∂P ≤ C := by
  refine ⟨meanPT P (1, 0) + meanPT P (-1, 0) + meanPT P (0, 1) + meanPT P (0, -1), ?_⟩
  intro x y hxy
  refine ⟨integrable_passageTime_of_moment hP.moment x y, ?_⟩
  rw [perimeterWeightsAux_integral_eq hP.ergodic.1]
  have h1 := meanPT_nonneg (P := P) (1, 0)
  have h2 := meanPT_nonneg (P := P) (-1, 0)
  have h3 := meanPT_nonneg (P := P) (0, 1)
  have h4 := meanPT_nonneg (P := P) (0, -1)
  rcases perimeterWeightsAux_adj_cases hxy with h | h | h | h <;> rw [h] <;> linarith

/-- Almost surely, for every `A` and `ε > 0`, all unit steps inside `K_{AN}` have passage time at
most `ε N` for large `N`. -/
theorem perimeterWeightsAux_part_two (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    ∀ᵐ ω ∂P, ∀ (A : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ x y : ℤ × ℤ, grid.Adj x y →
      max |x.1| |x.2| ≤ (A * N : ℕ) → max |y.1| |y.2| ≤ (A * N : ℕ) →
        (passageTime ω x y : ℝ) ≤ ε * N := by
  obtain ⟨C, hC⟩ := perimeterWeightsAux_exists_bound P hP
  filter_upwards [ae_moving_roots_of_assumptionA2 P hP] with ω hω
  intro A ε hε
  filter_upwards [hω (A : ℝ) (ε / 2) (half_pos hε), eventually_ge_atTop ⌈2 * C / ε⌉₊] with N hN hNC
  intro x y hxy hx hy
  have hbox : ∀ z : ℤ × ℤ, max |z.1| |z.2| ≤ ((A * N : ℕ) : ℤ) →
      |(z.1 : ℝ)| ≤ (A : ℝ) * N ∧ |(z.2 : ℝ)| ≤ (A : ℝ) * N := by
    intro z hz
    rw [max_le_iff] at hz
    have h1 : |(z.1 : ℝ)| ≤ ((A * N : ℕ) : ℝ) := by exact_mod_cast hz.1
    have h2 : |(z.2 : ℝ)| ≤ ((A * N : ℕ) : ℝ) := by exact_mod_cast hz.2
    push_cast at h1 h2
    exact ⟨h1, h2⟩
  have h1 := hN x y (hbox x hx) (hbox y hy)
  have h2 : timeConstant P (y - x) ≤ C := by
    refine (perimeterWeightsAux_timeConstant_le hP.ergodic.1 (y - x)).trans ?_
    rw [← perimeterWeightsAux_integral_eq hP.ergodic.1]
    exact (hC x y hxy).2
  have h3 : 2 * C / ε ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNC)
  have h4 : C ≤ ε / 2 * N := by
    rw [div_le_iff₀ hε] at h3
    linarith
  have h5 := (abs_le.1 h1).2
  linarith

end AhlbergHoffman.A2.Faces
