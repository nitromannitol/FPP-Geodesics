/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.PlaneNorm
public import AhlbergHoffman.Infra.Shape.Lattice
public import AhlbergHoffman.Infra.Shape.Radial

/-!
# Helper lemmas for the finiteness of `C⁺_ε(0)`

Source: Part I, Section 7.

The upper error `E_z(0, b)` is at most `T(0, b) + μ(b)` (triangle inequalities), hence bounded on
bounded sets of displacements `b`. A sequence along which `E_z(0, b) > ε |b| + n` therefore has
`|b| → ∞`, contradicting the sublinear upper bound for large `|b|`.
-/

public section

open Filter Set Topology
open scoped NNReal

namespace AhlbergHoffman.Ordinary.DifferenceExistsBoundAux

/-- The displacement of a difference of lattice points. -/
theorem toPlane_sub (x y : ℤ × ℤ) : toPlane (x - y) = toPlane x - toPlane y := by
  ext i
  fin_cases i <;> simp [toPlane]

/-- The upper error `E_z(0, b)` is at most `T(0, b) + μ(b)`. -/
theorem difference_le_passageTime_add (μ : PlaneNorm) (ω : Config) (b z : ℤ × ℤ) :
    (passageTime ω 0 z : ℝ) - passageTime ω b z - μ.1 (toPlane z) + μ.1 (toPlane (z - b)) ≤
      passageTime ω 0 b + μ.1 (toPlane b) := by
  have h1 : (passageTime ω 0 z : ℝ) ≤ passageTime ω 0 b + passageTime ω b z := by
    exact_mod_cast Shape.passageTime_triangle ω 0 b z
  have h2 : μ.1 (toPlane (z - b)) ≤ μ.1 (toPlane z) + μ.1 (toPlane b) := by
    rw [toPlane_sub]
    exact map_sub_le_add μ.1 _ _
  linarith

/-- Only finitely many lattice points lie in a given ball. -/
theorem finite_norm_toPlane_le (R : ℝ) : {b : ℤ × ℤ | ‖toPlane b‖ ≤ R}.Finite := by
  refine (Shape.box ⌈R⌉₊).finite_toSet.subset fun b hb => ?_
  refine Shape.mem_box ?_
  have h1 : (Shape.supNorm b : ℝ) ≤ ‖toPlane b‖ := Shape.supNorm_le_norm_toPlane b
  have h2 : (Shape.supNorm b : ℝ) ≤ (⌈R⌉₊ : ℝ) := h1.trans (hb.trans (Nat.le_ceil R))
  exact_mod_cast h2

/-- A one-sided bound that is sublinear along every sequence with `N → ∞` and bounded in terms of
`M b` for each `b` is bounded by `ε N b + K`. -/
theorem exists_le_mul_add {N : ℤ × ℤ → ℝ} {E : ℤ × ℤ → ℤ × ℤ → ℝ} {M : ℤ × ℤ → ℝ}
    (hEM : ∀ b z, E b z ≤ M b) (hfin : ∀ R : ℝ, {b | N b ≤ R}.Finite) (hN0 : ∀ b, 0 ≤ N b)
    (H : ∀ b z : ℕ → ℤ × ℤ, Tendsto (fun n => N (b n)) atTop atTop → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, E (b n) (z n) ≤ ε * N (b n)) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ b z, E b z ≤ ε * N b + K := by
  intro ε hε
  by_contra hcon
  push Not at hcon
  choose b z hbz using fun n : ℕ => hcon (n : ℝ)
  have ht : Tendsto (fun n => N (b n)) atTop atTop := by
    rw [tendsto_atTop]
    intro R
    obtain ⟨C, hC⟩ := ((hfin R).image M).bddAbove
    filter_upwards [eventually_gt_atTop ⌈C⌉₊] with n hn
    by_contra hlt
    push Not at hlt
    have h1 : M (b n) ≤ C := hC ⟨b n, hlt.le, rfl⟩
    have h2 := hEM (b n) (z n)
    have h3 := hbz n
    have h4 : C < n := (Nat.le_ceil C).trans_lt (by exact_mod_cast hn)
    have h5 : 0 ≤ ε * N (b n) := mul_nonneg hε.le (hN0 _)
    linarith
  obtain ⟨n, hn⟩ := (H b z ht (ε / 2) (by positivity)).exists
  have h3 := hbz n
  have h5 : 0 ≤ ε * N (b n) := mul_nonneg hε.le (hN0 _)
  have h6 : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith

end AhlbergHoffman.Ordinary.DifferenceExistsBoundAux
