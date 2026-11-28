/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.PlaneNorm
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Infra.Shape.Radial
public import AhlbergHoffman.Infra.Shape.Lattice
public import AhlbergHoffman.R418.Basic.Plane
public import AhlbergHoffman.R418.Metric.Moving

/-!
# Deterministic helpers for the uniform bound (7.4)

Source: Part I, Section 7. Three deterministic ingredients:

* the algebra of `E_z(a, b) = T(a, z) - T(b, z) - μ(z - a) + μ(z - b)`: additivity at the same terminal,
  antisymmetry, and the bound `E_z(a, c) ≤ T(a, c) + μ(c - a)` (Part I, Section 7);
* `exists_good_near`: if the bad sites have small density in all large boxes, every site `a` has a good site `c`
  within sup distance `k` (the density argument of (M), here with a free radius);
* `errTerm_le_of_envAct_mem`: the root-0 upper bound at the shifted environment is the root-`p` upper bound.
-/

@[expose] public section

namespace AhlbergHoffman.Ordinary.UniformBoundAux

/-- **The error `E_z(a, b)`** (Part I, Section 7): `T(a, z) - T(b, z) - μ(z - a) + μ(z - b)`. -/
noncomputable def errTerm (μ : PlaneNorm) (ω : Config) (a b z : ℤ × ℤ) : ℝ :=
  (passageTime ω a z : ℝ) - passageTime ω b z - μ.1 (toPlane (z - a)) + μ.1 (toPlane (z - b))

/-- Additivity at the very same terminal: `E_z(a, b) = E_z(a, c) + E_z(c, b)` (Part I, Section 7). -/
theorem errTerm_add (μ : PlaneNorm) (ω : Config) (a b c z : ℤ × ℤ) :
    errTerm μ ω a b z = errTerm μ ω a c z + errTerm μ ω c b z := by
  unfold errTerm
  ring

/-- Antisymmetry: `E_z(b, a) = -E_z(a, b)` (Part I, Section 7). -/
theorem errTerm_swap (μ : PlaneNorm) (ω : Config) (a b z : ℤ × ℤ) :
    errTerm μ ω b a z = -errTerm μ ω a b z := by
  unfold errTerm
  ring

/-- The one-sided bound `E_z(a, c) ≤ T(a, c) + μ(c - a)`, uniformly in `z` (Part I, Section 7). -/
theorem errTerm_le (μ : PlaneNorm) (ω : Config) (a c z : ℤ × ℤ) :
    errTerm μ ω a c z ≤ passageTime ω a c + μ.1 (toPlane (c - a)) := by
  have h1 : (passageTime ω a z : ℝ) ≤ passageTime ω a c + passageTime ω c z := by
    exact_mod_cast Shape.passageTime_triangle ω a c z
  have h2 : μ.1 (toPlane (z - c)) ≤ μ.1 (toPlane (z - a)) + μ.1 (toPlane (c - a)) := by
    have := map_sub_le_add μ.1 (toPlane (z - a)) (toPlane (c - a))
    rwa [← R418.toPlane_sub, sub_sub_sub_cancel_right] at this
  unfold errTerm
  linarith

/-- **Good sites near every site.** If the bad sites have density at most `θ` in every box of radius `r ≥ r₀`, every
site `a` has a good site within sup distance `k`, as soon as `‖a‖∞ + k ≤ s`, `r₀ ≤ s` and
`θ (2 s + 1)² < (2 k + 1)²`. -/
theorem exists_good_near {bad : ℤ × ℤ → Prop} [DecidablePred bad] {θ : ℝ} {r₀ s k : ℕ}
    (hcount : ∀ r ≥ r₀, (((Shape.box r).filter bad).card : ℝ) ≤ θ * (2 * r + 1) ^ 2)
    {a : ℤ × ℤ} (ha : Shape.supNorm a + k ≤ s) (hs : r₀ ≤ s)
    (hθ : θ * (2 * s + 1) ^ 2 < (2 * k + 1) ^ 2) :
    ∃ p, ¬ bad p ∧ Shape.supNorm (p - a) ≤ k := by
  by_contra hall
  push Not at hall
  have hsub : (Shape.box k).map (addRightEmbedding a) ⊆ (Shape.box s).filter bad := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hp
    have hqk : Shape.supNorm q ≤ k := by
      simp only [Shape.box, Finset.mem_product, Finset.mem_Icc] at hq
      simp only [Shape.supNorm, max_le_iff]
      omega
    refine Finset.mem_filter.2 ⟨Shape.mem_box ?_, ?_⟩
    · have := R418.supNorm_add_le q a
      simp only [addRightEmbedding_apply] at *
      omega
    · by_contra hb
      have := hall (q + a) hb
      simp only [add_sub_cancel_right] at this
      omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map, Shape.card_box] at hcard
  have hc := hcount s hs
  have hcard' : ((2 * k + 1) ^ 2 : ℝ) ≤ θ * (2 * (s : ℝ) + 1) ^ 2 :=
    le_trans (by exact_mod_cast hcard) hc
  linarith

/-- If the shifted environment `envAct p ω` satisfies the root-0 upper bound
`T(0, z) - T(b, z) - μ(z) + μ(z - b) ≤ ε |b| + K` for all `b, z`, then `ω` satisfies the root-`p` bound
`E_z(p, b) ≤ ε |b - p| + K`. -/
theorem errTerm_le_of_envAct {μ : PlaneNorm} {ω : Config} {p : ℤ × ℤ} {ε K : ℝ}
    (h : ∀ b z : ℤ × ℤ, (passageTime (R418.envAct p ω) 0 z : ℝ) - passageTime (R418.envAct p ω) b z -
      μ.1 (toPlane z) + μ.1 (toPlane (z - b)) ≤ ε * ‖toPlane b‖ + K) (b z : ℤ × ℤ) :
    errTerm μ ω p b z ≤ ε * ‖toPlane (b - p)‖ + K := by
  have := h (b - p) (z - p)
  simp only [R418.passageTime_envAct, zero_add, sub_add_cancel, sub_sub_sub_cancel_right] at this
  unfold errTerm
  exact this

end AhlbergHoffman.Ordinary.UniformBoundAux
