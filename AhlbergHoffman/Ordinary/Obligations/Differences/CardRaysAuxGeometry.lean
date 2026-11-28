/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.PlaneNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Infra.Convex.Circle
public import AhlbergHoffman.Bigeo.Part2.GainBoundAux2
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Continuum many rays: cardinality bookkeeping

Source: Part I, Section 7 (2.4: continuum many rays at every root).

* `exists_injective_isSupporting`: a continuum of distinct supporting forms, with normal directions `(1, t)/|(1, t)|`;
* `mk_paths`: there are exactly continuum many paths in `ℤ²`, so `rays ω x` has at most continuum elements;
* `continuum_le_mk_rays`: realizing every form of an injective family `ℝ → forms` by a ray with that Busemann slope
  gives continuum many rays, because a ray has at most one slope.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Ordinary.CardRaysAux

/-- A continuum of distinct supporting forms: the supports with normal directions `(1, t) / |(1, t)|`, `t ∈ ℝ`. -/
theorem exists_injective_isSupporting (μ : PlaneNorm) :
    ∃ σ : ℝ → (Plane →L[ℝ] ℝ), (∀ t, IsSupporting μ (σ t)) ∧ Function.Injective σ := by
  have hv0 : ∀ t : ℝ, (!₂[1, t] : Plane) ≠ 0 := fun t h => by
    have := congrArg (fun w : Plane => w 0) h
    simp at this
  have ha : ∀ t : ℝ, ‖‖(!₂[1, t] : Plane)‖⁻¹ • (!₂[1, t] : Plane)‖ = 1 := fun t => by
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 (hv0 t))
  have hainj : Function.Injective fun t : ℝ => ‖(!₂[1, t] : Plane)‖⁻¹ • (!₂[1, t] : Plane) := by
    intro s t h
    have h0 := congrArg (fun w : Plane => w 0) h
    have h1 := congrArg (fun w : Plane => w 1) h
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one] at h0 h1
    rw [h0] at h1
    exact mul_left_cancel₀ (inv_ne_zero (norm_ne_zero_iff.2 (hv0 t))) h1
  choose σ hσ hσa using fun t => Convex.exists_isSupporting_normalDir μ.2 (ha t)
  refine ⟨σ, hσ, fun s t h => hainj ?_⟩
  simp only
  rw [← hσa s, ← hσa t, h]

/-- There are exactly continuum many paths in `ℤ²`. -/
theorem mk_paths : Cardinal.mk (ℕ → ℤ × ℤ) = Cardinal.continuum := by
  rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_eq_aleph0 (ℤ × ℤ),
    Cardinal.mk_nat, Cardinal.aleph0_power_aleph0]

/-- The set of rays from a root has at most continuum many elements (it is a set of paths). -/
theorem mk_rays_le (ω : Config) (x : ℤ × ℤ) : Cardinal.mk (rays ω x) ≤ Cardinal.continuum :=
  (Cardinal.mk_set_le _).trans mk_paths.le

/-- If every form of an injective family `σ : ℝ → forms` is the Busemann slope of some ray from `x`, there are at
least continuum many rays from `x`: a ray has at most one slope, so the chosen rays are distinct. -/
theorem continuum_le_mk_rays {ω : Config} {x : ℤ × ℤ} {σ : ℝ → (Plane →L[ℝ] ℝ)} (hσ : Function.Injective σ)
    (hr : ∀ t, ∃ g ∈ rays ω x, BusemannLinearTo ω g (σ t)) :
    Cardinal.continuum ≤ Cardinal.mk (rays ω x) := by
  choose r hr hrl using hr
  rw [← Cardinal.mk_real]
  refine Cardinal.mk_le_of_injective (f := fun t => (⟨r t, hr t⟩ : rays ω x)) fun s t hst => ?_
  have hst' : r s = r t := congrArg Subtype.val hst
  refine hσ (Bigeo.Part2.eq_of_busemannLinearTo_same (hrl s) ?_)
  rw [hst']
  exact hrl t

end AhlbergHoffman.Ordinary.CardRaysAux
