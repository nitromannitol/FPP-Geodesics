/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Shape.Basic

/-!
# Helpers for the symmetries of the shape norm

For a grid automorphism `f` fixing `0` whose induced configuration map `ω ↦ ω ∘ f_*` preserves `P`,
`T_{ω ∘ f_*}(0, z) = T_ω(0, f z)`; if `μ` is a shape norm, then so is `μ ∘ L`, where the linear map
`L` of the plane extends `f⁻¹`; by uniqueness of the shape norm (`Shape.isShapeNorm_unique`),
`μ ∘ L = μ`. The quarter turn and the reflection are the two cases.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

/-- Passage times of the configuration transported by a grid automorphism. -/
theorem passageTime_mapEdgeSet (f : grid ≃g grid) (ω : Config) (u v : ℤ × ℤ) :
    passageTime (fun e => ω (f.mapEdgeSet e)) u v = passageTime ω (f u) (f v) :=
  Bridge.iInf_dartWeightSum_map f (ωG := fun e => ω (f.mapEdgeSet e)) (ωH := ω)
    (fun _ => rfl) u v

/-- A shape norm is invariant under every linear map extending the inverse of a grid
automorphism that fixes `0` and preserves the law. -/
theorem isShapeNorm_comp_eq {P : Measure Config} [IsProbabilityMeasure P] (f : grid ≃g grid)
    (hf0 : f 0 = 0) (L : Plane →ₗ[ℝ] Plane) (hLinj : Function.Injective L)
    (hL : ∀ z, toPlane (f.symm z) = L (toPlane z))
    (hnorm : ∀ z, ‖toPlane (f.symm z)‖ = ‖toPlane z‖)
    (hmp : MeasurePreserving (fun ω : Config => fun e => ω (f.mapEdgeSet e)) P P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) (x : Plane) : μ.1 (L x) = μ.1 x := by
  set ν : PlaneNorm := ⟨μ.1.comp L, fun x hx => hLinj (by rw [map_zero]; exact μ.2 _ hx)⟩
    with hν
  have hνS : IsShapeNorm P ν := by
    filter_upwards [hmp.quasiMeasurePreserving.ae hμ] with ω hω
    have hc := hω.comp f.symm.injective.tendsto_cofinite
    refine hc.congr fun w => ?_
    simp only [Function.comp_apply]
    rw [passageTime_mapEdgeSet f ω 0 (f.symm w), hf0, RelIso.apply_symm_apply, hnorm w, hL w]
    rfl
  have heq := Shape.isShapeNorm_unique P hμ hνS
  have h := congrArg (fun m : PlaneNorm => m.1 x) heq
  simp only [hν, Seminorm.comp_apply] at h
  exact h.symm

/-- The inverse quarter turn `(x₁, x₂) ↦ (x₂, -x₁)` of the plane, as a linear map. -/
noncomputable def rotInvL : Plane →ₗ[ℝ] Plane where
  toFun x := !₂[x 1, -x 0]
  map_add' x y := by
    ext i
    fin_cases i
    · simp
    · simp only [PiLp.add_apply]
      simp
      ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp

/-- The reflection `(x₁, x₂) ↦ (x₁, -x₂)` of the plane, as a linear map. -/
noncomputable def reflL : Plane →ₗ[ℝ] Plane where
  toFun x := !₂[x 0, -x 1]
  map_add' x y := by
    ext i
    fin_cases i
    · simp
    · simp
      ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp

theorem rotInvL_apply (x : Plane) : rotInvL x = !₂[x 1, -x 0] := rfl

theorem reflL_apply (x : Plane) : reflL x = !₂[x 0, -x 1] := rfl

theorem rotInvL_planeRot (x : Plane) : rotInvL (planeRot x) = x := by
  rw [Convex.eq_iff]
  simp [rotInvL_apply, planeRot]

theorem planeRot_rotInvL (x : Plane) : planeRot (rotInvL x) = x := by
  rw [Convex.eq_iff]
  simp [rotInvL_apply, planeRot]

theorem reflL_eq_planeRefl (x : Plane) : reflL x = planeRefl x := rfl

theorem reflL_reflL (x : Plane) : reflL (reflL x) = x := by
  rw [Convex.eq_iff]
  simp [reflL_apply]

theorem rotInvL_injective : Function.Injective rotInvL :=
  Function.LeftInverse.injective planeRot_rotInvL

theorem reflL_injective : Function.Injective reflL :=
  Function.LeftInverse.injective reflL_reflL

theorem toPlane_gridRot_symm (z : ℤ × ℤ) : toPlane (gridRot.symm z) = rotInvL (toPlane z) := by
  rw [Convex.eq_iff]
  simp [rotInvL_apply, toPlane, gridRot]

theorem toPlane_gridRefl_symm (z : ℤ × ℤ) : toPlane (gridRefl.symm z) = reflL (toPlane z) := by
  rw [Convex.eq_iff]
  simp [reflL_apply, toPlane, gridRefl]

theorem norm_rotInvL (x : Plane) : ‖rotInvL x‖ = ‖x‖ := by
  have : ‖rotInvL x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [Convex.norm_sq_eq, Convex.norm_sq_eq]
    simp [rotInvL_apply]
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

theorem norm_reflL (x : Plane) : ‖reflL x‖ = ‖x‖ := by
  have : ‖reflL x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [Convex.norm_sq_eq, Convex.norm_sq_eq]
    simp [reflL_apply]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

theorem gridRot_zero : gridRot 0 = 0 := by
  simp [gridRot]

theorem gridRefl_zero : gridRefl 0 = 0 := by
  simp [gridRefl]

/-- **Quarter-turn symmetry (helper).** -/
theorem isShapeNorm_planeRot' {P : Measure Config} [IsProbabilityMeasure P]
    (hrot : MeasurePreserving rotateConfig P P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ)
    (x : Plane) : μ.1 (planeRot x) = μ.1 x := by
  have h := isShapeNorm_comp_eq gridRot gridRot_zero rotInvL rotInvL_injective toPlane_gridRot_symm
    (fun z => by rw [toPlane_gridRot_symm, norm_rotInvL]) hrot hμ (planeRot x)
  rw [rotInvL_planeRot] at h
  exact h.symm

/-- **Reflection symmetry (helper).** -/
theorem isShapeNorm_planeRefl' {P : Measure Config} [IsProbabilityMeasure P]
    (hrefl : MeasurePreserving reflectConfig P P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ)
    (x : Plane) : μ.1 (planeRefl x) = μ.1 x :=
  isShapeNorm_comp_eq gridRefl gridRefl_zero reflL reflL_injective toPlane_gridRefl_symm
    (fun z => by rw [toPlane_gridRefl_symm, norm_reflL]) hrefl hμ x

end AhlbergHoffman.A2
