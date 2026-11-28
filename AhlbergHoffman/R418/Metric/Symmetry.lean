/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Metric.Box
public import AhlbergHoffman.Infra.Shape.Unique

/-!
# The `metric` lemma: finite balls and the quarter-turn symmetry of the shape

Two steps:

* `ae_finite_ball`: almost surely every metric ball
  `{y : T(x, y) ≤ r}` is finite, from the uniform shape estimate and `μ ≥ c |·|`;
* `shapeNorm_rot` (quarter turn): the shape norm is invariant under
  `J (x₀, x₁) = (-x₁, x₀)`. The quarter turn of `ℤ²` is a graph automorphism, the induced edge
  permutation preserves the i.i.d. law, so `μ ∘ J⁻¹` is also a shape norm, and the shape norm is
  unique. This is the hypothesis `hJ` of `Infra/Convex/Symmetry` (used in the `geometry` lemma).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.R418

variable {P : Measure Config} {F : Measure ℝ≥0} {μ : PlaneNorm}

/-- **Finite metric balls.** -/
theorem ae_finite_ball [IsProbabilityMeasure P] [IsProbabilityMeasure F] (hP : IsIIDWeights P F)
    (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (r : ℝ), {y : ℤ × ℤ | (passageTime ω x y : ℝ) ≤ r}.Finite := by
  obtain ⟨c, hc, hcμ⟩ := Convex.exists_pos_mul_norm_le μ.2
  filter_upwards [ae_abs_passageTime_sub_le hP hμ] with ω hω x r
  obtain ⟨K, -, hK⟩ := hω (c / 2) (half_pos hc)
  refine (finite_setOf_norm_toPlane_lt ((2 / c) * (r + K + 3 * c / 2 * ‖toPlane x‖) + 1)).subset
    fun y hy => ?_
  simp only [mem_ofPred_eq] at hy ⊢
  have h1 := hK x y
  have h2 := hcμ (toPlane y - toPlane x)
  have h3 : ‖toPlane y‖ - ‖toPlane x‖ ≤ ‖toPlane y - toPlane x‖ := norm_sub_norm_le _ _
  rw [abs_le] at h1
  have h4 : c / 2 * ‖toPlane y‖ ≤ r + K + 3 * c / 2 * ‖toPlane x‖ := by nlinarith
  have h5 : ‖toPlane y‖ ≤ (2 / c) * (r + K + 3 * c / 2 * ‖toPlane x‖) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  linarith

/-! ### The quarter turn -/

/-- The quarter turn `(a, b) ↦ (-b, a)` of `ℤ²`. -/
def rotEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun z := (-z.2, z.1)
  invFun z := (z.2, -z.1)
  left_inv z := by simp
  right_inv z := by simp

/-- The quarter turn as an automorphism of the grid. -/
def rotIso : grid ≃g grid where
  toEquiv := rotEquiv
  map_rel_iff' := by
    intro a b
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp only [grid, SimpleGraph.fromRel_adj, rotEquiv, Equiv.coe_fn_mk, ne_eq, Prod.mk.injEq,
      Prod.mk_add_mk]
    omega

/-- The edge permutation of the quarter turn. -/
def edgeRot : Equiv.Perm Edge := rotIso.mapEdgeSet

theorem passageTime_comp_edgeRot (ω : Config) (x y : ℤ × ℤ) :
    passageTime (ω ∘ edgeRot) x y = passageTime ω (rotEquiv x) (rotEquiv y) :=
  Bridge.iInf_dartWeightSum_map rotIso (ωG := ω ∘ edgeRot) (ωH := ω) (fun _ => rfl) x y

/-- The inverse quarter turn of the plane, `(a, b) ↦ (b, -a)`. -/
noncomputable def rotInvL : Plane →ₗ[ℝ] Plane where
  toFun v := !₂[v 1, -v 0]
  map_add' u v := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp

theorem rotInvL_apply (v : Plane) : rotInvL v = !₂[v 1, -v 0] := rfl

theorem toPlane_rotEquiv_symm (z : ℤ × ℤ) : toPlane (rotEquiv.symm z) = rotInvL (toPlane z) := by
  ext i; fin_cases i <;> simp [toPlane, rotEquiv, rotInvL]

theorem norm_rotInvL (v : Plane) : ‖rotInvL v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp [rotInvL, Fin.sum_univ_two, add_comm]

/-- `μ ∘ J⁻¹` as a norm. -/
noncomputable def rotNorm (μ : PlaneNorm) : PlaneNorm :=
  ⟨μ.1.comp rotInvL, fun v hv => by
    have h := μ.2 _ hv
    have : ‖v‖ = 0 := by rw [← norm_rotInvL v, h, norm_zero]
    exact norm_eq_zero.1 this⟩

/-- **The quarter-turn symmetry of the shape.** -/
theorem shapeNorm_rot [IsProbabilityMeasure P] [IsProbabilityMeasure F] (hP : IsIIDWeights P F)
    (hμ : IsShapeNorm P μ) (x : Plane) : μ.1 !₂[-x 1, x 0] = μ.1 x := by
  have hmp : MeasurePreserving (compEquiv ℝ≥0 edgeRot) P P :=
    measurePreserving_compEquiv hP.1 hP.2 edgeRot
  have hrot : IsShapeNorm P (rotNorm μ) := by
    filter_upwards [hmp.quasiMeasurePreserving.ae hμ] with ω hω
    -- reindex `w = J⁻¹ v`
    have h := hω.comp rotEquiv.symm.injective.tendsto_cofinite
    refine h.congr fun v => ?_
    simp only [Function.comp_apply, coe_compEquiv, passageTime_comp_edgeRot,
      Equiv.apply_symm_apply, toPlane_rotEquiv_symm, norm_rotInvL]
    rfl
  have heq := Shape.isShapeNorm_unique P hrot hμ
  have h := congrArg (fun ν : PlaneNorm => ν.1 !₂[-x 1, x 0]) heq
  simp only [rotNorm, Seminorm.comp_apply, rotInvL_apply] at h
  rw [← h]
  congr 1
  ext i; fin_cases i <;> simp

end AhlbergHoffman.R418
