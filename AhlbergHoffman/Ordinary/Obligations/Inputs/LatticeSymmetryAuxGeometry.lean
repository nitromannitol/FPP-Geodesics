/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Infra.Shape.Unique
public import AhlbergHoffman.Infra.Ergodic.IIDPermutationEquiv
public import AhlbergHoffman.Bridge.IsoWalk

/-!
# Lattice symmetries of the shape norm: the grid automorphisms and their transport

Source: Part I, Section 2 (the shape theorem gives a lattice-symmetric norm), Part I, Sections 6 and 8.

A grid automorphism `φ` that fixes the origin and is an involution permutes the edges, hence preserves every i.i.d.
law (`measurePreserving_compEquiv`), and transforms passage times by `T(ω ∘ φ, x, y) = T(ω, φ x, φ y)`. If `L` is a
linear isometry of the plane with `toPlane (φ z) = L (toPlane z)`, then `μ ∘ L` is again a shape norm
(`isShapeNorm_compNorm`). Applied to the coordinate swap and to the reflection of the first coordinate, uniqueness
of the shape norm then makes `μ` invariant under both.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

namespace AhlbergHoffman.Ordinary.LatticeSymmetryAux

/-! ### The two grid automorphisms -/

/-- The coordinate swap `(a, b) ↦ (b, a)` as an automorphism of the grid. -/
def swapIso : grid ≃g grid where
  toEquiv := Equiv.prodComm ℤ ℤ
  map_rel_iff' := by
    intro a b
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp only [grid, SimpleGraph.fromRel_adj, Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.mk_add_mk,
      Prod.mk.injEq, ne_eq]
    omega

/-- The reflection `(a, b) ↦ (-a, b)` of the first coordinate, as an equivalence of `ℤ²`. -/
def reflEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun z := (-z.1, z.2)
  invFun z := (-z.1, z.2)
  left_inv z := by simp
  right_inv z := by simp

/-- The reflection of the first coordinate as an automorphism of the grid. -/
def reflIso : grid ≃g grid where
  toEquiv := reflEquiv
  map_rel_iff' := by
    intro a b
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp only [grid, SimpleGraph.fromRel_adj, reflEquiv, Equiv.coe_fn_mk, ne_eq, Prod.mk.injEq,
      Prod.mk_add_mk]
    omega

/-! ### The corresponding linear isometries of the plane -/

/-- The coordinate swap of the plane, `(x₀, x₁) ↦ (x₁, x₀)`. -/
noncomputable def swapL : Plane →ₗ[ℝ] Plane where
  toFun v := !₂[v 1, v 0]
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp

/-- The reflection of the first coordinate of the plane, `(x₀, x₁) ↦ (-x₀, x₁)`. -/
noncomputable def reflL : Plane →ₗ[ℝ] Plane where
  toFun v := !₂[-v 0, v 1]
  map_add' u v := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp

theorem swapL_apply (v : Plane) : swapL v = !₂[v 1, v 0] := rfl

theorem reflL_apply (v : Plane) : reflL v = !₂[-v 0, v 1] := rfl

theorem norm_swapL (v : Plane) : ‖swapL v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp [swapL, Fin.sum_univ_two, add_comm]

theorem norm_reflL (v : Plane) : ‖reflL v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp [reflL, Fin.sum_univ_two]

theorem toPlane_swap (z : ℤ × ℤ) : toPlane (swapIso z) = swapL (toPlane z) := by
  ext i; fin_cases i <;> simp [toPlane, swapL, swapIso]

theorem toPlane_refl (z : ℤ × ℤ) : toPlane (reflIso z) = reflL (toPlane z) := by
  ext i; fin_cases i <;> simp [toPlane, reflL, reflIso, reflEquiv]

/-! ### Transport of the shape norm along an involutive automorphism -/

/-- A norm composed with a linear isometry of the plane. -/
noncomputable def compNorm (μ : PlaneNorm) (L : Plane →ₗ[ℝ] Plane) (hL : ∀ v, ‖L v‖ = ‖v‖) : PlaneNorm :=
  ⟨μ.1.comp L, fun v hv => by
    have h := μ.2 _ hv
    have : ‖v‖ = 0 := by rw [← hL v, h, norm_zero]
    exact norm_eq_zero.1 this⟩

theorem compNorm_apply (μ : PlaneNorm) (L : Plane →ₗ[ℝ] Plane) (hL : ∀ v, ‖L v‖ = ‖v‖) (x : Plane) :
    (compNorm μ L hL).1 x = μ.1 (L x) := rfl

/-- Passage times of the configuration transported by a grid automorphism. -/
theorem passageTime_comp_mapEdgeSet (φ : grid ≃g grid) (ω : Config) (x y : ℤ × ℤ) :
    passageTime (ω ∘ φ.mapEdgeSet) x y = passageTime ω (φ x) (φ y) :=
  AhlbergHoffman.Bridge.iInf_dartWeightSum_map φ (ωG := ω ∘ φ.mapEdgeSet) (ωH := ω) (fun _ => rfl) x y

/-- **Transport of the shape norm.** If `φ` is a grid automorphism which fixes the origin and is an involution, and
`L` is a linear isometry of the plane implementing `φ` on lattice points, then `μ ∘ L` is a shape norm whenever `μ`
is one, for an i.i.d. law. -/
theorem isShapeNorm_compNorm {P : Measure Config} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F) (φ : grid ≃g grid) (hφ0 : φ 0 = 0) (hφφ : ∀ z, φ (φ z) = z)
    (L : Plane →ₗ[ℝ] Plane) (hL : ∀ z, toPlane (φ z) = L (toPlane z)) (hLn : ∀ v, ‖L v‖ = ‖v‖)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) : IsShapeNorm P (compNorm μ L hLn) := by
  have hmp := AhlbergHoffman.measurePreserving_compEquiv hP.1 hP.2 φ.mapEdgeSet
  filter_upwards [hmp.quasiMeasurePreserving.ae hμ] with ω hω
  rw [AhlbergHoffman.coe_compEquiv] at hω
  have h := hω.comp φ.injective.tendsto_cofinite
  refine h.congr fun z ↦ ?_
  simp only [Function.comp_apply]
  rw [passageTime_comp_mapEdgeSet, hφ0, hφφ, hL, hLn]
  rfl

/-- **Invariance of the shape norm** under an involutive automorphism of the grid fixing the origin and implemented
by a linear isometry of the plane. -/
theorem shapeNorm_comp_eq {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) (φ : grid ≃g grid) (hφ0 : φ 0 = 0)
    (hφφ : ∀ z, φ (φ z) = z) (L : Plane →ₗ[ℝ] Plane) (hL : ∀ z, toPlane (φ z) = L (toPlane z))
    (hLn : ∀ v, ‖L v‖ = ‖v‖) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) (x : Plane) :
    μ.1 (L x) = μ.1 x := by
  have h := AhlbergHoffman.Shape.isShapeNorm_unique P (isShapeNorm_compNorm hP φ hφ0 hφφ L hL hLn hμ) hμ
  exact congrArg (fun ν : PlaneNorm => ν.1 x) h

end AhlbergHoffman.Ordinary.LatticeSymmetryAux
