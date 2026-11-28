/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.ThinNorms
import Mathlib.Tactic

/-! # Uniform deterministic matching of compressed lattices -/

public noncomputable section

open MeasureTheory Set

namespace AhlbergHoffman.Strict.R415.P4

/-- A single displacement bound works for every allowed deterministic
matrix. The permutation is chosen before observing the random field. -/
theorem thin_matching_uniform (Λ : Submodule ℤ Plane)
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (g : ThinGeometryData)
    {F : ℝ} (hF : 0 < F) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ E ∈ g.matrices, ∃ ψ : Λ ≃ Λ,
      ∀ z, ‖(ψ z : Plane) - matrixMap (thinMatrix g E F) z‖ ≤ b := by
  let basis := (Module.Free.chooseBasis ℤ Λ).ofZLatticeBasis ℝ
  let Q := ZSpan.fundamentalDomain basis
  have hQ := ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ Λ) (volume : Measure Plane)
  obtain ⟨R,hR0,hR⟩ := (ZSpan.fundamentalDomain_isBounded basis).exists_pos_norm_le
  obtain ⟨M,hM0,hM⟩ := thin_operator_bound g F
  refine ⟨M*R+R, by positivity, fun E hE => ?_⟩
  have hdet : (matrixMap (thinMatrix g E F)).det = 1 := by
    change LinearMap.det (Matrix.toLin' (thinMatrix g E F)) = (1 : ℝ)
    rw [LinearMap.det_toLin', thinMatrix_det g hE hF]
  let T := (matrixMap (thinMatrix g E F)).toContinuousLinearEquivOfDetNeZero
    (by rw [hdet]; exact one_ne_zero)
  have hTeq (z : Plane) : T z = matrixMap (thinMatrix g E F) z :=
    ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero_apply _ _ _
  have hTd : |LinearMap.det (T : Plane →ₗ[ℝ] Plane)| = 1 := by
    change |(T : Plane →L[ℝ] Plane).det| = 1
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero, hdet, abs_one]
  obtain ⟨ψ,hψ⟩ := lattice_matching_of_fundamentalDomain Λ volume T hTd 0 Q hQ
    (ZSpan.fundamentalDomain_isBounded basis)
  refine ⟨ψ, fun z => ?_⟩
  obtain ⟨q,hq,q',hq',heq⟩ := hψ z
  rw [add_zero, hTeq] at heq
  rw [heq, hTeq]
  exact (norm_sub_le _ _).trans (add_le_add
    (((matrixMap _).le_opNorm q).trans (mul_le_mul (hM E hE) (hR q hq)
      (norm_nonneg _) hM0)) (hR q' hq'))

end AhlbergHoffman.Strict.R415.P4
