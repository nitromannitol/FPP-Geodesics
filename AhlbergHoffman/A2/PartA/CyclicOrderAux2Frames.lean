/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Chart
public import AhlbergHoffman.R418.Geometry.Frame

/-!
# Coordinates of lattice frames on the Euclidean plane and on direction sets
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartA

open R418

noncomputable def frameCoordinates (F : Frame) : Plane ≃ₗᵢ[ℝ] Plane :=
  (OrthonormalBasis.mk F.orth (by
    rw [top_le_iff]
    exact F.orth.linearIndependent.span_eq_top_of_card_eq_finrank (by simp))).repr

theorem frameCoordinates_fst (F : Frame) (p : Plane) :
    frameCoordinates F p 0 = inner ℝ F.e₁ p := by
  simp only [frameCoordinates, OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_mk,
    Matrix.cons_val_zero]

theorem frameCoordinates_snd (F : Frame) (p : Plane) :
    frameCoordinates F p 1 = inner ℝ F.e₂ p := by
  simp only [frameCoordinates, OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_mk,
    Matrix.cons_val_one, Matrix.cons_val_zero]

theorem frameCoordinates_toPlane (F : Frame) (z : ℤ × ℤ) :
    frameCoordinates F (toPlane z) = toPlane (F.R z) := by
  apply (Convex.eq_iff _ _).mpr
  exact ⟨(frameCoordinates_fst F _).trans (F.fst_eq z).symm,
    (frameCoordinates_snd F _).trans (F.snd_eq z).symm⟩

theorem unitDir_frame (F : Frame) (z : ℤ × ℤ) :
    unitDir (F.R z) = frameCoordinates F (unitDir z) := by
  have hn : ‖toPlane (F.R z)‖ = ‖toPlane z‖ := by
    rw [← frameCoordinates_toPlane, (frameCoordinates F).norm_map]
  rw [unitDir, hn, ← frameCoordinates_toPlane, unitDir, map_smul]

theorem dir_frame (F : Frame) (g : ℕ → ℤ × ℤ) :
    dir (F.R ∘ g) = frameCoordinates F '' dir g := by
  ext u
  constructor
  · intro hu
    refine ⟨(frameCoordinates F).symm u, ⟨?_, ?_⟩, (frameCoordinates F).apply_symm_apply u⟩
    · rw [(frameCoordinates F).symm.norm_map]
      exact hu.1
    · have h := hu.2.continuousAt_comp (frameCoordinates F).symm.continuous.continuousAt
      simpa only [Function.comp_def, unitDir_frame, LinearIsometryEquiv.symm_apply_apply] using h
  · rintro ⟨v, hv, rfl⟩
    refine ⟨by rw [(frameCoordinates F).norm_map]; exact hv.1, ?_⟩
    have h := hv.2.continuousAt_comp (frameCoordinates F).continuous.continuousAt
    simpa only [Function.comp_def, unitDir_frame] using h

theorem frame_transverse_vector (F : Frame) :
    toPlane (F.R.symm (0, 1)) = F.e₂ := by
  apply (frameCoordinates F).injective
  rw [frameCoordinates_toPlane, F.R.apply_symm_apply]
  apply (Convex.eq_iff _ _).mpr
  rw [frameCoordinates_fst, frameCoordinates_snd]
  have horth := Convex.frame_inner F.orth
  have hnorm := Convex.frame_norm_snd F.orth
  simp only [real_inner_self_eq_norm_sq, hnorm, one_pow, horth]
  simp [toPlane]

end AhlbergHoffman.A2.PartA
