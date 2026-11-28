/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Direction2.Defs
public import AhlbergHoffman.A2.PartB.CornerFlux.Separation.Core

/-!
# Far directions of lattice sequences and the closed semicircles of the velocity

A sequence that is weakly on the left (right) of the velocity has all its far directions in the
closed upper (lower) semicircle.
-/

@[expose] public section

open Filter Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux

open Separation

theorem norm_toPlane_le_nrm (z : Vertex) : ‖toPlane z‖ ≤ nrm z := by
  have h := norm_sq_plane (toPlane z)
  have h0 : (toPlane z) 0 = (z.1 : ℝ) := by simp [toPlane]
  have h1 : (toPlane z) 1 = (z.2 : ℝ) := by simp [toPlane]
  rw [h0, h1] at h
  have : ‖toPlane z‖ ^ 2 ≤ nrm z ^ 2 := by
    rw [h]; unfold nrm
    nlinarith [abs_nonneg (z.1 : ℝ), abs_nonneg (z.2 : ℝ), sq_abs (z.1 : ℝ), sq_abs (z.2 : ℝ)]
  exact le_of_sq_le_sq this (nrm_nonneg z)

theorem nrm_le_two_norm_toPlane (z : Vertex) : nrm z ≤ 2 * ‖toPlane z‖ := by
  have h0 : |(z.1 : ℝ)| ≤ ‖toPlane z‖ := by
    have := PiLp.norm_apply_le (toPlane z) 0
    simpa [toPlane] using this
  have h1 : |(z.2 : ℝ)| ≤ ‖toPlane z‖ := by
    have := PiLp.norm_apply_le (toPlane z) 1
    simpa [toPlane] using this
  unfold nrm; linarith

theorem inner_planeRot_toPlane (v : Plane) (z : Vertex) :
    inner ℝ (planeRot ((‖v‖)⁻¹ • v)) (toPlane z) = (‖v‖)⁻¹ * psi (v 0) (v 1) z := by
  rw [inner_plane]
  simp [planeRot, toPlane, psi]
  ring

theorem inner_planeRot_unitDir (v : Plane) (z : Vertex) :
    inner ℝ (planeRot ((‖v‖)⁻¹ • v)) (unitDir z) =
      (‖toPlane z‖)⁻¹ * ((‖v‖)⁻¹ * psi (v 0) (v 1) z) := by
  unfold unitDir
  rw [inner_smul_right, inner_planeRot_toPlane]

theorem dir_subset_upperArc {v : Plane} (hv : v ≠ 0) {g : ℕ → Vertex}
    (h : WeakLeft (v 0) (v 1) g) : dir g ⊆ upperArc ((‖v‖)⁻¹ • v) := by
  intro u hu
  refine ⟨hu.1, ?_⟩
  by_contra hneg
  rw [not_le] at hneg
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  set η := - inner ℝ (planeRot ((‖v‖)⁻¹ • v)) u with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  have hfreq := (mapClusterPt_iff_frequently.1 hu.2)
    {x | inner ℝ (planeRot ((‖v‖)⁻¹ • v)) x < -(η / 2)}
    ((continuous_const.inner continuous_id).continuousAt.eventually_lt continuousAt_const
      (by simp only [id]; linarith) |>.mono fun x hx => hx)
  have hev := h (η * ‖v‖ / 4) (by positivity)
  obtain ⟨k, hk1, hk2⟩ := (hfreq.and_eventually hev).exists
  rw [Set.mem_ofPred_eq, inner_planeRot_unitDir] at hk1
  have h2 := nrm_le_two_norm_toPlane (g k)
  by_cases hz : ‖toPlane (g k)‖ = 0
  · rw [hz] at hk1; simp at hk1; linarith
  · have hzpos : 0 < ‖toPlane (g k)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    have e : (‖toPlane (g k)‖)⁻¹ * ((‖v‖)⁻¹ * psi (v 0) (v 1) (g k)) =
        psi (v 0) (v 1) (g k) / (‖v‖ * ‖toPlane (g k)‖) := by field_simp
    rw [e, div_lt_iff₀ (by positivity)] at hk1
    have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ η * ‖v‖ / 4)
    nlinarith

theorem dir_subset_lowerArc {v : Plane} (hv : v ≠ 0) {g : ℕ → Vertex}
    (h : WeakRight (v 0) (v 1) g) : dir g ⊆ lowerArc ((‖v‖)⁻¹ • v) := by
  intro u hu
  refine ⟨hu.1, ?_⟩
  by_contra hneg
  rw [not_le] at hneg
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  set η := inner ℝ (planeRot ((‖v‖)⁻¹ • v)) u with hη
  have hη0 : 0 < η := hneg
  have hfreq := (mapClusterPt_iff_frequently.1 hu.2)
    {x | η / 2 < inner ℝ (planeRot ((‖v‖)⁻¹ • v)) x}
    ((isOpen_lt continuous_const (continuous_const.inner continuous_id)).mem_nhds
      (by simp only [Set.mem_ofPred_eq, id]; linarith))
  have hev := h (η * ‖v‖ / 4) (by positivity)
  obtain ⟨k, hk1, hk2⟩ := (hfreq.and_eventually hev).exists
  rw [Set.mem_ofPred_eq, inner_planeRot_unitDir] at hk1
  have h2 := nrm_le_two_norm_toPlane (g k)
  by_cases hz : ‖toPlane (g k)‖ = 0
  · rw [hz] at hk1; simp at hk1; linarith
  · have hzpos : 0 < ‖toPlane (g k)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    have e : (‖toPlane (g k)‖)⁻¹ * ((‖v‖)⁻¹ * psi (v 0) (v 1) (g k)) =
        psi (v 0) (v 1) (g k) / (‖v‖ * ‖toPlane (g k)‖) := by field_simp
    rw [e, lt_div_iff₀ (by positivity)] at hk1
    have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ η * ‖v‖ / 4)
    nlinarith

end AhlbergHoffman.A2.PartB.CornerFlux
