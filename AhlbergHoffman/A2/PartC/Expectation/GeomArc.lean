/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Strip
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Infra.Convex.Basic

/-! # A compact set on which a functional is positive lies in a closed arc where it is positive -/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC

open AhlbergHoffman

theorem expectationGeomArc_continuous (a b : ℝ) :
    Continuous (fun z : Plane => a * z 0 + b * z 1) := by
  fun_prop

theorem expectationGeomArc_convex (a b δ : ℝ) :
    Convex ℝ (Metric.closedBall (0 : Plane) 1 ∩ {x : Plane | δ ≤ a * x 0 + b * x 1}) := by
  refine (convex_closedBall _ _).inter ?_
  intro x hx y hy s t hs ht hst
  simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  obtain rfl : t = 1 - s := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hx hs, mul_le_mul_of_nonneg_left hy ht]

theorem expectationGeomArc_norm_inv_smul {a b δ : ℝ} (hδ : 0 < δ) {x : Plane}
    (hx : x ∈ Metric.closedBall (0 : Plane) 1 ∩ {x : Plane | δ ≤ a * x 0 + b * x 1}) :
    x ≠ 0 ∧ ‖(‖x‖⁻¹ • x)‖ = 1 ∧ δ ≤ a * (‖x‖⁻¹ • x) 0 + b * (‖x‖⁻¹ • x) 1 := by
  obtain ⟨h1, h2⟩ := hx
  have hn : ‖x‖ ≤ 1 := by simpa using h1
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at h2
    linarith
  have hnp : 0 < ‖x‖ := norm_pos_iff.2 hx0
  refine ⟨hx0, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnp.ne']
  · simp only [mem_ofPred_eq] at h2
    simp only [PiLp.smul_apply, smul_eq_mul]
    have : a * (‖x‖⁻¹ * x 0) + b * (‖x‖⁻¹ * x 1) = ‖x‖⁻¹ * (a * x 0 + b * x 1) := by ring
    rw [this]
    have hge : 1 ≤ ‖x‖⁻¹ := by
      rw [one_le_inv₀ hnp]; exact hn
    nlinarith

theorem expectationGeom_exists_arc_of_pos {K : Set Plane} (hK : IsCompact K)
    (hKs : K ⊆ Metric.sphere (0 : Plane) 1) {w : Plane} (hw : w ∈ K) {ξ : ℤ × ℤ}
    (hpos : ∀ z ∈ K, 0 < (ξ.1 : ℝ) * z 0 + (ξ.2 : ℝ) * z 1) :
    ∃ A : Set Plane, A ⊆ Metric.sphere (0 : Plane) 1 ∧ IsCompact A ∧ IsConnected A ∧
      w ∈ A ∧ K ⊆ A ∧ ∀ z ∈ A, 0 < (ξ.1 : ℝ) * z 0 + (ξ.2 : ℝ) * z 1 := by
  have hcont := expectationGeomArc_continuous (ξ.1 : ℝ) (ξ.2 : ℝ)
  obtain ⟨z0, hz0, hmin⟩ := hK.exists_isMinOn ⟨w, hw⟩ hcont.continuousOn
  set δ := (ξ.1 : ℝ) * z0 0 + (ξ.2 : ℝ) * z0 1 with hδ
  have hδpos : 0 < δ := hpos z0 hz0
  have hge : ∀ z ∈ K, δ ≤ (ξ.1 : ℝ) * z 0 + (ξ.2 : ℝ) * z 1 := fun z hz => hmin hz
  set C := Metric.closedBall (0 : Plane) 1 ∩ {x : Plane | δ ≤ (ξ.1 : ℝ) * x 0 + (ξ.2 : ℝ) * x 1}
    with hC
  set A := Metric.sphere (0 : Plane) 1 ∩ {x : Plane | δ ≤ (ξ.1 : ℝ) * x 0 + (ξ.2 : ℝ) * x 1}
    with hA
  have hAC : A ⊆ C := fun x hx => ⟨Metric.sphere_subset_closedBall hx.1, hx.2⟩
  have hKA : K ⊆ A := fun z hz => ⟨hKs hz, hge z hz⟩
  have hclosed : IsClosed A :=
    Metric.isClosed_sphere.inter (isClosed_le continuous_const hcont)
  have hcomp : IsCompact A := (isCompact_sphere 0 1).of_isClosed_subset hclosed inter_subset_left
  have hCconn : IsConnected C := (expectationGeomArc_convex _ _ _).isConnected
    ⟨z0, ⟨by simpa using (hKs hz0).le, hge z0 hz0⟩⟩
  have hcc : ContinuousOn (fun x : Plane => ‖x‖⁻¹ • x) C := by
    refine ContinuousOn.smul (ContinuousOn.inv₀ continuous_norm.continuousOn ?_)
      continuousOn_id
    intro x hx
    exact norm_ne_zero_iff.2 (expectationGeomArc_norm_inv_smul hδpos hx).1
  have himg : (fun x : Plane => ‖x‖⁻¹ • x) '' C = A := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨_, h2, h3⟩ := expectationGeomArc_norm_inv_smul hδpos hx
      exact ⟨by simpa using h2, h3⟩
    · intro y hy
      refine ⟨y, hAC hy, ?_⟩
      have : ‖y‖ = 1 := by simpa using hy.1
      simp [this]
  refine ⟨A, inter_subset_left, hcomp, ?_, hKA hw, hKA, ?_⟩
  · rw [← himg]; exact hCconn.image _ hcc
  · intro z hz
    exact lt_of_lt_of_le hδpos hz.2

end AhlbergHoffman.A2.PartC
