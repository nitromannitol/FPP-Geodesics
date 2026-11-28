/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.PlaneNorm
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Helpers for the contact arc of a supporting form: connectedness and an open half plane -/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.Prescribed

/-- Radial normalization commutes with positive scaling. -/
theorem contactArcAux_normalize_pos_smul {c : ℝ} (hc : 0 < c) (z : Plane) :
    ‖c • z‖⁻¹ • (c • z) = ‖z‖⁻¹ • z := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul, mul_inv_rev,
    mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- The contact arc of a supporting form is connected: it is the radial image of the convex
contact face `{μ ≤ 1, r = 1}`. -/
theorem contactArcAux_isConnected {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) : IsConnected (contactArc μ r) := by
  let F : Set Plane := {q | μ.1 q ≤ 1 ∧ r q = 1}
  have hFne : F.Nonempty := by
    obtain ⟨q, hμq, hrq, -⟩ := hr
    exact ⟨q, hμq.le, hrq⟩
  have hFconv : Convex ℝ F := by
    intro x hx y hy s t hs ht hst
    constructor
    · calc
        μ.1 (s • x + t • y) ≤ μ.1 (s • x) + μ.1 (t • y) := map_add_le_add μ.1 _ _
        _ = s * μ.1 x + t * μ.1 y := by
          rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg hs, abs_of_nonneg ht]
        _ ≤ s + t := by nlinarith only [hx.1, hy.1, hs, ht]
        _ = 1 := hst
    · simp only [map_add, map_smul, smul_eq_mul, hx.2, hy.2, mul_one, hst]
  have hFzero (q : Plane) (hq : q ∈ F) : q ≠ 0 := by
    intro he
    have hh := hq.2
    simp only [he, map_zero, zero_ne_one] at hh
  have hcont : ContinuousOn (fun q : Plane => ‖q‖⁻¹ • q) F := by
    intro q hq
    exact ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr (hFzero q hq))).smul
      continuous_id.continuousAt).continuousWithinAt
  have himage : (fun q : Plane => ‖q‖⁻¹ • q) '' F = contactArc μ r := by
    have hrle : ∀ q : Plane, r q ≤ μ.1 q :=
      (Convex.le_iff_forall_le μ.2).mp hr.choose_spec.2.2
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hqn := norm_pos_iff.mpr (hFzero q hq)
      have hμq : μ.1 q = 1 := le_antisymm hq.1 (by simpa only [hq.2] using hrle q)
      constructor
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hqn.ne']
      · rw [map_smul_eq_mul, map_smul, smul_eq_mul, hμq, hq.2, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hqn.le)]
    · intro hx
      have hx0 : x ≠ 0 := by
        intro h
        have hh := hx.1
        simp only [h, norm_zero, zero_ne_one] at hh
      have hμx := Convex.pos_of_ne_zero μ.2 hx0
      let q : Plane := (μ.1 x)⁻¹ • x
      have hμq : μ.1 q = 1 := by
        dsimp only [q]
        rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμx),
          inv_mul_cancel₀ hμx.ne']
      have hrq : r q = 1 := by
        dsimp only [q]
        rw [map_smul, smul_eq_mul, ← hx.2, inv_mul_cancel₀ hμx.ne']
      refine ⟨q, ⟨hμq.le, hrq⟩, ?_⟩
      have heq := contactArcAux_normalize_pos_smul (inv_pos.mpr hμx) x
      simpa only [q, hx.1, inv_one, one_smul] using heq
  rw [← himage]
  exact (hFconv.isConnected hFne).image _ hcont

/-- The contact arc of a supporting form lies in an open half plane `{δ ≤ ⟨u, w⟩}` of a unit
vector `w`: `⟨u, w₀⟩ = r u = μ u ≥ c ‖u‖ = c` with `r = ⟨·, w₀⟩`. -/
theorem contactArcAux_exists_halfplane {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) :
    ∃ (w : Plane) (δ : ℝ), ‖w‖ = 1 ∧ 0 < δ ∧ ∀ u ∈ contactArc μ r, δ ≤ inner ℝ u w := by
  obtain ⟨c, hc, hcμ⟩ := Convex.exists_pos_mul_norm_le μ.2
  set w₀ : Plane := (InnerProductSpace.toDual ℝ Plane).symm r with hw₀
  have hrw : ∀ x, r x = inner ℝ x w₀ := fun x => by
    rw [real_inner_comm, hw₀, InnerProductSpace.toDual_symm_apply]
  have hw₀ne : w₀ ≠ 0 := by
    intro h
    apply Convex.IsSupporting.ne_zero hr
    ext x
    simp [hrw, h]
  have hnpos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀ne
  refine ⟨‖w₀‖⁻¹ • w₀, c / ‖w₀‖, ?_, div_pos hc hnpos, fun u hu => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnpos.ne']
  · have h1 : c * ‖u‖ ≤ μ.1 u := hcμ u
    rw [hu.1, mul_one, hu.2, hrw] at h1
    rw [inner_smul_right, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hnpos.le)

end AhlbergHoffman.A2.Prescribed
