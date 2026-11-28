/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.Collection
public import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Tactic

/-! # Uniform margins for two interior cone directions -/

public noncomputable section

open Set Metric

namespace AhlbergHoffman.Strict.R415.P4

/-- A fixed perturbation of a nonnegative combination of two interior
vectors stays in the cone once the sum of its coefficients is large. -/
theorem exists_cone_margin (K : ProperCone ℝ Plane) (u v : Plane)
    (hu : u ∈ interior (K : Set Plane)) (hv : v ∈ interior (K : Set Plane)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a+b →
      ∀ e : Plane, ‖e‖ ≤ ρ*(a+b) → a • u + b • v + e ∈ K := by
  obtain ⟨ru, hru, hU⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hu)
  obtain ⟨rv, hrv, hV⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hv)
  let ρ := min ru rv / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  refine ⟨ρ, hρ, fun a b ha hb hab e he => ?_⟩
  let w : Plane := (a+b)⁻¹ • e
  have hw : ‖w‖ ≤ ρ := by
    dsimp [w]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hab)]
    calc (a+b)⁻¹ * ‖e‖ ≤ (a+b)⁻¹ * (ρ*(a+b)) :=
        mul_le_mul_of_nonneg_left he (inv_nonneg.2 hab.le)
      _ = ρ := by field_simp
  have hwu : u+w ∈ K := hU (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hw.trans_lt (by dsimp [ρ]; have := min_le_left ru rv; linarith))
  have hwv : v+w ∈ K := hV (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hw.trans_lt (by dsimp [ρ]; have := min_le_right ru rv; linarith))
  have hsum := K.add_mem (K.smul_mem hwu ha) (K.smul_mem hwv hb)
  have heq : a • (u+w) + b • (v+w) = a • u + b • v + e := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w]
    field_simp
    ring
  rw [← heq]
  exact hsum

/-- The same margin gives strict positive coordinate gaps when the cone is
contained in the nonnegative quadrant. -/
theorem cone_margin_with_gaps (K : ProperCone ℝ Plane)
    (hK : ∀ x ∈ K, ∀ i, 0 ≤ x i) (u v : Plane) (ρ : ℝ)
    (hmargin : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a+b →
      ∀ e : Plane, ‖e‖ ≤ ρ*(a+b) → a • u + b • v + e ∈ K)
    {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a+b) (hr : 0 ≤ r)
    (e : Plane) (he : ‖e‖ + r + 1 ≤ ρ*(a+b)) :
    a • u + b • v + e ∈ K ∧ ∀ i, r < (a • u + b • v + e) i := by
  refine ⟨hmargin a b ha hb hab e (by linarith), fun i => ?_⟩
  let d : Plane := fun _ => r+1
  have hd : ‖d‖ ≤ r+1 := (pi_norm_le_iff_of_nonneg (by linarith)).2 fun _ => by
    dsimp [d]; rw [abs_of_nonneg (by linarith)]
  have he' : ‖e-d‖ ≤ ρ*(a+b) := (norm_sub_le _ _).trans (by linarith)
  have hi := hK _ (hmargin a b ha hb hab (e-d) he') i
  dsimp [d] at hi
  change 0 ≤ a*u i + b*v i + (e i-(r+1)) at hi
  change r < a*u i + b*v i + e i
  linarith

end AhlbergHoffman.Strict.R415.P4
