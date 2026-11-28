/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.DiamondHalfLine
public import AhlbergHoffman.A2.PartB.LateAux.AssemblySetup

/-!
# Coordinate arithmetic for the late-witness sources

Real inequalities in the frame coordinates turning
a confinement of a witness ray near a translated cone into the avoidance statements used by the
contact lemmas.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman AhlbergHoffman.A2

theorem toPlane_sub (a b : ℤ × ℤ) : toPlane (a - b) = toPlane a - toPlane b := by
  ext i
  fin_cases i <;> simp [toPlane]

theorem abs_coord_le_norm (B : Plane ≃ₗᵢ[ℝ] Plane) (e : Plane) (j : Fin 2) :
    |(B e) j| ≤ ‖e‖ := by
  have h := Convex.abs_apply_le_norm (B e) j
  rwa [B.norm_map] at h

/-- Vertex margin of a witness vertex within `M` of a point of a translated cone. -/
theorem margin_of_cone_nbhd (B : Plane ≃ₗᵢ[ℝ] Plane) {c M : ℝ} (hc : 0 ≤ c)
    {v w : ℤ × ℤ} {p : Plane} (hp : -c * |(B p) 1| ≤ (B p) 0)
    (hd : ‖toPlane (w - v) - p‖ ≤ M) :
    (B (toPlane v)) 0 - c * |(B (toPlane v)) 1| - (1 + c) * M ≤
      (B (toPlane w)) 0 + c * |(B (toPlane w)) 1| := by
  have e0 := abs_coord_le_norm B (toPlane (w - v) - p) 0
  have e1 := abs_coord_le_norm B (toPlane (w - v) - p) 1
  have hw : B (toPlane w) = B (toPlane v) + B p + B (toPlane (w - v) - p) := by
    rw [map_sub, toPlane_sub, map_sub]; abel
  have hw0 : (B (toPlane w)) 0 =
      (B (toPlane v)) 0 + (B p) 0 + (B (toPlane (w - v) - p)) 0 := by
    rw [hw]; simp
  have hw1 : (B (toPlane w)) 1 =
      (B (toPlane v)) 1 + (B p) 1 + (B (toPlane (w - v) - p)) 1 := by
    rw [hw]; simp
  rw [hw0, hw1]
  set e0v := (B (toPlane (w - v) - p)) 0
  set e1v := (B (toPlane (w - v) - p)) 1
  have ha0 := abs_le.mp (e0.trans hd)
  have ha1 := abs_le.mp (e1.trans hd)
  have h1 : |(B p) 1| ≤ |(B (toPlane v)) 1 + (B p) 1 + e1v| + |(B (toPlane v)) 1| + |e1v| := by
    have h3 : (B p) 1 = ((B (toPlane v)) 1 + (B p) 1 + e1v) - (B (toPlane v)) 1 - e1v := by ring
    calc |(B p) 1| = |((B (toPlane v)) 1 + (B p) 1 + e1v) - (B (toPlane v)) 1 - e1v| := by
          rw [← h3]
      _ ≤ |((B (toPlane v)) 1 + (B p) 1 + e1v) - (B (toPlane v)) 1| + |e1v| := abs_sub _ _
      _ ≤ |(B (toPlane v)) 1 + (B p) 1 + e1v| + |(B (toPlane v)) 1| + |e1v| := by
          have := abs_sub ((B (toPlane v)) 1 + (B p) 1 + e1v) ((B (toPlane v)) 1)
          linarith
  have h4 : |e1v| ≤ M := abs_le.mpr ha1
  have hcp := mul_le_mul_of_nonneg_left h1 hc
  have h5 := mul_le_mul_of_nonneg_left h4 hc
  nlinarith only [hp, ha0, hcp, h5, hc]

theorem two_mul_max_ge_norm (z : ℤ × ℤ) :
    ‖toPlane z‖ ≤ 2 * (max |(z.1 : ℝ)| |(z.2 : ℝ)|) := by
  have h := norm_le_abs_coordinates (toPlane z)
  simp only [toPlane] at h ⊢
  simp at h
  have := le_max_left |(z.1 : ℝ)| |(z.2 : ℝ)|
  have := le_max_right |(z.1 : ℝ)| |(z.2 : ℝ)|
  linarith

/-- A large frame margin forces the vertex out of every box. -/
theorem lt_max_of_margin (B : Plane ≃ₗᵢ[ℝ] Plane) {c a : ℝ} (hc : 0 ≤ c) (R : ℕ) (z : ℤ × ℤ)
    (hR : 2 * (1 + c) * R < a) (ha : a ≤ (B (toPlane z)) 0 + c * |(B (toPlane z)) 1|) :
    (R : ℤ) < max |z.1| |z.2| := by
  have e0 := abs_coord_le_norm B (toPlane z) 0
  have e1 := abs_coord_le_norm B (toPlane z) 1
  have hm := two_mul_max_ge_norm z
  have h0 : (B (toPlane z)) 0 ≤ ‖toPlane z‖ := (le_abs_self _).trans e0
  have h1 : c * |(B (toPlane z)) 1| ≤ c * ‖toPlane z‖ := mul_le_mul_of_nonneg_left e1 hc
  have : (R : ℝ) < max |(z.1 : ℝ)| |(z.2 : ℝ)| := by
    by_contra hcon
    push Not at hcon
    nlinarith only [h0, h1, hm, hcon, hR, ha, hc]
  have h2 : max |(z.1 : ℝ)| |(z.2 : ℝ)| = ((max |z.1| |z.2| : ℤ) : ℝ) := by
    push_cast; rfl
  rw [h2] at this
  exact_mod_cast this

end AhlbergHoffman.A2.PartB.Late
