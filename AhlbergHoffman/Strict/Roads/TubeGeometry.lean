/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.RestrictedRoad
import AhlbergHoffman.R418.Basic.Plane

/-! # Confined patch inputs lie in the radius-ten tube

The edge set below is exactly the closed-edge-intersection set in
`AdmissibleRoad.locality`. A patch can meet the left endpoint of a nominal
window even when its own starting level lies just before the window.
-/

@[expose] public noncomputable section

open Set

namespace AhlbergHoffman.Strict.Roads

def nominalTube (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (d : Plane) (a b : ℝ) : Set Plane :=
  {x | ∃ t ∈ Icc a b, ‖frame (x - t • d)‖ ≤ 10}

def nominalTubeEdges (n : ℕ+) (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (d : Plane) (a b : ℝ) : Set Edge :=
  {e | ∃ x y : ℤ × ℤ, e.val = s(x, y) ∧ ∃ t : unitInterval,
    (1 / (n : ℝ)) • ((1 - (t : ℝ)) • toPlane x + (t : ℝ) • toPlane y) ∈ nominalTube frame d a b}

theorem nominal_window_patch_start (m : ℕ+) {a b : ℝ} (hab : a ≤ b) {k : ℤ}
    (hk : k ∈ Finset.Icc ⌊a * m⌋ ⌊b * m⌋) :
    max a ((k : ℝ) / m) ∈ Icc a b ∧
      0 ≤ max a ((k : ℝ) / m) - (k : ℝ) / m ∧
      max a ((k : ℝ) / m) - (k : ℝ) / m ≤ 1 / m := by
  have hm : (0 : ℝ) < m := by positivity
  have hk1 : (k : ℝ) ≤ b * m := by
    have hh : k ≤ ⌊b * m⌋ := (Finset.mem_Icc.mp hk).2
    have hh' : (k : ℝ) ≤ (⌊b * m⌋ : ℤ) := by exact_mod_cast hh
    exact hh'.trans (Int.floor_le _)
  have hk0 : a * (m : ℝ) < (k : ℝ) + 1 := by
    have hh : ⌊a * m⌋ ≤ k := (Finset.mem_Icc.mp hk).1
    have hh' : ((⌊a * m⌋ : ℤ) : ℝ) ≤ k := by exact_mod_cast hh
    exact (Int.lt_floor_add_one _).trans_le (by linarith only [hh'])
  refine ⟨⟨le_max_left _ _, max_le hab ((div_le_iff₀ hm).2 hk1)⟩,
    sub_nonneg.2 (le_max_right _ _), ?_⟩
  by_cases hka : a ≤ (k : ℝ) / m
  · rw [max_eq_right hka, sub_self]
    positivity
  · rw [max_eq_left (le_of_not_ge hka), sub_le_iff_le_add, ← add_div]
    exact (le_div_iff₀ hm).2 (by linarith only [hk0])

theorem shifted_patch_point_mem_tube (n m : ℕ+) (frame : Plane ≃L[ℝ] (Fin 2 → ℝ))
    (d : Plane) {z x : ℤ × ℤ} (hz : toPlane z = ((n : ℝ) / m) • d)
    {ρ a b : ℝ} (hab : a ≤ b) (hsmall : ρ + ‖frame d‖ / m ≤ 10)
    {k : ℤ} (hk : k ∈ Finset.Icc ⌊a * m⌋ ⌊b * m⌋)
    (hx : x ∈ obliqueBall frame 0 (ρ * n)) :
    (1 / (n : ℝ)) • toPlane (x + k • z) ∈ nominalTube frame d a b := by
  have hn : (n : ℝ) ≠ 0 := by positivity
  have hm : (m : ℝ) ≠ 0 := by positivity
  obtain ⟨ht, h0, h1⟩ := nominal_window_patch_start m hab hk
  let t := max a ((k : ℝ) / m)
  have ht' : t ∈ Icc a b := ht
  have hx' : ‖frame (toPlane x)‖ ≤ ρ * n := by
    simpa only [mem_obliqueBall, R418.toPlane_zero', sub_zero] using hx
  have hscalar : (1 / (n : ℝ)) * (k : ℝ) * ((n : ℝ) / m) = (k : ℝ) / m := by field_simp
  have he : (1 / (n : ℝ)) • toPlane (x + k • z) - t • d =
      (1 / (n : ℝ)) • toPlane x - (t - (k : ℝ) / m) • d := by
    rw [R418.toPlane_add, R418.toPlane_zsmul, hz, smul_add, smul_smul,
      smul_smul, hscalar]
    module
  refine ⟨t, ht', ?_⟩
  rw [he, map_sub, map_smul, map_smul]
  calc
    _ ≤ ‖(1 / (n : ℝ)) • frame (toPlane x)‖ + ‖(t - (k : ℝ) / m) • frame d‖ := norm_sub_le _ _
    _ = (1 / (n : ℝ)) * ‖frame (toPlane x)‖ + (t - (k : ℝ) / m) * ‖frame d‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg h0]
    _ ≤ (1 / (n : ℝ)) * (ρ * n) + (1 / (m : ℝ)) * ‖frame d‖ := add_le_add
      (mul_le_mul_of_nonneg_left hx' (by positivity)) (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
    _ = ρ + ‖frame d‖ / m := by field_simp
    _ ≤ 10 := hsmall

theorem shifted_regionEdges_subset_tube (n m : ℕ+) (frame : Plane ≃L[ℝ] (Fin 2 → ℝ))
    (d : Plane) {z : ℤ × ℤ} (hz : toPlane z = ((n : ℝ) / m) • d)
    {ρ a b : ℝ} (hab : a ≤ b) (hsmall : ρ + ‖frame d‖ / m ≤ 10)
    {k : ℤ} (hk : k ∈ Finset.Icc ⌊a * m⌋ ⌊b * m⌋) :
    ∀ e ∈ regionEdges (obliqueBall frame 0 (ρ * n)),
      Bridge.edgeShift (k • z) e ∈ nominalTubeEdges n frame d a b := by
  intro e he
  obtain ⟨⟨x, y⟩, hxy⟩ := Quot.exists_rep e.val
  have hx : x ∈ obliqueBall frame 0 (ρ * n) := he x (by rw [← hxy]; simp)
  refine ⟨x + k • z, y + k • z, ?_, (0 : unitInterval), ?_⟩
  · rw [Bridge.coe_edgeShift, ← hxy]
    rfl
  · change (1 / (n : ℝ)) • ((1 - (0 : ℝ)) • toPlane (x + k • z) +
      (0 : ℝ) • toPlane (y + k • z)) ∈ nominalTube frame d a b
    simpa only [sub_zero, one_smul, zero_smul, add_zero] using
      shifted_patch_point_mem_tube n m frame d hz hab hsmall hk hx

end AhlbergHoffman.Strict.Roads
