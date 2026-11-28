/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.RectangleRules
public import AhlbergHoffman.Strict.Roads.UniformRegion
import AhlbergHoffman.R418.Basic.Plane

/-! # Separating the finite edited region from local road inputs

An edited edge has both endpoints
in a closed oblique ball, so its entire segment lies there. A coordinate
separation then excludes even closed-edge intersection with the input tube.
-/

@[expose] public noncomputable section

open Set

namespace AhlbergHoffman.Strict.Roads

theorem frame_norm_segment_le (frame : Plane ≃L[ℝ] (Fin 2 → ℝ))
    {x y c : Plane} {R : ℝ} (hx : ‖frame (x-c)‖ ≤ R) (hy : ‖frame (y-c)‖ ≤ R)
    (t : unitInterval) : ‖frame ((1-(t : ℝ)) • x + (t : ℝ) • y - c)‖ ≤ R := by
  have h0 : 0 ≤ 1-(t : ℝ) := sub_nonneg.mpr t.2.2
  have h1 : 0 ≤ (t : ℝ) := t.2.1
  calc
    _ = ‖(1-(t : ℝ)) • frame (x-c) + (t : ℝ) • frame (y-c)‖ := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 2
      module
    _ ≤ ‖(1-(t : ℝ)) • frame (x-c)‖ + ‖(t : ℝ) • frame (y-c)‖ := norm_add_le _ _
    _ = (1-(t : ℝ))*‖frame (x-c)‖ + (t : ℝ)*‖frame (y-c)‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg h1]
    _ ≤ (1-(t : ℝ))*R + (t : ℝ)*R := add_le_add
      (mul_le_mul_of_nonneg_left hx h0) (mul_le_mul_of_nonneg_left hy h1)
    _ = R := by ring

theorem normalized_obliqueBall_bound {n : ℕ+}
    (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) {c x : ℤ × ℤ} {R : ℝ}
    (hx : x ∈ obliqueBall frame c (R*(n : ℝ))) :
    ‖frame ((1/(n : ℝ)) • toPlane x - (1/(n : ℝ)) • toPlane c)‖ ≤ R := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
  rw [← smul_sub, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hn)]
  rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hn]
  exact (mem_obliqueBall frame c x _).mp hx

theorem coordinate_separation_excludes_tube
    (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (ℓ : Plane →L[ℝ] ℝ)
    (hℓ : ∀ x, |ℓ x| ≤ (4/3)*‖frame x‖) (center offset d : Plane)
    {a b : ℝ} (hsep : ∀ t ∈ Icc a b, 52/3 < |ℓ (center - (offset + t • d))|)
    {x : Plane} (hcenter : ‖frame (x-center)‖ ≤ 3) :
    ¬ ∃ t ∈ Icc a b, ‖frame (x-(offset+t • d))‖ ≤ 10 := by
  rintro ⟨t, ht, hxt⟩
  have hc : ‖frame (center-(offset+t • d))‖ ≤ 13 := by
    calc
      _ = ‖frame (center-x) + frame (x-(offset+t • d))‖ := by rw [← map_add]; congr 2; module
      _ ≤ ‖frame (center-x)‖ + ‖frame (x-(offset+t • d))‖ := norm_add_le _ _
      _ ≤ 3+10 := by
        rw [← neg_sub x center, map_neg, norm_neg]
        exact add_le_add hcenter hxt
      _ = 13 := by norm_num
  have hh := (hℓ (center-(offset+t • d))).trans
    (mul_le_mul_of_nonneg_left hc (by norm_num))
  linarith only [hh, hsep t ht]

theorem regionEdge_excludes_shifted_tube {n : ℕ+}
    (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (ℓ : Plane →L[ℝ] ℝ)
    (hℓ : ∀ x, |ℓ x| ≤ (4/3)*‖frame x‖)
    (center z : ℤ × ℤ) (d : Plane) {a b : ℝ}
    (hsep : ∀ t ∈ Icc a b,
      52/3 < |ℓ ((1/(n : ℝ)) • toPlane center - ((1/(n : ℝ)) • toPlane z + t • d))|)
    {e : Edge} (he : Bridge.edgeShift z e ∈ siRegionEdges (obliqueBall frame center (3*(n : ℝ)))) :
    e ∉ nominalTubeEdges n frame d a b := by
  classical
  intro hEtube
  obtain ⟨x, y, hxy, t, ht⟩ := hEtube
  have he' : s(x+z,y+z) ∈ (obliqueBall frame center (3*(n : ℝ))).sym2 := by
    rw [siRegionEdges, Finset.mem_subtype] at he
    simpa only [Bridge.coe_edgeShift, hxy, Sym2.map_mk] using he
  have hends := Finset.mk_mem_sym2_iff.mp he'
  have h0 := normalized_obliqueBall_bound frame hends.1
  have h1 := normalized_obliqueBall_bound frame hends.2
  have hcentral := frame_norm_segment_le frame h0 h1 t
  let v := (1/(n : ℝ)) • ((1-(t : ℝ)) • toPlane x + (t : ℝ) • toPlane y) +
    (1/(n : ℝ)) • toPlane z
  have hv : v = (1-(t : ℝ)) • ((1/(n : ℝ)) • toPlane (x+z)) +
      (t : ℝ) • ((1/(n : ℝ)) • toPlane (y+z)) := by
    simp only [v, R418.toPlane_add]
    module
  rw [← hv] at hcentral
  apply coordinate_separation_excludes_tube frame ℓ hℓ _ _ d hsep hcentral
  obtain ⟨s, hs, hvst⟩ := ht
  refine ⟨s, hs, ?_⟩
  convert hvst using 1
  congr 1
  dsimp only [v]
  abel_nf

end AhlbergHoffman.Strict.Roads
