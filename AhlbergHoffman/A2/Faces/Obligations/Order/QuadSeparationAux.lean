/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Obligations.Order.QuadSeparationAuxGeometry
public import AhlbergHoffman.A2.Faces.Obligations.Order.SlopeTotal
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Disjointness and strict separation of the non-diagonal slope segments
-/

public section

open Set
open AhlbergHoffman.A2.PartA

namespace AhlbergHoffman.A2.Prescribed

lemma quadArea_middle_combo (a b c d : Plane →L[ℝ] ℝ) (t u : ℝ) (htu : t + u = 1) :
    quadArea a (t • b + u • d) c = t * quadArea a b c + u * quadArea a d c := by
  simp only [quadArea, complexDet, slopeNormal, add_apply, smul_apply, smul_eq_mul]
  linear_combination
    (c (toPlane (0, 1)) * a (toPlane (1, 0)) - c (toPlane (1, 0)) * a (toPlane (0, 1))) * htu

lemma quadArea_same_left (a c : Plane →L[ℝ] ℝ) : quadArea a a c = 0 := by
  simp only [quadArea, complexDet]
  ring

lemma quadArea_same_right (a c : Plane →L[ℝ] ℝ) : quadArea a c c = 0 := by
  simp only [quadArea, complexDet]
  ring

lemma quad_segments_disjoint_of_pos (a b c d : Plane →L[ℝ] ℝ)
    (hb : 0 < quadArea a b c) (hd : 0 < quadArea a d c) :
    Disjoint (segment ℝ a c) (segment ℝ b d) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨s, t, hs, ht, hst, hz⟩ ⟨u, v, hu, hv, huv, hz'⟩
  have hzero : quadArea a z c = 0 := by
    rw [← hz, quadArea_middle_combo a a c c s t hst,
      quadArea_same_left, quadArea_same_right, mul_zero, mul_zero, add_zero]
  have hpos : 0 < quadArea a z c := by
    rw [← hz', quadArea_middle_combo a b c d u v huv]
    rcases lt_or_eq_of_le hu with hu | hu
    · exact add_pos_of_pos_of_nonneg (mul_pos hu hb) (mul_nonneg hv hd.le)
    · have hv' : 0 < v := by linarith only [hu, huv]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) hb.le) (mul_pos hv' hd)
  exact hpos.ne' hzero

lemma quad_segments_disjoint {μ : PlaneNorm} {a b c d : Plane →L[ℝ] ℝ}
    (ha : a ∈ extremeSlopes μ) (hb : b ∈ extremeSlopes μ)
    (hc : c ∈ extremeSlopes μ) (hd : d ∈ extremeSlopes μ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hcd : c ≠ d)
    (hnot : ¬ ((SlopeCCW a b c ∧ SlopeCCW a c d) ∨
      (SlopeCCW a d c ∧ SlopeCCW a c b))) :
    Disjoint (segment ℝ a c) (segment ℝ b d) := by
  rcases Faces.slopeCCW_or_slopeCCW_of_extreme μ a b c ha hb hc hab hbc hac with h | h
  · have h' : SlopeCCW a d c := by
      rcases Faces.slopeCCW_or_slopeCCW_of_extreme μ a c d ha hc hd hac hcd had with h' | h'
      · exact False.elim (hnot (Or.inl ⟨h, h'⟩))
      · exact h'
    exact quad_segments_disjoint_of_pos a b c d
      (quadArea_pos_of_slopeCCW ha hb hc h) (quadArea_pos_of_slopeCCW ha hd hc h')
  · have h' : SlopeCCW a c d := by
      rcases Faces.slopeCCW_or_slopeCCW_of_extreme μ a c d ha hc hd hac hcd had with h' | h'
      · exact h'
      · exact False.elim (hnot (Or.inr ⟨h', h⟩))
    have hb' : 0 < quadArea c b a := by
      rw [quadArea_rotate a c b]
      exact quadArea_pos_of_slopeCCW ha hc hb h
    have hd' : 0 < quadArea c d a := by
      rw [quadArea_rotate a c d]
      exact quadArea_pos_of_slopeCCW ha hc hd h'
    rw [segment_symm ℝ a c]
    exact quad_segments_disjoint_of_pos c b a d hb' hd'

lemma quad_segment_compact (a b : Plane →L[ℝ] ℝ) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

/-- Every continuous linear form on the space of slopes is evaluation at a plane vector. -/
lemma quad_bidual_eval (f : (Plane →L[ℝ] ℝ) →L[ℝ] ℝ) :
    ∃ v : Plane, ∀ r : Plane →L[ℝ] ℝ, f r = r v := by
  let p₀ : Plane →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : Plane →L[ℝ] ℝ := EuclideanSpace.proj 1
  refine ⟨f p₀ • AhlbergHoffman.Convex.e0 + f p₁ • AhlbergHoffman.Convex.e1, ?_⟩
  intro r
  have hr : r = r AhlbergHoffman.Convex.e0 • p₀ + r AhlbergHoffman.Convex.e1 • p₁ := by
    ext x
    conv_lhs => rw [AhlbergHoffman.Convex.decomp x]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    change x 0 * r AhlbergHoffman.Convex.e0 + x 1 * r AhlbergHoffman.Convex.e1 =
      r AhlbergHoffman.Convex.e0 * x 0 + r AhlbergHoffman.Convex.e1 * x 1
    ring
  conv_lhs => rw [hr]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

lemma quad_separate_disjoint_segments (a b c d : Plane →L[ℝ] ℝ)
    (hdisj : Disjoint (segment ℝ a c) (segment ℝ b d)) :
    ∃ (v : Plane) (q : ℝ), a v < q ∧ c v < q ∧ q < b v ∧ q < d v := by
  obtain ⟨f, q, q', hlow, hqq', hhigh⟩ := geometric_hahn_banach_compact_closed
    (convex_segment a c) (quad_segment_compact a c)
    (convex_segment b d) (quad_segment_compact b d).isClosed hdisj
  obtain ⟨v, hf⟩ := quad_bidual_eval f
  refine ⟨v, q, ?_, ?_, ?_, ?_⟩
  · rw [← hf]; exact hlow a (left_mem_segment ℝ a c)
  · rw [← hf]; exact hlow c (right_mem_segment ℝ a c)
  · rw [← hf]; exact hqq'.trans (hhigh b (left_mem_segment ℝ b d))
  · rw [← hf]; exact hqq'.trans (hhigh d (right_mem_segment ℝ b d))

end AhlbergHoffman.A2.Prescribed
