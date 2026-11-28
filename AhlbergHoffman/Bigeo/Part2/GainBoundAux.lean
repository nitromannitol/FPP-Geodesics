/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part2.BigeoEventAux

/-!
# Helpers for `gainBound_of_increase`: chart coordinates, the box, and cones outside the box
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

theorem frame_natAbs_le (F : R418.Frame) (z : ℤ × ℤ) :
    (F.R z).1.natAbs ≤ max z.1.natAbs z.2.natAbs ∧ (F.R z).2.natAbs ≤ max z.1.natAbs z.2.natAbs := by
  have hz : z = z.1 • ((1 : ℤ), (0 : ℤ)) + z.2 • ((0 : ℤ), (1 : ℤ)) := by ext <;> simp
  have hu := (F.adj_iff 0 ((1 : ℤ), (0 : ℤ))).2 (by rw [Planar.squareLattice_adj_iff]; simp)
  have hv := (F.adj_iff 0 ((0 : ℤ), (1 : ℤ))).2 (by rw [Planar.squareLattice_adj_iff]; simp)
  have hne : F.R ((1 : ℤ), (0 : ℤ)) + F.R ((0 : ℤ), (1 : ℤ)) ≠ 0 := by
    intro h
    rw [← map_add] at h
    have := F.R.injective (h.trans (map_zero F.R).symm)
    simp at this
  have hne2 : F.R ((1 : ℤ), (0 : ℤ)) - F.R ((0 : ℤ), (1 : ℤ)) ≠ 0 := by
    intro h
    rw [← map_sub] at h
    have := F.R.injective (h.trans (map_zero F.R).symm)
    simp at this
  rw [map_zero, Planar.squareLattice_adj_iff] at hu hv
  have hR : F.R z = z.1 • F.R (1,0) + z.2 • F.R (0,1) := by
    rw [← map_zsmul, ← map_zsmul, ← map_add, ← hz]
  have e1 : (F.R z).1 = z.1 * (F.R (1,0)).1 + z.2 * (F.R (0,1)).1 := by
    rw [hR]; simp
  have e2 : (F.R z).2 = z.1 * (F.R (1,0)).2 + z.2 * (F.R (0,1)).2 := by
    rw [hR]; simp
  rw [e1, e2]
  generalize F.R (1,0) = u at *
  generalize F.R (0,1) = v at *
  obtain ⟨u1, u2⟩ := u
  obtain ⟨v1, v2⟩ := v
  simp only [ne_eq, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero,
    Prod.snd_zero] at *
  rcases z with ⟨a, b⟩
  simp only at *
  rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases hv with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    subst h1 h2 h3 h4 <;> omega

theorem chart_abs_sub_le (J : Chart μ D₀) {w k : ℤ × ℤ} {R : ℕ} (h : ‖w - k‖ ≤ (R : ℝ)) :
    |((J.x1 w : ℤ) : ℝ) - J.x1 k| ≤ R ∧ |((J.x2 w : ℤ) : ℝ) - J.x2 k| ≤ R := by
  have h1 : ((w - k).1.natAbs : ℝ) ≤ R ∧ ((w - k).2.natAbs : ℝ) ≤ R := by
    rw [Prod.norm_def, max_le_iff] at h
    simpa [Int.norm_eq_abs, Nat.cast_natAbs] using h
  obtain ⟨a1, a2⟩ := h1
  have b1 : (w - k).1.natAbs ≤ R := by exact_mod_cast a1
  have b2 : (w - k).2.natAbs ≤ R := by exact_mod_cast a2
  obtain ⟨c1, c2⟩ := frame_natAbs_le J.F (w - k)
  have e1 : J.x1 w - J.x1 k = (J.F.R (w - k)).1 := by simp [Chart.x1, map_sub]
  have e2 : J.x2 w - J.x2 k = (J.F.R (w - k)).2 := by simp [Chart.x2, map_sub]
  have d1 : (J.x1 w - J.x1 k).natAbs ≤ R := by rw [e1]; exact c1.trans (max_le b1 b2)
  have d2 : (J.x2 w - J.x2 k).natAbs ≤ R := by rw [e2]; exact c2.trans (max_le b1 b2)
  constructor
  · have : |((J.x1 w - J.x1 k : ℤ) : ℝ)| ≤ R := by
      rw [← Int.cast_abs]; exact_mod_cast (Int.abs_eq_natAbs _ ▸ (Int.ofNat_le.2 d1))
    simpa using this
  · have : |((J.x2 w - J.x2 k : ℤ) : ℝ)| ≤ R := by
      rw [← Int.cast_abs]; exact_mod_cast (Int.abs_eq_natAbs _ ▸ (Int.ofNat_le.2 d2))
    simpa using this

theorem inner_e₁_sub (J : Chart μ D₀) (w y : ℤ × ℤ) :
    inner ℝ J.F.e₁ (toPlane w - toPlane y) = ((J.x1 w : ℤ) : ℝ) - J.x1 y := by
  rw [inner_sub_right, ← J.F.fst_eq, ← J.F.fst_eq]; rfl

theorem inner_e₂_sub (J : Chart μ D₀) (w y : ℤ × ℤ) :
    inner ℝ J.F.e₂ (toPlane w - toPlane y) = ((J.x2 w : ℤ) : ℝ) - J.x2 y := by
  rw [inner_sub_right, ← J.F.snd_eq, ← J.F.snd_eq]; rfl

theorem notMem_box_of_upperCone (J : Chart μ D₀) {y k w : ℤ × ℤ} {R : ℕ} {Hc : ℝ}
    (hk : J.x2 k = J.x2 y) (hd : (R : ℝ) + (R + Hc) / J.s < J.x1 y - J.x1 k)
    (hw : toPlane w ∈ upperCone J y Hc) : (R : ℝ) < ‖w - k‖ := by
  by_contra hcon
  obtain ⟨b1, b2⟩ := chart_abs_sub_le J (not_lt.1 hcon)
  rw [mem_upperCone, inner_e₁_sub, inner_e₂_sub] at hw
  have hs := J.s_pos
  have hd' : (R : ℝ) + Hc < (J.x1 y - J.x1 k - R) * J.s := by
    have : (R + Hc) / J.s < J.x1 y - J.x1 k - R := by linarith
    rwa [div_lt_iff₀ hs] at this
  have hk' : ((J.x2 k : ℤ) : ℝ) = J.x2 y := by exact_mod_cast hk
  have h1 : ((J.x1 y : ℤ) : ℝ) - J.x1 k - R ≤ |((J.x1 w : ℤ) : ℝ) - J.x1 y| := by
    rw [abs_sub_comm] at b1 ⊢
    rw [abs_le] at b1
    rw [le_abs]; left; linarith [b1.1, b1.2]
  have h2 := mul_le_mul_of_nonneg_left h1 hs.le
  have := (abs_le.1 b2).2
  nlinarith

theorem notMem_box_of_lowerCone (J : Chart μ D₀) {y k w : ℤ × ℤ} {R : ℕ} {Hc : ℝ}
    (hk : J.x2 k = J.x2 y) (hd : (R : ℝ) + (R + Hc) / J.s < J.x1 y - J.x1 k)
    (hw : toPlane w ∈ lowerCone J y Hc) : (R : ℝ) < ‖w - k‖ := by
  by_contra hcon
  obtain ⟨b1, b2⟩ := chart_abs_sub_le J (not_lt.1 hcon)
  rw [mem_lowerCone, inner_e₁_sub, inner_e₂_sub] at hw
  have hs := J.s_pos
  have hd' : (R : ℝ) + Hc < (J.x1 y - J.x1 k - R) * J.s := by
    have : (R + Hc) / J.s < J.x1 y - J.x1 k - R := by linarith
    rwa [div_lt_iff₀ hs] at this
  have hk' : ((J.x2 k : ℤ) : ℝ) = J.x2 y := by exact_mod_cast hk
  have h1 : ((J.x1 y : ℤ) : ℝ) - J.x1 k - R ≤ |((J.x1 w : ℤ) : ℝ) - J.x1 y| := by
    rw [abs_sub_comm] at b1 ⊢
    rw [abs_le] at b1
    rw [le_abs]; left; linarith [b1.1, b1.2]
  have h2 := mul_le_mul_of_nonneg_left h1 hs.le
  have := (abs_le.1 b2).1
  nlinarith

end AhlbergHoffman.Bigeo.Part2
