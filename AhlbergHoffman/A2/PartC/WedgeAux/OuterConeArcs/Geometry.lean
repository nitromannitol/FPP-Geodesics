/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.WedgeAux.InnerCone
public import AhlbergHoffman.R418.Trap.Shift

/-! # Normalization and square geometry for the outer cone -/

@[expose] public section

open Set Filter AhlbergHoffman.Planar
open scoped Topology

namespace AhlbergHoffman.A2.PartC.OuterConeArcs

noncomputable def normalize (p : Plane) : Plane := ‖p‖⁻¹ • p

noncomputable def squareCenter (z : ℤ × ℤ) : Plane :=
  !₂[(z.1 : ℝ) + 1 / 2, (z.2 : ℝ) + 1 / 2]

def planeBox (r : ℤ) : Set Plane := {p | ∀ i : Fin 2, -(r : ℝ) < p i ∧ p i < r}

theorem grid_adj_cases {a b : ℤ × ℤ} (h : grid.Adj a b) :
    (a.2 = b.2 ∧ (b.1 = a.1 + 1 ∨ a.1 = b.1 + 1)) ∨
      (a.1 = b.1 ∧ (b.2 = a.2 + 1 ∨ a.2 = b.2 + 1)) := by
  simp only [grid, SimpleGraph.fromRel_adj] at h
  obtain ⟨-, h | h⟩ := h
  · rcases h with rfl | rfl
    · left; simp
    · right; simp
  · rcases h with rfl | rfl
    · left; simp
    · right; simp

theorem norm_toPlane_sub_of_adj {a b : ℤ × ℤ} (h : grid.Adj a b) :
    ‖toPlane b - toPlane a‖ = 1 := by
  rcases grid_adj_cases h with ⟨h2, h1 | h1⟩ | ⟨h1, h2 | h2⟩
  · have hv : toPlane b - toPlane a = !₂[(1 : ℝ), 0] := by
      ext i
      fin_cases i <;> simp [toPlane, h1, h2]
    rw [hv]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num
  · have hv : toPlane b - toPlane a = !₂[(-1 : ℝ), 0] := by
      ext i
      fin_cases i <;> simp [toPlane, h1, h2]
    rw [hv]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num
  · have hv : toPlane b - toPlane a = !₂[(0 : ℝ), 1] := by
      ext i
      fin_cases i <;> simp [toPlane, h1, h2]
    rw [hv]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num
  · have hv : toPlane b - toPlane a = !₂[(0 : ℝ), -1] := by
      ext i
      fin_cases i <;> simp [toPlane, h1, h2]
    rw [hv]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num

theorem dist_le_one_of_mem_adj_segment {a b : ℤ × ℤ} (h : grid.Adj a b)
    {p : Plane} (hp : p ∈ segment ℝ (toPlane a) (toPlane b)) :
    dist p (toPlane a) ≤ 1 := by
  rw [segment_eq_image'] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  rw [dist_eq_norm]
  calc
    ‖toPlane a + t • (toPlane b - toPlane a) - toPlane a‖ =
        ‖t • (toPlane b - toPlane a)‖ := by congr 1; abel
    _ = |t| := by rw [norm_smul, norm_toPlane_sub_of_adj h, mul_one, Real.norm_eq_abs]
    _ ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2


theorem normalize_norm {p : Plane} (hp : p ≠ 0) : ‖normalize p‖ = 1 := by
  rw [normalize, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]

theorem normalize_pos_smul {p : Plane} {t : ℝ} (ht : 0 < t) :
    normalize (t • p) = normalize p := by
  simp only [normalize, norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_inv_rev, smul_smul]
  congr 1
  field_simp

theorem squareCenter_mem (z : ℤ × ℤ) : squareCenter z ∈ openSquare z := by
  norm_num [squareCenter, openSquare]

theorem squareCenter_dist (z : ℤ × ℤ) : ‖squareCenter z - toPlane z‖ ≤ 1 := by
  have he : squareCenter z - toPlane z = !₂[(1 / 2 : ℝ), 1 / 2] := by
    ext i
    fin_cases i <;> simp [squareCenter, toPlane]
  rw [he, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  apply Real.sqrt_le_iff.mpr
  norm_num

theorem squareCenter_face_dist (z : ℤ × ℤ) (i : Fin 4) :
    ‖squareCenter (face z i) - toPlane z‖ ≤ 1 := by
  have hcoord (a b : ℝ) (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2) :
      ‖(!₂[a, b] : Plane)‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · simp only [Real.norm_eq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      nlinarith [pow_le_pow_left₀ (abs_nonneg a) ha 2,
        pow_le_pow_left₀ (abs_nonneg b) hb 2]
  have he0 : squareCenter (face z 0) - toPlane z = !₂[(1 / 2 : ℝ), 1 / 2] := by
    ext j
    fin_cases j <;> simp [squareCenter, face, toPlane]
  have he1 : squareCenter (face z 1) - toPlane z = !₂[(-1 / 2 : ℝ), 1 / 2] := by
    ext j
    fin_cases j <;> simp [squareCenter, face, toPlane]
    ring
  have he2 : squareCenter (face z 2) - toPlane z = !₂[(-1 / 2 : ℝ), -1 / 2] := by
    ext j
    fin_cases j <;> simp [squareCenter, face, toPlane] <;> ring
  have he3 : squareCenter (face z 3) - toPlane z = !₂[(1 / 2 : ℝ), -1 / 2] := by
    ext j
    fin_cases j <;> simp [squareCenter, face, toPlane]
    ring
  fin_cases i
  · change ‖squareCenter (face z 0) - toPlane z‖ ≤ 1
    rw [he0]; apply hcoord <;> norm_num
  · change ‖squareCenter (face z 1) - toPlane z‖ ≤ 1
    rw [he1]; apply hcoord <;> norm_num
  · change ‖squareCenter (face z 2) - toPlane z‖ ≤ 1
    rw [he2]; apply hcoord <;> norm_num
  · change ‖squareCenter (face z 3) - toPlane z‖ ≤ 1
    rw [he3]; apply hcoord <;> norm_num

theorem convex_planeBox (r : ℤ) : Convex ℝ (planeBox r) := by
  intro p hp q hq a b ha hb hab i
  change -(r : ℝ) < a * p i + b * q i ∧ a * p i + b * q i < r
  have hh := (convex_Ioo (-(r : ℝ)) (r : ℝ)) (hp i) (hq i) ha hb hab
  exact hh

theorem squareCenter_mem_planeBox {r : ℤ} {z : ℤ × ℤ} (hz : InBox r z) :
    squareCenter z ∈ planeBox r := by
  have h0 : -(r : ℝ) < z.1 ∧ (z.1 : ℝ) + 1 ≤ r := by
    exact_mod_cast (And.intro hz.1 (Int.add_one_le_iff.mpr hz.2.1))
  have h1 : -(r : ℝ) < z.2 ∧ (z.2 : ℝ) + 1 ≤ r := by
    exact_mod_cast (And.intro hz.2.2.1 (Int.add_one_le_iff.mpr hz.2.2.2))
  intro i
  fin_cases i
  · simpa [squareCenter] using
      (show -(r : ℝ) < (z.1 : ℝ) + 1 / 2 ∧ (z.1 : ℝ) + 1 / 2 < r from
        ⟨by linarith only [h0.1], by linarith only [h0.2]⟩)
  · simpa [squareCenter] using
      (show -(r : ℝ) < (z.2 : ℝ) + 1 / 2 ∧ (z.2 : ℝ) + 1 / 2 < r from
        ⟨by linarith only [h1.1], by linarith only [h1.2]⟩)

theorem rightFace_mem_planeBox {r s : ℤ} (hr : 0 < r) :
    squareCenter (rightFace (sqPt r s) (sqPt r (s + 1))) ∈ planeBox r := by
  have hb := emod_bounds hr s
  rw [sqPt_succ hr, sqPt]
  generalize s % (8 * r) = m at hb ⊢
  rcases hb with ⟨hm0, hm8⟩
  have hcast : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hlo : (0 : ℝ) ≤ m := by exact_mod_cast hm0
  have hhi : (m : ℝ) < 8 * r := by exact_mod_cast hm8
  rcases (lt_or_ge m (2 * r)) with hm | hm
  · rw [sqPt0_east (by omega), sqPt0_east (by omega)]
    have he : (r, r - (m + 1)) - (r, r - m) = unitVec 3 := by
      simp only [Prod.sub_def, unitVec, Prod.mk.injEq]; omega
    rw [rightFace, he, dirIndex_unitVec]
    change squareCenter (face (r, r - m) 2) ∈ planeBox r
    norm_num [face, squareCenter, planeBox, Fin.forall_fin_two]
    have hh : (m : ℝ) + 1 ≤ 2 * r := by exact_mod_cast (show m + 1 ≤ 2 * r by omega)
    push_cast
    repeat' constructor
    all_goals linarith
  · rcases (lt_or_ge m (4 * r)) with hm' | hm'
    · rw [sqPt0_south (by omega) (by omega), sqPt0_south (by omega) (by omega)]
      have he : (3 * r - (m + 1), -r) - (3 * r - m, -r) = unitVec 2 := by
        simp only [Prod.sub_def, unitVec, Prod.mk.injEq]; omega
      rw [rightFace, he, dirIndex_unitVec]
      change squareCenter (face (3 * r - m, -r) 1) ∈ planeBox r
      norm_num [face, squareCenter, planeBox, Fin.forall_fin_two]
      have hl : (2 : ℝ) * r ≤ m := by exact_mod_cast hm
      have hh : (m : ℝ) + 1 ≤ 4 * r := by exact_mod_cast (show m + 1 ≤ 4 * r by omega)
      push_cast
      repeat' constructor
      all_goals linarith
    · rcases (lt_or_ge m (6 * r)) with hm'' | hm''
      · rw [sqPt0_west hr (by omega) (by omega), sqPt0_west hr (by omega) (by omega)]
        have he : (-r, m + 1 - 5 * r) - (-r, m - 5 * r) = unitVec 1 := by
          simp only [Prod.sub_def, unitVec, Prod.mk.injEq]; omega
        rw [rightFace, he, dirIndex_unitVec]
        change squareCenter (face (-r, m - 5 * r) 0) ∈ planeBox r
        norm_num [face, squareCenter, planeBox, Fin.forall_fin_two]
        have hl : (4 : ℝ) * r ≤ m := by exact_mod_cast hm'
        have hh : (m : ℝ) + 1 ≤ 6 * r := by exact_mod_cast (show m + 1 ≤ 6 * r by omega)
        push_cast
        repeat' constructor
        all_goals linarith
      · rw [sqPt0_north hr (by omega), sqPt0_north hr (by omega)]
        have he : (m + 1 - 7 * r, r) - (m - 7 * r, r) = unitVec 0 := by
          simp only [Prod.sub_def, unitVec, Prod.mk.injEq]; omega
        rw [rightFace, he, dirIndex_unitVec]
        change squareCenter (face (m - 7 * r, r) 3) ∈ planeBox r
        norm_num [face, squareCenter, planeBox, Fin.forall_fin_two]
        have hl : (6 : ℝ) * r ≤ m := by exact_mod_cast hm''
        have hh : (m : ℝ) + 1 ≤ 8 * r := by exact_mod_cast (show m + 1 ≤ 8 * r by omega)
        push_cast
        repeat' constructor
        all_goals linarith

end AhlbergHoffman.A2.PartC.OuterConeArcs
