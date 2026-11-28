/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks.WalkExtension
public import AhlbergHoffman.Strict.R415.P1.Geometry.Determinant
import AhlbergHoffman.R418.Basic.Plane
import AhlbergHoffman.Infra.RayGlue
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.Module

/-! # A finite path cannot cross a proper tracked wall without meeting it

Only actual finite lattice crossings
are used. Neither the finite path nor the wall must be simple.
-/

@[expose] public noncomputable section

open Filter SimpleGraph

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks

open P1

/-- Tracking of a wall in an arbitrary linear frame; no probability space. -/
def TrackedWall (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (n col offset ρ : ℝ)
    (W : ParametrizedWalk) : Prop :=
  ∀ u : ℝ, ‖frame ((1/n) • walkPoint W u -
    (col • frame.symm (Pi.single 0 1) + offset • frame.symm (Pi.single 1 1) +
      W.1.2 u • frame.symm (Pi.single 1 1)))‖ ≤ ρ

theorem coordinate_tracking_of_norm (z : ℤ × ℤ) (a : Plane) (t C : ℝ)
    (h : ‖toPlane z-t • a‖ ≤ C) :
    |(z.1 : ℝ)-a 0*t| ≤ C ∧ |(z.2 : ℝ)-a 1*t| ≤ C := by
  constructor
  · have h' := (PiLp.norm_apply_le (toPlane z-t • a) 0).trans h
    simpa only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,toPlane,Matrix.cons_val_zero,
      Real.norm_eq_abs,mul_comm] using h'
  · have h' := (PiLp.norm_apply_le (toPlane z-t • a) 1).trans h
    simpa only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,toPlane,Matrix.cons_val_one,
      Matrix.cons_val_zero,Real.norm_eq_abs,mul_comm] using h'

theorem sequence_meets_road_of_norm_tracking (p : ℤ → ℤ × ℤ)
    (hp : ∀ i, grid.Adj (p i) (p (i+1))) (a : Plane) (C : ℝ)
    (hpC : ∀ i : ℤ, ‖toPlane (p i)-(i : ℝ) • a‖ ≤ C)
    (W : ParametrizedWalk) (b : Plane) (D : ℝ)
    (hW : ∀ u : ℝ, ‖walkPoint W u-W.1.2 u • b‖ ≤ D)
    (hdet : a 0*b 1-a 1*b 0 ≠ 0) : ∃ i j : ℤ, p i = W.1.1 j := by
  apply twoSided_meet_of_tracking p W.1.1 _ _ (fun i => (i : ℝ)) (fun i => W.1.2 i)
    (tendsto_intCast_atBot_iff.mpr tendsto_id) tendsto_intCast_atTop_atTop
    (road_clock_int_atBot W) (road_clock_int_atTop W) (a 0,a 1) (b 0,b 1) C D hdet
  · intro i
    exact coordinate_tracking_of_norm (p i) a i C (hpC i)
  · intro i
    exact coordinate_tracking_of_norm (W.1.1 i) b (W.1.2 i) D (by rw [← walkPoint_int]; exact hW i)
  · intro i
    rw [← Glue.grid_eq_squareLattice]
    exact hp i
  · intro i
    rw [← Glue.grid_eq_squareLattice]
    exact W.2.1 i

theorem exists_positive_lattice_step (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) :
    ∃ a : ℤ × ℤ, grid.Adj 0 a ∧ 0 < frame (toPlane a) 0 := by
  have hne : frame (toPlane (1,0)) 0 ≠ 0 ∨ frame (toPlane (0,1)) 0 ≠ 0 := by
    by_contra h
    have h₀ : frame (toPlane (1,0)) 0 = 0 := by by_contra h'; exact h (Or.inl h')
    have h₁ : frame (toPlane (0,1)) 0 = 0 := by by_contra h'; exact h (Or.inr h')
    let x := frame.symm (Pi.single 0 1)
    have hx : x = x 0 • toPlane (1,0)+x 1 • toPlane (0,1) := by
      ext i
      fin_cases i <;> simp [toPlane]
    have he := congrArg (fun y : Plane => frame y 0) hx
    have he' : (1 : ℝ) = 0 := by simp [x,h₀,h₁] at he
    exact one_ne_zero he'
  have hneg (a : ℤ × ℤ) (ha : grid.Adj 0 a) (h : frame (toPlane a) 0 ≠ 0) :
      ∃ b : ℤ × ℤ, grid.Adj 0 b ∧ 0 < frame (toPlane b) 0 := by
    rcases lt_or_gt_of_ne h with hn | hp
    · refine ⟨-a,?_,?_⟩
      · have h' := (Bridge.shiftIso (-a)).map_rel_iff.mpr ha.symm
        change grid.Adj (a+(-a)) (0+(-a)) at h'
        simpa only [add_neg_cancel,zero_add] using h'
      · simpa only [R418.toPlane_neg,map_neg,Pi.neg_apply] using neg_pos.mpr hn
    · exact ⟨a,ha,hp⟩
  rcases hne with h | h
  · exact hneg (1,0) (by change grid.Adj (0,0) (1,0); norm_num [grid,SimpleGraph.fromRel_adj]) h
  · exact hneg (0,1) (by change grid.Adj (0,0) (0,1); norm_num [grid,SimpleGraph.fromRel_adj]) h

theorem exists_mem_support_of_tracked_wall (frame : Plane ≃L[ℝ] (Fin 2 → ℝ))
    (n : ℝ) (hn : 0 < n) (col offset ρ : ℝ) (W : ParametrizedWalk)
    (hW : TrackedWall frame n col offset ρ W)
    {p q : ℤ × ℤ} (P : grid.Walk p q)
    (hp : frame ((1/n) • toPlane p) 0 < col-ρ)
    (hq : col+ρ < frame ((1/n) • toPlane q) 0) :
    ∃ z ∈ P.support, ∃ j : ℤ, z = W.1.1 j := by
  obtain ⟨a,ha,hapos⟩ := exists_positive_lattice_step frame
  obtain ⟨C,hC⟩ := extendedVertex_bounded_tracking P a
  let A := frame.symm (Pi.single 0 1)
  let B := frame.symm (Pi.single 1 1)
  have hrepr : toPlane a = frame (toPlane a) 0 • A+frame (toPlane a) 1 • B := by
    apply frame.injective
    dsimp only [A,B]
    simp only [map_add,map_smul,ContinuousLinearEquiv.apply_symm_apply]
    ext i
    fin_cases i <;> simp
  have hdet : (toPlane a) 0*(n • B) 1-(toPlane a) 1*(n • B) 0 ≠ 0 := by
    have he : (toPlane a) 0*(n • B) 1-(toPlane a) 1*(n • B) 0 =
        n*frame (toPlane a) 0*(A 0*B 1-A 1*B 0) := by
      conv_lhs => rw [hrepr]
      simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      ring
    rw [he]
    exact mul_ne_zero (mul_ne_zero hn.ne' hapos.ne') (frame_axes_determinant_ne_zero frame)
  obtain ⟨i,j,hij⟩ := sequence_meets_road_of_norm_tracking (extendedVertex P a)
    (extendedVertex_adjacent P a ha) (toPlane a) C hC W (n • B) _
    (norm_tracking_of_frame_tracking W frame n hn (col • A+offset • B) B ρ hW) hdet
  have hWx := (norm_le_pi_norm (frame ((1/n) • walkPoint W j-
    (col • A+offset • B+W.1.2 j • B))) 0).trans (hW j)
  have hWx' : |frame ((1/n) • toPlane (extendedVertex P a i)) 0-col| ≤ ρ := by
    simpa [A,B,walkPoint_int,← hij,Real.norm_eq_abs] using hWx
  have hb := abs_le.mp hWx'
  simp only [map_smul,Pi.smul_apply,smul_eq_mul] at hp hq
  have hi : ¬ i ≤ 0 := by
    intro hi
    rw [extendedVertex_left P a i hi,R418.toPlane_add,R418.toPlane_zsmul,smul_add,map_add,map_smul,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hb
    have ht : (1/n)*(i : ℝ)*frame (toPlane a) 0 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr hn.le)
        (by exact_mod_cast hi)) hapos.le
    simp only [smul_smul,map_smul,Pi.smul_apply,smul_eq_mul] at hb
    linarith only [hp,hb.1,ht]
  have hi' : i ≤ (P.length : ℤ) := by
    by_contra h
    rw [extendedVertex_right P a i (lt_of_not_ge h),R418.toPlane_add,R418.toPlane_zsmul,smul_add,map_add,map_smul,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hb
    have ht : 0 ≤ (1/n)*((i-(P.length : ℤ) : ℤ) : ℝ)*frame (toPlane a) 0 :=
      mul_nonneg (mul_nonneg (one_div_nonneg.mpr hn.le) (by exact_mod_cast (show 0 ≤ i-(P.length : ℤ) by omega))) hapos.le
    simp only [smul_smul,map_smul,Pi.smul_apply,smul_eq_mul] at hb
    linarith only [hq,hb.2,ht]
  rw [extendedVertex_middle P a i (by omega) hi'] at hij
  exact ⟨P.getVert i.toNat,P.getVert_mem_support _,j,hij⟩

end AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks
