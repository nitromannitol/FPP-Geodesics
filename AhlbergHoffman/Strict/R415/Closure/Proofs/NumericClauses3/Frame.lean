/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses3.Cascade
public import AhlbergHoffman.Strict.R415.Integrator.Templates
public import AhlbergHoffman.Strict.R415.Integrator.Frames
public import AhlbergHoffman.Strict.R415.Geometry.Targets
import Mathlib.Tactic

/-! # The chosen rational frame at the face endpoint

For a frame satisfying `sourceFramePredicate` with tolerance `prec`, the endpoint `orientEnd f o`
has frame coordinate `o` within `(1 + s) fb prec` of `1` and transverse coordinate below `prec`
(`frame_end`). In the sheared `(A,B)` frame its coordinates are then within fixed bounds
(`oriented_end_bounds`), and its second tilted coordinate is `(tilt·a + (1 − m s) b)/((1−s²)(1−m²))`
(`eCoord_tilted`).
-/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses3
open Integrator Recipes Recipes.Access Extraction

section Generic

variable {μ : PlaneNorm} {f : FlatFace μ}

/-! ### The tilted thin-shape matrix -/

theorem eCoord_tilted (s t : ℝ) (w : Fin 2 → ℝ) :
    eCoord (tiltedMatrix s t) 0 w =
        (w 0 + (min (1/10) (max 0 s) + t) * w 1) / (1 - (min (1/10) (max 0 s) + t)^2) ∧
      eCoord (tiltedMatrix s t) 1 w =
        ((min (1/10) (max 0 s) + t) * w 0 + w 1) / (1 - (min (1/10) (max 0 s) + t)^2) := by
  set m := min (1/10) (max 0 s) + t
  have hE : tiltedMatrix s t = !![1, -m; -m, 1] := rfl
  unfold eCoord
  rw [hE, Matrix.inv_def, Matrix.det_fin_two_of, Matrix.adjugate_fin_two_of, Ring.inverse_eq_inv']
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply,
    smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  constructor <;> ring

theorem matAbsSum_tilted (s t : ℝ) :
    matAbsSum (tiltedMatrix s t) = 2 + 2 * |min (1/10) (max 0 s) + t| := by
  unfold matAbsSum tiltedMatrix
  simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, abs_one,
    abs_neg]
  ring

/-! ### The sheared frame -/

theorem s_lt_quarter (g : RoadGeometry f) : (g.s : ℝ) < 1/4 := by
  have h : ((g.s : ℚ) : ℝ) < ((1/4 : ℚ) : ℝ) := Rat.cast_lt.2 g.s_lt
  rwa [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h

theorem s_pos' (g : RoadGeometry f) : 0 < (g.s : ℝ) := Rat.cast_pos.2 g.s_pos

theorem abFrame_o (g : RoadGeometry f) (x : Plane) (o : Fin 2) :
    abFrame g x o =
      (g.frame x o - (g.s : ℝ) * g.frame x (Gauges.transverse o)) / (1 - (g.s : ℝ)^2) := by
  fin_cases o
  · exact abFrame_zero g x
  · exact abFrame_one g x

theorem abFrame_tr (g : RoadGeometry f) (x : Plane) (o : Fin 2) :
    abFrame g x (Gauges.transverse o) =
      (g.frame x (Gauges.transverse o) - (g.s : ℝ) * g.frame x o) / (1 - (g.s : ℝ)^2) := by
  fin_cases o
  · exact abFrame_one g x
  · exact abFrame_zero g x

theorem frame_eq_ab (g : RoadGeometry f) (x : Plane) (o : Fin 2) :
    g.frame x o = abFrame g x o + (g.s : ℝ) * abFrame g x (Gauges.transverse o) := by
  rw [abFrame_o, abFrame_tr]
  have hs : (g.s : ℝ) < 1/4 := s_lt_quarter g
  have hs0 : 0 < (g.s : ℝ) := s_pos' g
  have hd : (1 - (g.s : ℝ)^2) ≠ 0 := by nlinarith
  field_simp
  ring

theorem abs_oriented_le (g : RoadGeometry f) (o : Fin 2) (x : Plane) (i : Fin 2) :
    |orientedFrame g o x i| ≤ ‖(orientedFrame g o : Plane →L[ℝ] (Fin 2 → ℝ))‖ * ‖x‖ := by
  have h1 : |orientedFrame g o x i| ≤ ‖orientedFrame g o x‖ := by
    have := norm_le_pi_norm (orientedFrame g o x) i
    rwa [Real.norm_eq_abs] at this
  exact h1.trans ((orientedFrame g o : Plane →L[ℝ] (Fin 2 → ℝ)).le_opNorm x)

/-- The frame coordinates of the face endpoint. -/
theorem frame_end (g : RoadGeometry f) {s : ℚ} {prec : ℝ}
    (h : sourceFramePredicate f s prec g) (o : Fin 2) :
    |g.frame (orientEnd f o) o - 1| ≤ (1 + (g.s : ℝ)) * sourceFrameBudget f * prec ∧
      |g.frame (orientEnd f o) (Gauges.transverse o)| < prec := by
  obtain ⟨-, ha, hb, ht, hn⟩ := h
  refine ⟨?_, ht o⟩
  set d := orientEnd f o - g.frame.symm (Pi.single o 1) with hd_def
  have hd : ‖d‖ < prec := by
    fin_cases o
    · simpa [hd_def, orientEnd, norm_sub_rev] using ha
    · simpa [hd_def, orientEnd, norm_sub_rev] using hb
  have hfd : g.frame (orientEnd f o) o - 1 = g.frame d o := by
    simp [hd_def, map_sub]
  have hs0 : 0 ≤ (g.s : ℝ) := (s_pos' g).le
  have hφ := (hn o).1
  have h0 : |abFrame g d o| ≤ ‖(orientedFrame g o : Plane →L[ℝ] (Fin 2 → ℝ))‖ * ‖d‖ := by
    rw [← orientedFrame_zero]
    exact abs_oriented_le g o d 0
  have h1 : |abFrame g d (Gauges.transverse o)| ≤
      ‖(orientedFrame g o : Plane →L[ℝ] (Fin 2 → ℝ))‖ * ‖d‖ := by
    rw [← orientedFrame_one]
    exact abs_oriented_le g o d 1
  have hnd : ‖(orientedFrame g o : Plane →L[ℝ] (Fin 2 → ℝ))‖ * ‖d‖ ≤ sourceFrameBudget f * prec :=
    mul_le_mul hφ hd.le (norm_nonneg _) ((norm_nonneg _).trans hφ)
  rw [hfd, frame_eq_ab]
  calc |abFrame g d o + (g.s : ℝ) * abFrame g d (Gauges.transverse o)|
      ≤ |abFrame g d o| + (g.s : ℝ) * |abFrame g d (Gauges.transverse o)| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hs0]
    _ ≤ sourceFrameBudget f * prec + (g.s : ℝ) * (sourceFrameBudget f * prec) := by
        gcongr
        · exact h0.trans hnd
        · exact h1.trans hnd
    _ = (1 + (g.s : ℝ)) * sourceFrameBudget f * prec := by ring

/-- Bounds on the sheared coordinates of the endpoint. -/
theorem oriented_end_bounds (g : RoadGeometry f) {s : ℚ} {prec : ℝ}
    (h : sourceFramePredicate f s prec g) (o : Fin 2)
    (hp1 : (1 + (g.s : ℝ)) * sourceFrameBudget f * prec ≤ 1/8000) (hp2 : prec ≤ 1/10000) :
    1/2 ≤ orientedFrame g o (orientEnd f o) 0 ∧ orientedFrame g o (orientEnd f o) 0 ≤ 2 ∧
      |orientedFrame g o (orientEnd f o) 1| ≤ 1/2 := by
  obtain ⟨ha, hb⟩ := frame_end g h o
  rw [orientedFrame_zero, orientedFrame_one, abFrame_o, abFrame_tr]
  set a := g.frame (orientEnd f o) o
  set b := g.frame (orientEnd f o) (Gauges.transverse o)
  set σ := (g.s : ℝ)
  have hs : σ < 1/4 := s_lt_quarter g
  have hs0 : 0 < σ := s_pos' g
  have ha' := abs_le.1 (ha.trans hp1)
  have hb' := abs_lt.1 (hb.trans_le hp2)
  have hden : 0 < 1 - σ^2 := by nlinarith
  have hden1 : 1 - σ^2 ≤ 1 := by nlinarith
  have hden2 : 15/16 ≤ 1 - σ^2 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hden]
    nlinarith
  · rw [div_le_iff₀ hden]
    nlinarith
  · rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
    refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith

end Generic

end AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses3
