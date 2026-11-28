/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses4.Basic
public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses3.Frame
public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses3.FrameClauses
import Mathlib.Tactic

/-! # The fine cone `Uf` around the face endpoint

`Uf = {x | 0 < μ x, ‖x/μ(x) − e‖ < angle}` with `angle ≤ min (1, εy)/(100 (fb + 1))`. For the chosen
frame the endpoint has `φ(e)₀ ≥ 99/100` and `|φ(e)₁| ≤ 11/100` (since `s < 1/10`), and
`φ` moves `x/μ(x)` by less than `fb · angle < 1/100` from `φ(e)`. The transverse coordinate
`s φ₀ + φ₁` is the frame coordinate `g.frame x (transverse o)`, which is below
`(prec + (5/4) fb angle) μ(x) ≤ εy μ(x)`.
-/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses4
open Integrator Recipes Recipes.Access Extraction NumericClauses3

section Generic

variable {μ : PlaneNorm} {f : FlatFace μ}

theorem transverse_transverse (o : Fin 2) : Gauges.transverse (Gauges.transverse o) = o := by
  fin_cases o <;> rfl

/-- The frame coordinates of any vector are controlled by the oriented frame norm. -/
theorem abs_frame_le (g : RoadGeometry f) (o : Fin 2) (z : Plane) :
    |g.frame z o| ≤ (1 + (g.s : ℝ)) * (‖(orientedFrame g o : Plane →L[ℝ] (Fin 2 → ℝ))‖ * ‖z‖) ∧
      |g.frame z (Gauges.transverse o)| ≤
        (1 + (g.s : ℝ)) * (‖(orientedFrame g o : Plane →L[ℝ] (Fin 2 → ℝ))‖ * ‖z‖) := by
  have hs0 : 0 ≤ (g.s : ℝ) := (s_pos' g).le
  have h0 : |abFrame g z o| ≤ ‖(orientedFrame g o : Plane →L[ℝ] (Fin 2 → ℝ))‖ * ‖z‖ := by
    rw [← orientedFrame_zero]
    exact abs_oriented_le g o z 0
  have h1 : |abFrame g z (Gauges.transverse o)| ≤
      ‖(orientedFrame g o : Plane →L[ℝ] (Fin 2 → ℝ))‖ * ‖z‖ := by
    rw [← orientedFrame_one]
    exact abs_oriented_le g o z 1
  constructor
  · rw [frame_eq_ab]
    calc |abFrame g z o + (g.s : ℝ) * abFrame g z (Gauges.transverse o)|
        ≤ |abFrame g z o| + (g.s : ℝ) * |abFrame g z (Gauges.transverse o)| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_nonneg hs0]
      _ ≤ _ := by nlinarith
  · rw [frame_eq_ab, transverse_transverse]
    calc |abFrame g z (Gauges.transverse o) + (g.s : ℝ) * abFrame g z o|
        ≤ |abFrame g z (Gauges.transverse o)| + (g.s : ℝ) * |abFrame g z o| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_nonneg hs0]
      _ ≤ _ := by nlinarith

/-- The transverse coordinate of the sheared frame is the frame's own transverse coordinate. -/
theorem transverse_oriented (g : RoadGeometry f) (o : Fin 2) (x : Plane) :
    transverse (g.s : ℝ) (orientedFrame g o x) = g.frame x (Gauges.transverse o) := by
  unfold transverse
  rw [orientedFrame_zero, orientedFrame_one, abFrame_o, abFrame_tr]
  have hs := s_lt_quarter g
  have hs0 := s_pos' g
  have hd : (1 - (g.s : ℝ)^2) ≠ 0 := by nlinarith
  field_simp
  ring

/-- Sharper endpoint bounds when `s < 1/10`. -/
theorem oriented_end_bounds_fine (g : RoadGeometry f) {s : ℚ} {prec : ℝ}
    (h : sourceFramePredicate f s prec g) (o : Fin 2) (hs10 : (g.s : ℝ) < 1/10)
    (hp1 : (1 + (g.s : ℝ)) * sourceFrameBudget f * prec ≤ 1/8000) (hp2 : prec ≤ 1/10000) :
    99/100 ≤ orientedFrame g o (orientEnd f o) 0 ∧
      |orientedFrame g o (orientEnd f o) 1| ≤ 11/100 := by
  obtain ⟨ha, hb⟩ := frame_end g h o
  rw [orientedFrame_zero, orientedFrame_one, abFrame_o, abFrame_tr]
  set a := g.frame (orientEnd f o) o
  set b := g.frame (orientEnd f o) (Gauges.transverse o)
  set σ := (g.s : ℝ)
  have hs0 : 0 < σ := s_pos' g
  have ha' := abs_le.1 (ha.trans hp1)
  have hb' := abs_lt.1 (hb.trans_le hp2)
  have hden : 0 < 1 - σ^2 := by nlinarith
  have hden1 : 1 - σ^2 ≤ 1 := by nlinarith
  have hden2 : 99/100 ≤ 1 - σ^2 := by nlinarith
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hden]
    nlinarith
  · rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
    refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith

end Generic

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
  (f : FlatFace μ) (r : Request ((sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
  (o : Fin 2)
  (hex : ∃ g : RoadGeometry f,
    sourceFramePredicate f r.s (sourceFramePrecision hPF hp hMoment hμ f r) g)

local notation "SOD" => sourceOrderedData hPF hp hMoment hμ

theorem fine_Uf : ((SOD).fine f r o).Uf =
    {x : Plane | 0 < μ.1 x ∧ ‖(μ.1 x)⁻¹ • x - orientEnd f o‖ <
      min (1/(100*(sourceFrameBudget f+1))) (((SOD).fine f r o).εy/(100*(sourceFrameBudget f+1)))} :=
  rfl

include hex in
theorem chosen_s_lt : (((SOD).schedule.plan f r).g.s : ℝ) < 1/10 := by
  have hgs : (((SOD).schedule.plan f r).g.s : ℝ) = (r.s : ℝ) := by
    exact_mod_cast (chosen_spec hPF hp hMoment hμ f r hex).1
  rw [hgs]
  exact r.hsη.trans_le (min_le_right _ _)

include hex in
theorem end_bounds_fine :
    99/100 ≤ orientedFrame ((SOD).schedule.plan f r).g o (orientEnd f o) 0 ∧
      |orientedFrame ((SOD).schedule.plan f r).g o (orientEnd f o) 1| ≤ 11/100 :=
  oriented_end_bounds_fine _ (chosen_spec hPF hp hMoment hμ f r hex) o
    (chosen_s_lt hPF hp hMoment hμ f r hex)
    (prec_small hPF hp hMoment hμ f r).1 (prec_small hPF hp hMoment hμ f r).2

include hex in
/-- The fine cone lies in the positive half-plane and in the cone `κ = 1/4`. -/
theorem Uf_cone (x : Plane) (hx : x ∈ ((SOD).fine f r o).Uf) :
    0 ≤ orientedFrame ((SOD).schedule.plan f r).g o x 0 ∧
      |orientedFrame ((SOD).schedule.plan f r).g o x 1| ≤
        ((SOD).fine f r o).κ * orientedFrame ((SOD).schedule.plan f r).g o x 0 := by
  rw [fine_Uf] at hx
  obtain ⟨hc, hd⟩ := hx
  obtain ⟨he0, he1⟩ := end_bounds_fine hPF hp hMoment hμ f r o hex
  have hn := norm_oriented_le hPF hp hMoment hμ f r o hex
  have hfb := sourceFrameBudget_pos f
  set φ := orientedFrame ((SOD).schedule.plan f r).g o
  set c := μ.1 x
  set y := c⁻¹ • x
  set e := orientEnd f o
  have hxy : x = c • y := by
    simp only [y, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have hang : ‖y - e‖ < 1/(100*(sourceFrameBudget f+1)) := hd.trans_le (min_le_left _ _)
  have hsmall : ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ * ‖y - e‖ ≤ 1/100 := by
    have h1 : ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ * ‖y - e‖ ≤
        sourceFrameBudget f * (1/(100*(sourceFrameBudget f+1))) :=
      mul_le_mul hn hang.le (norm_nonneg _) hfb.le
    have h2 : sourceFrameBudget f * (1/(100*(sourceFrameBudget f+1))) ≤ 1/100 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hφy : ∀ i, φ y i = φ e i + φ (y - e) i := by
    intro i
    rw [map_sub, Pi.sub_apply]
    ring
  have hd0 := abs_oriented_le ((SOD).schedule.plan f r).g o (y - e) 0
  have hd1 := abs_oriented_le ((SOD).schedule.plan f r).g o (y - e) 1
  have hy0 : 98/100 ≤ φ y 0 := by
    rw [hφy 0]
    have := (abs_le.1 (hd0.trans hsmall)).1
    linarith
  have hy1 : |φ y 1| ≤ 12/100 := by
    rw [hφy 1]
    refine (abs_add_le _ _).trans ?_
    linarith [hd1.trans hsmall]
  have hx0 : φ x 0 = c * φ y 0 := by rw [hxy, map_smul, Pi.smul_apply, smul_eq_mul]
  have hx1 : φ x 1 = c * φ y 1 := by rw [hxy, map_smul, Pi.smul_apply, smul_eq_mul]
  rw [hx0, hx1, NumericClauses4.fine_κ, abs_mul, abs_of_pos hc]
  constructor
  · positivity
  · nlinarith

include hex in
/-- The transverse coordinate on the fine cone. -/
theorem Uf_transverse (x : Plane) (hx : x ∈ ((SOD).fine f r o).Uf) :
    |transverse (((SOD).schedule.plan f r).g.s : ℝ)
        (orientedFrame ((SOD).schedule.plan f r).g o x)| ≤ ((SOD).fine f r o).εy * μ.1 x := by
  rw [fine_Uf] at hx
  obtain ⟨hc, hd⟩ := hx
  have hspec := chosen_spec hPF hp hMoment hμ f r hex
  obtain ⟨-, hb⟩ := frame_end _ hspec o
  have hn := norm_oriented_le hPF hp hMoment hμ f r o hex
  have hfb := sourceFrameBudget_pos f
  have hεy := fine_εy_nonneg hPF hp hMoment hμ f r o
  have hs := s_lt_quarter ((SOD).schedule.plan f r).g
  have hs0 := s_pos' ((SOD).schedule.plan f r).g
  set g := ((SOD).schedule.plan f r).g
  set c := μ.1 x
  set y := c⁻¹ • x
  set e := orientEnd f o
  have hxy : x = c • y := by
    simp only [y, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have hang : ‖y - e‖ < ((SOD).fine f r o).εy/(100*(sourceFrameBudget f+1)) :=
    hd.trans_le (min_le_right _ _)
  -- the precision is below εy/10000
  have hprec : sourceFramePrecision hPF hp hMoment hμ f r ≤ ((SOD).fine f r o).εy / 10000 := by
    rw [framePrecision_eq hPF hp hMoment hμ f r o]
    have hB : 1 ≤ (sourceFrameBudget f + 1)^6 := one_le_pow₀ (by linarith)
    have hm : min (min ((SOD).fine f r o).εy
        (min (1/100) (((SOD).shape f r o).δ/(1000*(sourceFrameBudget f+1))))) (min r.η 1) ≤
        ((SOD).fine f r o).εy := (min_le_left _ _).trans (min_le_left _ _)
    have hm0 : 0 ≤ ((SOD).fine f r o).εy := hεy
    calc _ ≤ ((SOD).fine f r o).εy / (10000*(sourceFrameBudget f+1)^6) :=
          div_le_div_of_nonneg_right hm (by positivity)
      _ ≤ ((SOD).fine f r o).εy / 10000 :=
          div_le_div_of_nonneg_left hm0 (by norm_num) (by nlinarith)
  have hgy : |g.frame (y - e) (Gauges.transverse o)| ≤ ((SOD).fine f r o).εy / 80 := by
    have h1 := (abs_frame_le g o (y - e)).2
    have h2 : ‖(orientedFrame g o : Plane →L[ℝ] (Fin 2 → ℝ))‖ * ‖y - e‖ ≤
        sourceFrameBudget f * (((SOD).fine f r o).εy/(100*(sourceFrameBudget f+1))) :=
      mul_le_mul hn hang.le (norm_nonneg _) hfb.le
    have h3 : sourceFrameBudget f * (((SOD).fine f r o).εy/(100*(sourceFrameBudget f+1))) ≤
        ((SOD).fine f r o).εy / 100 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h4 : (1 + (g.s : ℝ)) * (‖(orientedFrame g o : Plane →L[ℝ] (Fin 2 → ℝ))‖ * ‖y - e‖) ≤
        (5/4) * (((SOD).fine f r o).εy / 100) :=
      mul_le_mul (by linarith) (h2.trans h3) (by positivity) (by norm_num)
    linarith
  have hgy' : |g.frame y (Gauges.transverse o)| ≤ ((SOD).fine f r o).εy := by
    have hsplit : g.frame y (Gauges.transverse o) =
        g.frame e (Gauges.transverse o) + g.frame (y - e) (Gauges.transverse o) := by
      rw [map_sub, Pi.sub_apply]
      ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    linarith [hb.le.trans hprec]
  rw [transverse_oriented, hxy, map_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc,
    mul_comm (((SOD).fine f r o).εy)]
  exact mul_le_mul_of_nonneg_left hgy' hc.le

/-- The thin-shape matrix is invertible (`det = 1 − m²`, `0 < m ≤ 11/100`). -/
theorem shape_E_det_pos : 0 < ((SOD).shape f r o).E.det := by
  have hδ := shape_δ_pos hPF hp hMoment hμ f r o
  have hfb := sourceFrameBudget_pos f
  rw [shape_E]
  set t := min (1/100) (((SOD).shape f r o).δ/(1000*(sourceFrameBudget f+1)))
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1/100 := min_le_left _ _
  have hs0 : 0 ≤ min (1/10 : ℝ) (max 0 (r.s : ℝ)) := le_min (by norm_num) (le_max_left _ _)
  have hs1 : min (1/10 : ℝ) (max 0 (r.s : ℝ)) ≤ 1/10 := min_le_left _ _
  unfold tiltedMatrix
  rw [Matrix.det_fin_two_of]
  nlinarith

theorem shape_E_mul_inv : ((SOD).shape f r o).E * ((SOD).shape f r o).E⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (shape_E_det_pos hPF hp hMoment hμ f r o).ne')

end AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses4
