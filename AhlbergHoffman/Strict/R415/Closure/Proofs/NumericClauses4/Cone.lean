/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses4.Uf
public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses3.FrameRates
import Mathlib.Tactic

/-! # Cone margins, the thin-shape inverse and the cluster constants

* On `Ub` the cone-margin predicate gives `κ′ ‖φ x‖ ≤ eCoord E a (φ x)` and `‖φ x‖/4 ≤ h x`.
* `θh ≤ κ′/(100 (4 ‖E⁻¹‖₁ + κ′ + 1))` and `θh ≤ 1/(100 (8 (|h A| + |h B|) + 1))`.
* `E⁻¹ = (1 − m²)⁻¹ [[1, m], [m, 1]]`, so `‖E⁻¹‖₁ = 2(1 + m)/(1 − m²) ≤ 3`; with the frame bound
  `‖φ‖ ≤ fb`, `ρs = 1 + 2 fsb ≤ 4 fb + 3`, and both are below `H = 1000 (R+1)(fb+1)`.
-/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses4
open Integrator Recipes Recipes.Access Extraction NumericClauses3

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
  (f : FlatFace μ) (r : Request ((sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
  (o : Fin 2)

local notation "SOD" => sourceOrderedData hPF hp hMoment hμ

/-! ### The cone margin on `Ub` -/

section Margin

variable (hm : ∃ pair : ℝ × ℝ, sourceConeMarginPredicate f
  (sourceRequestData hPF hp hMoment hμ f r).1.g ((sourceRequestData hPF hp hMoment hμ f r).2.1 o).E
  ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).K o pair)

include hm in
theorem Ub_spec (x : Plane) (hx : x ∈ ((SOD).fine f r o).Ub) :
    (∀ a, ((SOD).fine f r o).κ' * ‖orientedFrame ((SOD).schedule.plan f r).g o x‖ ≤
        eCoord ((SOD).shape f r o).E a (orientedFrame ((SOD).schedule.plan f r).g o x)) ∧
      ‖orientedFrame ((SOD).schedule.plan f r).g o x‖ / 4 ≤ f.h x := by
  rw [fine_Ub] at hx
  obtain ⟨h1, h2, h3⟩ := hx
  exact (Classical.epsilon_spec hm).2.2 x h1 h2 h3

include hm in
/-- The margin inequality `(4 ‖E⁻¹‖₁ + κ′) θh ≤ κ′ / 2`. -/
theorem margin_θh :
    (4 * matAbsSum ((SOD).shape f r o).E⁻¹ + ((SOD).fine f r o).κ') * ((SOD).fine f r o).θh ≤
      ((SOD).fine f r o).κ' / 2 := by
  have hκ := (margin_pos hPF hp hMoment hμ f r o hm).2
  have hθ0 := fine_θh_pos hPF hp hMoment hμ f r o hκ
  have hM := matAbsSum_nonneg ((SOD).shape f r o).E⁻¹
  have hθ : ((SOD).fine f r o).θh ≤ ((SOD).fine f r o).κ' /
      (100*(4*matAbsSum ((SOD).shape f r o).E⁻¹ + ((SOD).fine f r o).κ' + 1)) := by
    rw [fine_θh]
    exact (min_le_right _ _).trans (min_le_left _ _)
  rw [le_div_iff₀ (by positivity)] at hθ
  nlinarith

end Margin

/-! ### The inverse thin-shape matrix and the cluster constants -/

theorem plan_T : ((SOD).schedule.plan f r).T =
    max 0 ((uniformAccessConstants hPF hp hMoment hμ f r.s (sourceCandidates p)
      ((SOD).schedule.plan f r).phaseSize).threshold ((SOD).schedule.plan f r).e) := rfl

theorem matAbsSum_shape_inv_le : matAbsSum ((SOD).shape f r o).E⁻¹ ≤ 3 := by
  have hδ := shape_δ_pos hPF hp hMoment hμ f r o
  have hfb := sourceFrameBudget_pos f
  rw [shape_E]
  set t := min (1/100) (((SOD).shape f r o).δ/(1000*(sourceFrameBudget f+1)))
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1/100 := min_le_left _ _
  have hs0 : 0 ≤ min (1/10 : ℝ) (max 0 (r.s : ℝ)) := le_min (by norm_num) (le_max_left _ _)
  have hs1 : min (1/10 : ℝ) (max 0 (r.s : ℝ)) ≤ 1/10 := min_le_left _ _
  set m := min (1/10 : ℝ) (max 0 (r.s : ℝ)) + t
  have hm0 : 0 < m := by positivity
  have hm1 : m ≤ 11/100 := by linarith
  have hd : 0 < 1 - m^2 := by nlinarith
  have hE : tiltedMatrix (r.s : ℝ) t = !![1, -m; -m, 1] := rfl
  rw [hE, Matrix.inv_def, Matrix.det_fin_two_of, Matrix.adjugate_fin_two_of, Ring.inverse_eq_inv']
  unfold matAbsSum
  simp only [Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    neg_neg, mul_one]
  have hdet : (1 - -m * -m) = 1 - m^2 := by ring
  rw [hdet, abs_of_pos (inv_pos.2 hd), abs_mul, abs_of_pos (inv_pos.2 hd), abs_of_pos hm0]
  have hkey : (1 - m^2)⁻¹ + (1 - m^2)⁻¹ * m + ((1 - m^2)⁻¹ * m + (1 - m^2)⁻¹) =
      (2 + 2 * m) / (1 - m^2) := by
    field_simp
    ring
  rw [hkey, div_le_iff₀ hd]
  nlinarith

section Frame

variable (hex : ∃ g : RoadGeometry f,
  sourceFramePredicate f r.s (sourceFramePrecision hPF hp hMoment hμ f r) g)

include hex in
theorem ρs_le : ((SOD).fine f r o).ρs ≤ 4 * sourceFrameBudget f + 3 := by
  have hn := norm_oriented_le hPF hp hMoment hμ f r o hex
  have hfs := frameStepBound_le (orientedFrame ((SOD).schedule.plan f r).g o)
  rw [fine_ρs]
  linarith

include hex in
/-- The bound `2 ‖E⁻¹‖₁ ρs ≤ H`. -/
theorem two_inv_ρs_le_H :
    2 * matAbsSum ((SOD).shape f r o).E⁻¹ * ((SOD).fine f r o).ρs ≤ ((SOD).shape f r o).H := by
  have hM := matAbsSum_shape_inv_le hPF hp hMoment hμ f r o
  have hM0 := matAbsSum_nonneg ((SOD).shape f r o).E⁻¹
  have hρ := ρs_le hPF hp hMoment hμ f r o hex
  have hρ0 := fine_ρs_nonneg hPF hp hMoment hμ f r o
  have hfb := sourceFrameBudget_pos f
  have hR : (0 : ℝ) ≤ (candidateRadius 66 (sourceCandidates p) : ℝ) := Nat.cast_nonneg _
  rw [shape_H]
  have e1 : 2 * matAbsSum ((SOD).shape f r o).E⁻¹ * ((SOD).fine f r o).ρs ≤
      2 * 3 * (4 * sourceFrameBudget f + 3) :=
    mul_le_mul (by linarith) hρ hρ0 (by norm_num)
  have e2 : 1000 * (sourceFrameBudget f + 1) ≤
      1000 * ((candidateRadius 66 (sourceCandidates p) : ℝ) + 1) * (sourceFrameBudget f + 1) := by
    nlinarith
  linarith

include hex in
/-- The bound `‖E⁻¹‖₁ (3 K + ρs) ≤ H`. -/
theorem inv_K_ρs_le_H :
    matAbsSum ((SOD).shape f r o).E⁻¹ * (3 * ((SOD).fine f r o).K + ((SOD).fine f r o).ρs) ≤
      ((SOD).shape f r o).H := by
  have hM := matAbsSum_shape_inv_le hPF hp hMoment hμ f r o
  have hM0 := matAbsSum_nonneg ((SOD).shape f r o).E⁻¹
  have hρ := ρs_le hPF hp hMoment hμ f r o hex
  have hρ0 := fine_ρs_nonneg hPF hp hMoment hμ f r o
  have hfb := sourceFrameBudget_pos f
  have hK0 := fine_K_ge hPF hp hMoment hμ f r o
  have hR : (0 : ℝ) ≤ (candidateRadius 66 (sourceCandidates p) : ℝ) := Nat.cast_nonneg _
  have e1 : matAbsSum ((SOD).shape f r o).E⁻¹ * (3 * ((SOD).fine f r o).K + ((SOD).fine f r o).ρs) ≤
      3 * (3 * ((SOD).fine f r o).K + (4 * sourceFrameBudget f + 3)) :=
    mul_le_mul hM (by linarith) (by linarith) (by norm_num)
  rw [shape_H]
  rw [fine_K] at e1 ⊢
  set R := (candidateRadius 66 (sourceCandidates p) : ℝ)
  set B := sourceFrameBudget f
  have e2 : B ≤ (R + 1) * B := by nlinarith
  have e3 : 1000 * (R + 1) * (B + 1) = 1000 * ((R + 1) * B) + 1000 * (R + 1) := by ring
  rw [e3]
  linarith

end Frame

/-- The plan's `T` is nonnegative. -/
theorem plan_T_nonneg : 0 ≤ ((SOD).schedule.plan f r).T := by
  rw [plan_T]
  exact le_max_left _ _

/-- The constant `ρs` is at least `1`. -/
theorem one_le_ρs : 1 ≤ ((SOD).fine f r o).ρs := by
  have := Geometry.one_le_frameStepBound (orientedFrame ((SOD).schedule.plan f r).g o)
  rw [fine_ρs]
  linarith

/-- The bound `(8 (|h A| + |h B|) + 1) θh ≤ 1/8`. -/
theorem slope_θh_le :
    (8 * (|f.h (Output.outputDirection ((SOD).schedule.plan f r).g o)| +
        |f.h (Output.outputDirection ((SOD).schedule.plan f r).g (Gauges.transverse o))|) + 1) *
      ((SOD).fine f r o).θh ≤ 1/8 := by
  have hθ : ((SOD).fine f r o).θh ≤ 1/(100*(8*(|f.h (Output.outputDirection
      ((SOD).schedule.plan f r).g o)| + |f.h (Output.outputDirection
        ((SOD).schedule.plan f r).g (Gauges.transverse o))|)+1)) := by
    rw [fine_θh]
    exact (min_le_right _ _).trans (min_le_right _ _)
  set X := 8 * (|f.h (Output.outputDirection ((SOD).schedule.plan f r).g o)| +
    |f.h (Output.outputDirection ((SOD).schedule.plan f r).g (Gauges.transverse o))|) + 1
  have hX : 0 < X := by positivity
  rw [le_div_iff₀ (by positivity)] at hθ
  nlinarith

end AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses4
