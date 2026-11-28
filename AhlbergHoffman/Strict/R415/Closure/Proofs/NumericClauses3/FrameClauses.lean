/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses3.Frame
import Mathlib.Tactic

/-! # Frame clauses of the witness

With the frame existence premise (`source_frame_exists`) the chosen frame satisfies `sourceFramePredicate` at
`prec = min (min εy tilt) (min η 1)/(10000 (fb+1)^6)`. Hence `(1 + s) fb prec ≤ 1/8000`,
`prec ≤ 1/10000` and `prec ≤ tilt/10000`, so the endpoint's sheared coordinates satisfy
`1/2 ≤ φ(e)₀ ≤ 2`, `|φ(e)₁| ≤ 1/2`, and its tilted coordinates satisfy `eCoord 0 ≤ 3`,
`eCoord 1 ≤ 2 tilt`. The norm bounds `‖φ‖ ≤ fb` give the three rate clauses.
-/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses3
open Integrator Recipes Recipes.Access Extraction

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
  (f : FlatFace μ) (r : Request ((sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
  (o : Fin 2)

local notation "SOD" => sourceOrderedData hPF hp hMoment hμ

/-! ### Field identities -/

theorem framePrecision_eq : sourceFramePrecision hPF hp hMoment hμ f r =
    min (min ((SOD).fine f r o).εy
      (min (1/100) (((SOD).shape f r o).δ/(1000*(sourceFrameBudget f+1)))))
      (min r.η 1)/(10000*(sourceFrameBudget f+1)^6) := rfl

theorem shape_E : ((SOD).shape f r o).E =
    tiltedMatrix (r.s : ℝ) (min (1/100) (((SOD).shape f r o).δ/(1000*(sourceFrameBudget f+1)))) :=
  rfl

theorem shape_δ_eq : ((SOD).shape f r o).δ =
    (uniformAccessConstants hPF hp hMoment hμ f r.s (sourceCandidates p)
      ((SOD).schedule.plan f r).phaseSize).thinWidth ((SOD).schedule.plan f r).e := rfl

theorem shape_δ_pos : 0 < ((SOD).shape f r o).δ := by
  rw [shape_δ_eq]
  exact AccessConstants.thinWidth_pos _ _

theorem fine_R' : ((SOD).fine f r o).R' =
    10*(sourceFrameBudget f+1)*(max 0 (lengthConstant P F μ (min p 2))+1)*
      (planeL1 f.a+planeL1 f.b+1)/((SOD).fine f r o).σ+1 := rfl

/-! ### The chosen frame -/

variable (hex : ∃ g : RoadGeometry f,
  sourceFramePredicate f r.s (sourceFramePrecision hPF hp hMoment hμ f r) g)

include hex in
theorem chosen_spec : sourceFramePredicate f r.s (sourceFramePrecision hPF hp hMoment hμ f r)
    ((SOD).schedule.plan f r).g :=
  Classical.epsilon_spec hex

theorem prec_le_tilt : sourceFramePrecision hPF hp hMoment hμ f r ≤
    min (1/100) (((SOD).shape f r o).δ/(1000*(sourceFrameBudget f+1))) /
      (10000*(sourceFrameBudget f+1)^6) := by
  have := sourceFrameBudget_pos f
  rw [framePrecision_eq hPF hp hMoment hμ f r o]
  exact div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by positivity)

theorem prec_le_one : sourceFramePrecision hPF hp hMoment hμ f r ≤
    1 / (10000*(sourceFrameBudget f+1)^6) := by
  have := sourceFrameBudget_pos f
  rw [framePrecision_eq hPF hp hMoment hμ f r 0]
  exact div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)

theorem prec_small :
    (1 + (((SOD).schedule.plan f r).g.s : ℝ)) * sourceFrameBudget f *
        sourceFramePrecision hPF hp hMoment hμ f r ≤ 1/8000 ∧
      sourceFramePrecision hPF hp hMoment hμ f r ≤ 1/10000 := by
  have hfb := sourceFrameBudget_pos f
  have hu := prec_le_one hPF hp hMoment hμ f r
  have hs := s_lt_quarter ((SOD).schedule.plan f r).g
  have hs0 := s_pos' ((SOD).schedule.plan f r).g
  set B := sourceFrameBudget f + 1 with hB
  have hB1 : 1 ≤ B := by linarith
  have hB6 : B ≤ B^6 := le_self_pow₀ hB1 (by norm_num)
  have hB6' : 1 ≤ B^6 := hB1.trans hB6
  have hpos : 0 < 10000 * B^6 := by positivity
  constructor
  · calc (1 + (((SOD).schedule.plan f r).g.s : ℝ)) * sourceFrameBudget f *
          sourceFramePrecision hPF hp hMoment hμ f r
        ≤ (1 + (((SOD).schedule.plan f r).g.s : ℝ)) * sourceFrameBudget f * (1 / (10000*B^6)) :=
          mul_le_mul_of_nonneg_left hu (by positivity)
      _ ≤ (5/4) * B^6 * (1 / (10000*B^6)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith
      _ = 1/8000 := by field_simp; ring
  · calc sourceFramePrecision hPF hp hMoment hμ f r ≤ 1 / (10000*B^6) := hu
      _ ≤ 1 / 10000 := by
          rw [div_le_div_iff₀ hpos (by norm_num)]
          nlinarith

include hex in
theorem end_bounds :
    1/2 ≤ orientedFrame ((SOD).schedule.plan f r).g o (orientEnd f o) 0 ∧
      orientedFrame ((SOD).schedule.plan f r).g o (orientEnd f o) 0 ≤ 2 ∧
      |orientedFrame ((SOD).schedule.plan f r).g o (orientEnd f o) 1| ≤ 1/2 :=
  oriented_end_bounds _ (chosen_spec hPF hp hMoment hμ f r hex) o
    (prec_small hPF hp hMoment hμ f r).1 (prec_small hPF hp hMoment hμ f r).2

include hex in
theorem norm_oriented_le :
    ‖(orientedFrame ((SOD).schedule.plan f r).g o : Plane →L[ℝ] (Fin 2 → ℝ))‖ ≤
      sourceFrameBudget f :=
  ((chosen_spec hPF hp hMoment hμ f r hex).2.2.2.2 o).1

include hex in
/-- The tilted coordinates of the endpoint. -/
theorem eCoord_end_bounds :
    eCoord ((SOD).shape f r o).E 0
        (orientedFrame ((SOD).schedule.plan f r).g o (orientEnd f o)) ≤ 3 ∧
      eCoord ((SOD).shape f r o).E 1
        (orientedFrame ((SOD).schedule.plan f r).g o (orientEnd f o)) ≤
        2 * min (1/100) (((SOD).shape f r o).δ/(1000*(sourceFrameBudget f+1))) := by
  have hspec := chosen_spec hPF hp hMoment hμ f r hex
  obtain ⟨hw0, hw0', hw1⟩ := end_bounds hPF hp hMoment hμ f r o hex
  obtain ⟨ha, hb⟩ := frame_end _ hspec o
  have hps := prec_small hPF hp hMoment hμ f r
  have hpt := prec_le_tilt hPF hp hMoment hμ f r o
  have hfb := sourceFrameBudget_pos f
  have hδ := shape_δ_pos hPF hp hMoment hμ f r o
  set tilt := min (1/100) (((SOD).shape f r o).δ/(1000*(sourceFrameBudget f+1))) with htilt
  have ht0 : 0 < tilt := lt_min (by norm_num) (by positivity)
  have ht1 : tilt ≤ 1/100 := min_le_left _ _
  set g := ((SOD).schedule.plan f r).g
  have hgs : (g.s : ℝ) = (r.s : ℝ) := by exact_mod_cast hspec.1
  have hrs0 : 0 < (r.s : ℝ) := Rat.cast_pos.2 r.hs
  have hrs1 : (r.s : ℝ) < 1/10 := r.hsη.trans_le (min_le_right _ _)
  have hmin : min (1/10) (max 0 (r.s : ℝ)) = (r.s : ℝ) := by
    rw [max_eq_right hrs0.le, min_eq_right hrs1.le]
  rw [shape_E, (eCoord_tilted _ _ _).1, (eCoord_tilted _ _ _).2, hmin]
  -- the endpoint coordinates
  rw [orientedFrame_zero] at hw0 hw0'
  rw [orientedFrame_one] at hw1
  rw [orientedFrame_zero, orientedFrame_one, abFrame_o, abFrame_tr]
  rw [abFrame_o] at hw0 hw0'
  rw [abFrame_tr] at hw1
  set a := g.frame (orientEnd f o) o
  set b := g.frame (orientEnd f o) (Gauges.transverse o)
  rw [hgs] at hw0 hw0' hw1 ⊢
  set s := (r.s : ℝ)
  have hden : 0 < 1 - s^2 := by nlinarith
  have hden2 : 99/100 ≤ 1 - s^2 := by nlinarith
  set m := s + tilt
  have hm0 : 0 < m := by positivity
  have hm1 : m ≤ 11/100 := by linarith
  have hdm : 98/100 ≤ 1 - m^2 := by nlinarith
  have hb' : |b| ≤ tilt / 10000 := by
    refine hb.le.trans (hpt.trans ?_)
    have hB : 1 ≤ (sourceFrameBudget f + 1)^6 := one_le_pow₀ (by linarith)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have ha' : a ≤ 1 + 1/8000 := by
    have := (abs_le.1 (ha.trans hps.1)).2
    linarith
  have hms0 : m * s ≤ 11/100 * (1/10) := mul_le_mul hm1 hrs1.le hrs0.le (by norm_num)
  have hms : 0 ≤ 1 - m * s := by nlinarith
  have hms1 : 1 - m * s ≤ 1 := by nlinarith
  have hD : 97/100 ≤ (1 - s^2) * (1 - m^2) := by
    have := mul_le_mul hden2 hdm (by norm_num) (by linarith)
    linarith
  constructor
  · -- eCoord 0 = (w₀ + m w₁)/(1 − m²) with w₀ ≤ 2, |w₁| ≤ 1/2
    have hw1' := (abs_le.1 hw1).2
    rw [div_le_iff₀ (by linarith)]
    generalize (a - s * b) / (1 - s^2) = w0 at hw0' ⊢
    generalize (b - s * a) / (1 - s^2) = w1 at hw1' ⊢
    have e1 : m * w1 ≤ m * (1/2) := mul_le_mul_of_nonneg_left hw1' hm0.le
    nlinarith
  · have hab := abs_le.1 hb'
    have hkey : (m * ((a - s * b) / (1 - s^2)) + (b - s * a) / (1 - s^2)) / (1 - m^2) =
        (tilt * a + (1 - m * s) * b) / ((1 - s^2) * (1 - m^2)) := by
      field_simp
      ring
    rw [hkey, div_le_iff₀ (by positivity)]
    have hnum : tilt * a + (1 - m * s) * b ≤ (10003/10000) * tilt := by
      have e1 : tilt * a ≤ tilt * (1 + 1/8000) := mul_le_mul_of_nonneg_left ha' ht0.le
      have e2 : (1 - m * s) * b ≤ (1 - m * s) * (tilt / 10000) :=
        mul_le_mul_of_nonneg_left hab.2 hms
      have e3 : (1 - m * s) * (tilt / 10000) ≤ tilt / 10000 :=
        mul_le_of_le_one_left (by positivity) hms1
      linarith
    have e4 : tilt * (97/100) ≤ tilt * ((1 - s^2) * (1 - m^2)) :=
      mul_le_mul_of_nonneg_left hD ht0.le
    linarith

include hex in
theorem eCoord_one_lt_δ :
    eCoord ((SOD).shape f r o).E 1
        (orientedFrame ((SOD).schedule.plan f r).g o (orientEnd f o)) < ((SOD).shape f r o).δ := by
  have h := (eCoord_end_bounds hPF hp hMoment hμ f r o hex).2
  have hfb := sourceFrameBudget_pos f
  have hδ := shape_δ_pos hPF hp hMoment hμ f r o
  have ht : min (1/100) (((SOD).shape f r o).δ/(1000*(sourceFrameBudget f+1))) ≤
      ((SOD).shape f r o).δ/(1000*(sourceFrameBudget f+1)) := min_le_right _ _
  have h2 : ((SOD).shape f r o).δ/(1000*(sourceFrameBudget f+1)) ≤ ((SOD).shape f r o).δ/1000 :=
    div_le_div_of_nonneg_left hδ.le (by norm_num) (by linarith)
  linarith

end AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses3
