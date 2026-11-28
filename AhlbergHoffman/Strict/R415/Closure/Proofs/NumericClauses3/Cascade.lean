/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses3.Basic
import Mathlib.Tactic

/-! # The cascade of tolerances of the witness

`ζ = min 1 (ε/(100(H*+1)))` is positive, hence so are `e`, `a₀`, `ν`, the shared row tolerances
`δ, η, ε` (fine), the rates `A′, V′`, the phase scale `σ = 1/phaseSize`, `ϱ` and `εy`. The norm
comparison constant `cμ` is the chosen witness of `∃ d > 0, d ‖x‖ ≤ μ x`
(`Convex.exists_pos_mul_norm_le`). All field identities are `rfl`.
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

theorem constants_Hstar :
    (sourceConstants hPF hp hMoment hμ f).Hstar = 10*((sourceRadius hPF hp hMoment hμ : ℝ)+1)+1 :=
  rfl

theorem plan_ζ : ((SOD).schedule.plan f r).ζ =
    min 1 (r.ε/(100*((sourceConstants hPF hp hMoment hμ f).Hstar+1))) := rfl

theorem plan_c : ((SOD).schedule.plan f r).c = 1/4 := rfl

theorem plan_C : ((SOD).schedule.plan f r).C = 4 := rfl

theorem plan_q : ((SOD).schedule.plan f r).q = ⌈2*((SOD).fine f r o).K⌉₊ + 2 := rfl

theorem plan_e : ((SOD).schedule.plan f r).e =
    min ((SOD).schedule.plan f r).ζ (((SOD).schedule.plan f r).c * ((SOD).schedule.plan f r).ζ /
      (100*(((SOD).schedule.plan f r).C*((((SOD).schedule.plan f r).q : ℝ)+2)+3))) := rfl

theorem plan_a₀ : ((SOD).schedule.plan f r).a₀ =
    min (1/2) (((SOD).schedule.plan f r).e/(10*(|(((SOD).schedule.plan f r).q : ℝ)*
      P7.dyadicMenuMax ((SOD).schedule.plan f r).M₀ ((SOD).schedule.plan f r).J +
        2*((SOD).schedule.plan f r).T|+1))) := rfl

theorem plan_ν : ((SOD).schedule.plan f r).ν =
    min 1 (((SOD).schedule.plan f r).e/(10*((SOD).schedule.plan f r).C*
      (|(((SOD).schedule.plan f r).q : ℝ)*P7.dyadicMenuMax ((SOD).schedule.plan f r).M₀
        ((SOD).schedule.plan f r).J + 2*((SOD).schedule.plan f r).T|+1))) := rfl

theorem fine_δ : ((SOD).fine f r o).δ =
    min (rowTolerances ((SOD).schedule.plan f r).M₀ ((SOD).schedule.plan f r).J 2 (rowPeriod 66)
      ((SOD).fine f r o).ε).1 (((SOD).schedule.plan f r).ν/100) := rfl

theorem fine_η : ((SOD).fine f r o).η =
    min (rowTolerances ((SOD).schedule.plan f r).M₀ ((SOD).schedule.plan f r).J 2 (rowPeriod 66)
      ((SOD).fine f r o).ε).2.1
      (min (((SOD).schedule.plan f r).ν/100) (((SOD).schedule.plan f r).c/100)) := rfl

theorem plan_M₀_ge : (1 : ℝ) ≤ ((SOD).schedule.plan f r).M₀ := le_max_left _ _

theorem fine_ε : ((SOD).fine f r o).ε =
    min (((SOD).schedule.plan f r).e/100) (((SOD).schedule.plan f r).ν/100) := rfl

theorem fine_A' : ((SOD).fine f r o).A' =
    min (((SOD).schedule.plan f r).a₀/(100*((⌈2*((SOD).fine f r o).K⌉₊ : ℝ)+2)))
      (min (((SOD).fine f r o).η/(100*((((SOD).schedule.plan f r).q : ℝ)+1)*
        ((⌈2*((SOD).fine f r o).K⌉₊ : ℝ)+2))) (((SOD).schedule.plan f r).c/100)) := rfl

theorem fine_V' : ((SOD).fine f r o).V' =
    min (((SOD).fine f r o).A'/2) (((SOD).fine f r o).δ/100) := rfl

theorem fine_σ : ((SOD).fine f r o).σ = 1/((((SOD).schedule.plan f r).phaseSize : ℕ) : ℝ) := rfl

theorem fine_bb : ((SOD).fine f r o).bb = ((SOD).fine f r o).σ := rfl

theorem fine_ϱ : ((SOD).fine f r o).ϱ =
    min ((r.s : ℝ)/100000) (((SOD).fine f r o).σ/1000) := rfl

theorem fine_cμ : ((SOD).fine f r o).cμ =
    Classical.epsilon fun d : ℝ => 0 < d ∧ ∀ x, d*‖x‖ ≤ μ.1 x := rfl

theorem fine_εy : ((SOD).fine f r o).εy =
    ((SOD).fine f r o).σ*((SOD).fine f r o).V'/
      (100*(1+((SOD).fine f r o).σ/(((SOD).fine f r o).bb-((SOD).fine f r o).σ/2))) := rfl

theorem fine_εf : ((SOD).fine f r o).εf =
    min (1/100) (min
      (((SOD).fine f r o).σ*((SOD).fine f r o).V'*((SOD).fine f r o).cμ/
        (1000*(1+((SOD).fine f r o).σ/(((SOD).fine f r o).bb-((SOD).fine f r o).σ/2))*
          (sourceFrameBudget f+1)))
      (((SOD).fine f r o).A'*((SOD).fine f r o).cμ*((SOD).fine f r o).ϱ/
        (1000*(sourceFrameBudget f+1)))) := rfl

theorem fine_dmod : ((SOD).fine f r o).dmod =
    Classical.epsilon fun d : ℝ => 0 < d ∧ d < 1 ∧
      sourceExtremeMass f o ((SOD).fine f r o).Uf ((SOD).fine f r o).εf d := rfl

theorem fine_ρs : ((SOD).fine f r o).ρs =
    1+2*Geometry.frameStepBound (orientedFrame ((SOD).schedule.plan f r).g o) := rfl

theorem shape_H : ((SOD).shape f r o).H =
    1000 * ((candidateRadius 66 (sourceCandidates p) : ℝ)+1) * (sourceFrameBudget f+1) := rfl

theorem shape_c : ((SOD).shape f r o).c =
    1000000 * (sourceFrameBudget f+1)^4 * (max 0 (lengthConstant P F μ (min p 2))+1) *
      (planeL1 f.a+planeL1 f.b+1) := rfl

/-! ### Positivity -/

omit [IsProbabilityMeasure P] [IsProbabilityMeasure F] in
theorem sourceFrameBudget_pos (f : FlatFace μ) : 0 < sourceFrameBudget f := by
  unfold sourceFrameBudget
  positivity

theorem plan_ζ_pos : 0 < ((SOD).schedule.plan f r).ζ := by
  rw [plan_ζ, constants_Hstar]
  exact lt_min one_pos (div_pos r.hε (by positivity))

theorem plan_e_pos : 0 < ((SOD).schedule.plan f r).e := by
  have hζ := plan_ζ_pos hPF hp hMoment hμ f r
  rw [plan_e, plan_c, plan_C]
  exact lt_min hζ (div_pos (mul_pos (by norm_num) hζ) (by positivity))

theorem plan_a₀_pos : 0 < ((SOD).schedule.plan f r).a₀ := by
  have he := plan_e_pos hPF hp hMoment hμ f r
  rw [plan_a₀]
  exact lt_min (by norm_num) (div_pos he (by positivity))

theorem plan_ν_pos : 0 < ((SOD).schedule.plan f r).ν := by
  have he := plan_e_pos hPF hp hMoment hμ f r
  rw [plan_ν, plan_C]
  exact lt_min one_pos (div_pos he (by positivity))

theorem fine_ε_pos : 0 < ((SOD).fine f r o).ε := by
  have := plan_ν_pos hPF hp hMoment hμ f r
  have := plan_e_pos hPF hp hMoment hμ f r
  rw [fine_ε]
  exact lt_min (by linarith) (by linarith)

/-- The row-law tolerances of the witness are positive (design pass 2). -/
theorem rowTol_pos :
    0 < (rowTolerances ((SOD).schedule.plan f r).M₀ ((SOD).schedule.plan f r).J 2 (rowPeriod 66)
      ((SOD).fine f r o).ε).1 ∧
    0 < (rowTolerances ((SOD).schedule.plan f r).M₀ ((SOD).schedule.plan f r).J 2 (rowPeriod 66)
      ((SOD).fine f r o).ε).2.1 := by
  have h := rowTolerances_spec (zero_le_one.trans (plan_M₀_ge hPF hp hMoment hμ f r))
    ((SOD).schedule.plan f r).J (by norm_num : 0 < 2) (rowPeriod 66)
    (fine_ε_pos hPF hp hMoment hμ f r o)
  exact ⟨h.1, h.2.1⟩

theorem fine_δ_pos : 0 < ((SOD).fine f r o).δ := by
  have := plan_ν_pos hPF hp hMoment hμ f r
  rw [fine_δ]
  exact lt_min (rowTol_pos hPF hp hMoment hμ f r o).1 (by linarith)

theorem fine_η_pos : 0 < ((SOD).fine f r o).η := by
  have := plan_ν_pos hPF hp hMoment hμ f r
  rw [fine_η, plan_c]
  exact lt_min (rowTol_pos hPF hp hMoment hμ f r o).2 (lt_min (by linarith) (by norm_num))

theorem fine_A'_pos : 0 < ((SOD).fine f r o).A' := by
  have ha := plan_a₀_pos hPF hp hMoment hμ f r
  have hη := fine_η_pos hPF hp hMoment hμ f r o
  rw [fine_A', plan_c]
  exact lt_min (div_pos ha (by positivity)) (lt_min (div_pos hη (by positivity)) (by norm_num))

theorem fine_V'_pos : 0 < ((SOD).fine f r o).V' := by
  have hA := fine_A'_pos hPF hp hMoment hμ f r o
  have hδ := fine_δ_pos hPF hp hMoment hμ f r o
  rw [fine_V']
  exact lt_min (by linarith) (by linarith)

theorem fine_σ_pos : 0 < ((SOD).fine f r o).σ := by
  rw [fine_σ]
  exact div_pos one_pos (by exact_mod_cast ((SOD).schedule.plan f r).phaseSize.pos)

theorem fine_ϱ_pos : 0 < ((SOD).fine f r o).ϱ := by
  have hσ := fine_σ_pos hPF hp hMoment hμ f r o
  rw [fine_ϱ]
  exact lt_min (div_pos (Rat.cast_pos.2 r.hs) (by norm_num)) (by linarith)

theorem fine_bb_gt : ((SOD).fine f r o).σ / 2 < ((SOD).fine f r o).bb := by
  have hσ := fine_σ_pos hPF hp hMoment hμ f r o
  rw [fine_bb]
  linarith

omit [IsProbabilityMeasure P] [IsProbabilityMeasure F] in
theorem cμ_spec : 0 < (Classical.epsilon fun d : ℝ => 0 < d ∧ ∀ x, d*‖x‖ ≤ μ.1 x) ∧
    ∀ x, (Classical.epsilon fun d : ℝ => 0 < d ∧ ∀ x, d*‖x‖ ≤ μ.1 x) * ‖x‖ ≤ μ.1 x :=
  Classical.epsilon_spec (Convex.exists_pos_mul_norm_le μ.2)

theorem fine_cμ_pos : 0 < ((SOD).fine f r o).cμ := by
  rw [fine_cμ]
  exact cμ_spec.1

theorem fine_εy_nonneg : 0 ≤ ((SOD).fine f r o).εy := by
  have hσ := fine_σ_pos hPF hp hMoment hμ f r o
  have hV := fine_V'_pos hPF hp hMoment hμ f r o
  have hb := fine_bb_gt hPF hp hMoment hμ f r o
  rw [fine_εy]
  have h1 : 0 ≤ ((SOD).fine f r o).σ / (((SOD).fine f r o).bb - ((SOD).fine f r o).σ / 2) :=
    div_nonneg hσ.le (by linarith)
  exact div_nonneg (mul_nonneg hσ.le hV.le) (by linarith)

theorem fine_εf_nonneg : 0 ≤ ((SOD).fine f r o).εf := by
  have hσ := fine_σ_pos hPF hp hMoment hμ f r o
  have hV := fine_V'_pos hPF hp hMoment hμ f r o
  have hA := fine_A'_pos hPF hp hMoment hμ f r o
  have hb := fine_bb_gt hPF hp hMoment hμ f r o
  have hc := fine_cμ_pos hPF hp hMoment hμ f r o
  have hϱ := fine_ϱ_pos hPF hp hMoment hμ f r o
  have hfb := sourceFrameBudget_pos f
  rw [fine_εf]
  have h1 : 0 ≤ ((SOD).fine f r o).σ / (((SOD).fine f r o).bb - ((SOD).fine f r o).σ / 2) :=
    div_nonneg hσ.le (by linarith)
  refine le_min (by norm_num) (le_min ?_ ?_)
  · exact div_nonneg (mul_nonneg (mul_nonneg hσ.le hV.le) hc.le)
      (mul_nonneg (by linarith) (by linarith))
  · exact div_nonneg (mul_nonneg (mul_nonneg hA.le hc.le) hϱ.le) (by linarith)

theorem fine_ρs_nonneg : 0 ≤ ((SOD).fine f r o).ρs := by
  have := Geometry.one_le_frameStepBound (orientedFrame ((SOD).schedule.plan f r).g o)
  rw [fine_ρs]
  linarith

theorem shape_H_nonneg : 0 ≤ ((SOD).shape f r o).H := by
  have := sourceFrameBudget_pos f
  rw [shape_H]
  have : (0 : ℝ) ≤ (candidateRadius 66 (sourceCandidates p) : ℝ) := Nat.cast_nonneg _
  positivity

theorem shape_c_nonneg : 0 ≤ ((SOD).shape f r o).c := by
  have := sourceFrameBudget_pos f
  rw [shape_c]
  have h1 : 0 ≤ max 0 (lengthConstant P F μ (min p 2)) := le_max_left _ _
  have h2 : 0 ≤ planeL1 f.a + planeL1 f.b := by unfold planeL1; positivity
  positivity

end AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses3
