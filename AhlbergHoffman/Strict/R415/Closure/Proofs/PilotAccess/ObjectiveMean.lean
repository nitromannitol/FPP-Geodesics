/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.LocalizedAccess
import Mathlib.Tactic

/-! # The mean of the cut objective at a phase template

A spatial kernel keeping all phases commutes with the phase template (`merge_withPhases`), so the
mean of the cell envelope at a template is at most `2^{|N|}` times the mean of its function at the
template (`lintegral_cellEnvelope_withPhases`). The objective is `W/β + V/n^γ`, so the means of the local
`U` (at most `Cβ`) and of the local `V` (at most `C' n^γ`) bound its mean by
`2^{|box|} C + C'`, uniformly in the mark (`objective_mean_of`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Access

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- A merge keeping all phases commutes with a phase template. -/
theorem merge_withPhases (I : Run P p S) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ))
    {K : Set I.Coord} (hK : phaseSet I ⊆ K) (ω y : I.Ω) :
    merge K (withPhases I π ω) y = withPhases I π (merge K ω y) := by
  funext i
  rcases i with e | r | k
  · simp only [merge, withPhases]
  · simp only [merge, withPhases]
  · have hk : (.inr (.inr k) : I.Coord) ∈ K := hK ⟨k.1, k.2, rfl⟩
    simp only [merge, withPhases]
    exact ite_eq_left hk

theorem spatialKernel_withPhases (I : Run P p S) (Q : Measure I.Ω)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) {K : Set I.Coord}
    (hK : phaseSet I ⊆ K) (f : I.Ω → ℝ≥0∞) (ω : I.Ω) :
    spatialKernel Q K f (withPhases I π ω) = spatialKernel Q K (fun z => f (withPhases I π z)) ω := by
  unfold spatialKernel
  congr 1
  funext y
  rw [merge_withPhases I π hK]

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-- **The cell envelope at a phase template** has mean at most `2^{|N|}` times the mean of its
function at the template. -/
theorem lintegral_cellEnvelope_withPhases (I : Run P p S)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (cellOf : I.Coord → ℤ × ℤ)
    (N : Finset (ℤ × ℤ)) {f : I.Ω → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, (cellEnvelope (I.Q F) cellOf (phaseSet I) N f (withPhases I π ω) : ℝ≥0∞) ∂I.Q F ≤
      2 ^ N.card * ∫⁻ ω, f (withPhases I π ω) ∂I.Q F := by
  have hfw : Measurable (fun z => f (withPhases I π z)) := hf.comp (measurable_withPhases I π)
  have hmB : ∀ B ∈ N.powerset, Measurable (fun ω => ((spatialKernel (I.Q F)
      (cellOf ⁻¹' ↑B ∪ phaseSet I) f (withPhases I π ω)).toNNReal : ℝ≥0∞)) := fun B _ =>
    ((measurable_spatialKernel _ _ hf).comp (measurable_withPhases I π)).ennreal_toNNReal.coe_nnreal_ennreal
  unfold cellEnvelope
  simp only [ENNReal.ofNNReal_finsetSum]
  rw [lintegral_finsetSum _ hmB]
  calc ∑ B ∈ N.powerset, ∫⁻ ω, ((spatialKernel (I.Q F) (cellOf ⁻¹' ↑B ∪ phaseSet I) f
          (withPhases I π ω)).toNNReal : ℝ≥0∞) ∂I.Q F
      ≤ ∑ B ∈ N.powerset, ∫⁻ ω, spatialKernel (I.Q F) (cellOf ⁻¹' ↑B ∪ phaseSet I)
          (fun z => f (withPhases I π z)) ω ∂I.Q F := by
        refine Finset.sum_le_sum fun B _ => lintegral_mono fun ω => ?_
        rw [spatialKernel_withPhases I (I.Q F) π subset_union_right]
        exact ENNReal.coe_toNNReal_le_self
    _ = ∑ _B ∈ N.powerset, ∫⁻ ω, f (withPhases I π ω) ∂I.Q F :=
        Finset.sum_congr rfl fun B _ =>
          lintegral_spatialKernel (World.coordinateLaw I.U I.periods I.plan.phaseSize F) _ hfw
    _ = 2 ^ N.card * ∫⁻ ω, f (withPhases I π ω) ∂I.Q F := by
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
        push_cast
        rfl

theorem card_cellBox (c : ℤ × ℤ) (R : ℕ) : (cellBox c R).card = (cellBox (0, 0) R).card := by
  have h : ∀ a : ℤ, (a + (R : ℤ) + 1 - (a - (R : ℤ))).toNat = 2 * R + 1 := fun a => by omega
  unfold cellBox
  rw [Finset.card_product, Finset.card_product]
  simp only [Int.card_Icc, h]

variable (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The mean of the objective.** At a phase template the objective is integrable with mean at most
`2^{|box|} C + C'`, from the means of the local `U` and `V`. -/
theorem objective_mean_of (D : AccessDesign) (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) {C C' : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (hmeas : Measurable (RealizedAccess.objective hPF hp hMoment hμ D I o c))
    (hmU : Measurable (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c))
    (hU : ∫⁻ ω, RealizedAccess.localU hPF hp hMoment hμ D I o c (withPhases I π ω) ∂I.Q F ≤
      ENNReal.ofReal (C * I.β))
    (hV : ∫⁻ ω, RealizedAccess.localV hPF hp hMoment hμ D I o c (withPhases I π ω) ∂I.Q F ≤
      ENNReal.ofReal (C' * (I.n : ℝ) ^ D.gaugeExponent)) :
    Integrable (fun ω => (RealizedAccess.objective hPF hp hMoment hμ D I o c
        (withPhases I π ω) : ℝ)) (I.Q F) ∧
      ∫ ω, (RealizedAccess.objective hPF hp hMoment hμ D I o c (withPhases I π ω) : ℝ) ∂I.Q F ≤
        2 ^ (cellBox (0, 0) D.supportRadius).card * C + C' := by
  set k := (cellBox (0, 0) D.supportRadius).card with hk
  have hβ : 0 < I.β := lt_of_lt_of_le I.hc₀ I.lower
  have hn : (0 : ℝ) < (I.n : ℝ) ^ D.gaugeExponent := by
    have : (0 : ℝ) < (I.n : ℝ) := by exact_mod_cast I.n.pos
    positivity
  have hβ0 : I.β.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hβ).ne'
  have ha0 : (gaugeNorm D I).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (show 0 < gaugeNorm D I from hn)).ne'
  have hβ' : (I.β.toNNReal : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hβ0
  have ha' : ((gaugeNorm D I).toNNReal : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr ha0
  have hβt : (I.β.toNNReal : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hat : ((gaugeNorm D I).toNNReal : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hmLU : Measurable (RealizedAccess.localU hPF hp hMoment hμ D I o c) :=
    measurable_spatialKernel _ _ hmU
  -- the mean of the cell envelope
  have hW : ∫⁻ ω, (cellEnvelope (I.Q F) (RealizedAccess.cell I o) (phaseSet I)
      (cellBox c D.supportRadius) (RealizedAccess.localU hPF hp hMoment hμ D I o c)
        (withPhases I π ω) : ℝ≥0∞) ∂I.Q F ≤ 2 ^ k * ENNReal.ofReal (C * I.β) := by
    refine (lintegral_cellEnvelope_withPhases I π _ _ hmLU).trans ?_
    rw [card_cellBox]
    exact mul_le_mul_right hU _
  have hWm : Measurable (fun ω => (cellEnvelope (I.Q F) (RealizedAccess.cell I o) (phaseSet I)
      (cellBox c D.supportRadius) (RealizedAccess.localU hPF hp hMoment hμ D I o c)
        (withPhases I π ω) : ℝ≥0∞)) :=
    ((measurable_cellEnvelope _ _ _ _ hmLU).comp (measurable_withPhases I π)).coe_nnreal_ennreal
  -- the mean of the objective
  have hobj : ∀ ω, (RealizedAccess.objective hPF hp hMoment hμ D I o c (withPhases I π ω) :
      ℝ≥0∞) = (cellEnvelope (I.Q F) (RealizedAccess.cell I o) (phaseSet I)
        (cellBox c D.supportRadius) (RealizedAccess.localU hPF hp hMoment hμ D I o c)
          (withPhases I π ω) : ℝ≥0∞) * (I.β.toNNReal : ℝ≥0∞)⁻¹ +
        ((RealizedAccess.localV hPF hp hMoment hμ D I o c (withPhases I π ω)).toNNReal : ℝ≥0∞) *
          ((gaugeNorm D I).toNNReal : ℝ≥0∞)⁻¹ := by
    intro ω
    unfold RealizedAccess.objective jointObjective
    rw [ENNReal.coe_add, ENNReal.coe_div hβ0, ENNReal.coe_div ha0, div_eq_mul_inv, div_eq_mul_inv]
  have hint : ∫⁻ ω, (RealizedAccess.objective hPF hp hMoment hμ D I o c (withPhases I π ω) :
      ℝ≥0∞) ∂I.Q F ≤ ENNReal.ofReal (2 ^ k * C + C') := by
    simp only [hobj]
    rw [lintegral_add_left (hWm.mul_const _), lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hβ'),
      lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 ha')]
    have hV' : ∫⁻ ω, ((RealizedAccess.localV hPF hp hMoment hμ D I o c
        (withPhases I π ω)).toNNReal : ℝ≥0∞) ∂I.Q F ≤
        ENNReal.ofReal (C' * (I.n : ℝ) ^ D.gaugeExponent) :=
      (lintegral_mono fun ω => ENNReal.coe_toNNReal_le_self).trans hV
    have e1 : 2 ^ k * ENNReal.ofReal (C * I.β) * (I.β.toNNReal : ℝ≥0∞)⁻¹ =
        ENNReal.ofReal (2 ^ k * C) := by
      rw [ENNReal.ofReal_mul hC, mul_assoc, mul_assoc, ← ENNReal.ofReal_coe_nnreal,
        Real.coe_toNNReal _ hβ.le, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hβ).ne'
          ENNReal.ofReal_ne_top,
        mul_one, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
      norm_num
    have e2 : ENNReal.ofReal (C' * (I.n : ℝ) ^ D.gaugeExponent) *
        ((gaugeNorm D I).toNNReal : ℝ≥0∞)⁻¹ = ENNReal.ofReal C' := by
      rw [ENNReal.ofReal_mul hC', mul_assoc, ← ENNReal.ofReal_coe_nnreal,
        Real.coe_toNNReal _ (by unfold gaugeNorm; exact hn.le), gaugeNorm,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hn).ne' ENNReal.ofReal_ne_top, mul_one]
    calc (∫⁻ ω, (cellEnvelope (I.Q F) (RealizedAccess.cell I o) (phaseSet I)
            (cellBox c D.supportRadius) (RealizedAccess.localU hPF hp hMoment hμ D I o c)
              (withPhases I π ω) : ℝ≥0∞) ∂I.Q F) * (I.β.toNNReal : ℝ≥0∞)⁻¹ +
          (∫⁻ ω, ((RealizedAccess.localV hPF hp hMoment hμ D I o c
            (withPhases I π ω)).toNNReal : ℝ≥0∞) ∂I.Q F) * ((gaugeNorm D I).toNNReal : ℝ≥0∞)⁻¹
        ≤ 2 ^ k * ENNReal.ofReal (C * I.β) * (I.β.toNNReal : ℝ≥0∞)⁻¹ +
          ENNReal.ofReal (C' * (I.n : ℝ) ^ D.gaugeExponent) *
            ((gaugeNorm D I).toNNReal : ℝ≥0∞)⁻¹ :=
          add_le_add (mul_le_mul_left hW _) (mul_le_mul_left hV' _)
      _ = ENNReal.ofReal (2 ^ k * C + C') := by
          rw [e1, e2, ← ENNReal.ofReal_add (by positivity) hC']
  have hfm : Measurable (fun ω => (RealizedAccess.objective hPF hp hMoment hμ D I o c
      (withPhases I π ω) : ℝ≥0∞)) :=
    (hmeas.comp (measurable_withPhases I π)).coe_nnreal_ennreal
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hint
  refine ⟨by simpa only [ENNReal.coe_toReal] using
    integrable_toReal_of_lintegral_ne_top hfm.aemeasurable hfin, ?_⟩
  have he := integral_toReal (μ := I.Q F) hfm.aemeasurable (ae_of_all _ fun _ => ENNReal.coe_lt_top)
  simp only [ENNReal.coe_toReal] at he
  rw [he]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hint

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
