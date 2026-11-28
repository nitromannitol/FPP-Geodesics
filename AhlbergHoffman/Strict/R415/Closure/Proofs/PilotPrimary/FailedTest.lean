/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Improvement.Side

/-! # Failed transition tests

 `C_i^± β` is the sum of the 62 transition links and the remainder
(`transitionRest`). If `|C_i^±| > Kδ`, then either `C_i^±` is very negative (Markov on its negative
part, mean `≤ CL`, with `Kδ ≥ 4 CL/δ`), or some link exceeds `K_link β` (62 tails of probability
`δ/248`), or the remainder exceeds `(4 CR/δ) β` (Markov, mean `≤ CR β`), since
`Kδ ≥ 62 K_link + 4 CR/δ`. Three events of probability `δ/4`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary

open Integrator Recipes Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- `C_i^± β` is the sum of its 62 links and its remainder. -/
theorem transition_mul_beta {S : Schedule μ} (I : Run P p S) (o side : Fin 2) (i : ℤ)
    (ω : I.Ω) :
    transition hPF hp hMoment hμ I o side i ω * I.β =
      (∑ t : Fin 62, transitionLink hPF hp hMoment hμ I o side i
        (transitionStart side i + 1 + (t : ℕ)) ω) +
        transitionRest hPF hp hMoment hμ I o side i ω := by
  simp only [transitionRest]
  ring

/-- **Failed transition tests.** `P(|C_i^±| > Kδ) ≤ δ`. -/
theorem failedTest_le {S : Schedule μ} (I : Run P p S) (o side : Fin 2) (i : ℤ) {CX CR CL : ℝ}
    (hCX : 0 < CX) (hδ : 0 < I.plan.δ)
    (htail : ∀ t : Fin 62, I.Q F {ω | linkCap I CX * I.β <
      transitionLink hPF hp hMoment hμ I o side i (transitionStart side i + 1 + (t : ℕ)) ω} ≤
      ENNReal.ofReal (I.plan.δ / 248))
    (hrest : Integrable (transitionRest hPF hp hMoment hμ I o side i) (I.Q F) ∧
      (∫ ω, |transitionRest hPF hp hMoment hμ I o side i ω| ∂I.Q F) ≤ CR * I.β)
    (hlower : Integrable (fun ω => max (-transition hPF hp hMoment hμ I o side i ω) 0) (I.Q F) ∧
      (∫ ω, max (-transition hPF hp hMoment hμ I o side i ω) 0 ∂I.Q F) ≤ CL)
    (hCR : 0 < CR) (hCL : 0 < CL)
    (hcap : 62 * linkCap I CX + 4 * CR / I.plan.δ ≤ I.plan.Kδ)
    (hcapL : 4 * CL / I.plan.δ ≤ I.plan.Kδ) :
    I.Q F {ω | |transition hPF hp hMoment hμ I o side i ω| ≤ I.plan.Kδ}ᶜ ≤
      ENNReal.ofReal I.plan.δ := by
  have hβ := I.β_pos
  set K₁ : ℝ := linkCap I CX with hK₁
  set K₂ : ℝ := 4 * CR / I.plan.δ with hK₂
  have hK₁pos : 0 < K₁ := by
    rw [hK₁]
    unfold linkCap
    positivity
  have hK₂pos : 0 < K₂ := by positivity
  have hKpos : 0 < I.plan.Kδ := lt_of_lt_of_le (by positivity) hcapL
  set A : Set I.Ω := ⋃ t : Fin 62, {ω | K₁ * I.β <
    transitionLink hPF hp hMoment hμ I o side i (transitionStart side i + 1 + (t : ℕ)) ω}
    with hAdef
  set B : Set I.Ω := {ω | K₂ * I.β ≤ |transitionRest hPF hp hMoment hμ I o side i ω|}
    with hBdef
  set C : Set I.Ω := {ω | I.plan.Kδ ≤ max (-(transition hPF hp hMoment hμ I o side i ω)) 0}
    with hCdef
  have hsub : {ω | |transition hPF hp hMoment hμ I o side i ω| ≤ I.plan.Kδ}ᶜ ⊆ A ∪ B ∪ C := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
    by_cases hpos : 0 ≤ transition hPF hp hMoment hμ I o side i ω
    · rw [abs_of_nonneg hpos] at hω
      by_contra hn
      simp only [hAdef, hBdef, hCdef, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or,
        not_exists, not_lt, not_le] at hn
      have hlinks : (∑ t : Fin 62, transitionLink hPF hp hMoment hμ I o side i
          (transitionStart side i + 1 + (t : ℕ)) ω) ≤ 62 * (K₁ * I.β) := by
        calc
          _ ≤ ∑ _t : Fin 62, K₁ * I.β := Finset.sum_le_sum fun t _ => hn.1.1 t
          _ = _ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            norm_num
      have hrest' := (le_abs_self (transitionRest hPF hp hMoment hμ I o side i ω)).trans
        hn.1.2.le
      have htot := transition_mul_beta hPF hp hMoment hμ I o side i ω
      have hle : transition hPF hp hMoment hμ I o side i ω * I.β ≤ I.plan.Kδ * I.β := by
        rw [htot]
        nlinarith [hcap]
      have := (mul_le_mul_iff_of_pos_right hβ).mp hle
      linarith
    · right
      simp only [hCdef, Set.mem_ofPred_eq]
      rw [abs_of_neg (lt_of_not_ge hpos)] at hω
      exact le_trans hω.le (le_max_left _ _)
  have hA : I.Q F A ≤ ENNReal.ofReal (I.plan.δ / 4) := by
    calc
      I.Q F A ≤ ∑ t : Fin 62, I.Q F {ω | K₁ * I.β <
          transitionLink hPF hp hMoment hμ I o side i (transitionStart side i + 1 + (t : ℕ)) ω} :=
        measure_iUnion_fintype_le _ _
      _ ≤ ∑ _t : Fin 62, ENNReal.ofReal (I.plan.δ / 248) :=
        Finset.sum_le_sum fun t _ => htail t
      _ = ENNReal.ofReal (62 * (I.plan.δ / 248)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      _ = ENNReal.ofReal (I.plan.δ / 4) := by
        congr 1
        ring
  have hB : I.Q F B ≤ ENNReal.ofReal (I.plan.δ / 4) := by
    obtain ⟨hRi, hRm⟩ := hrest
    have hm := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall
      (fun ω => abs_nonneg (transitionRest hPF hp hMoment hμ I o side i ω))) hRi.abs (K₂ * I.β)
    have hreal : (I.Q F B).toReal ≤ I.plan.δ / 4 := by
      have hpos : 0 < K₂ * I.β := mul_pos hK₂pos hβ
      have h1 : (I.Q F B).toReal ≤ (CR * I.β) / (K₂ * I.β) := by
        rw [le_div_iff₀ hpos, mul_comm]
        exact hm.trans hRm
      refine h1.trans (le_of_eq ?_)
      rw [hK₂]
      field_simp
    rw [← ENNReal.ofReal_toReal (measure_ne_top (I.Q F) B)]
    exact ENNReal.ofReal_le_ofReal hreal
  have hC : I.Q F C ≤ ENNReal.ofReal (I.plan.δ / 4) := by
    obtain ⟨hNi, hNm⟩ := hlower
    have hm := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall
      (fun ω => le_max_right (-(transition hPF hp hMoment hμ I o side i ω)) 0)) hNi I.plan.Kδ
    have hreal : (I.Q F C).toReal ≤ I.plan.δ / 4 := by
      have h1 : (I.Q F C).toReal ≤ CL / I.plan.Kδ := by
        rw [le_div_iff₀ hKpos, mul_comm]
        exact hm.trans hNm
      refine h1.trans ?_
      rw [div_le_iff₀ hKpos]
      have := hcapL
      rw [div_le_iff₀ hδ] at this
      nlinarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top (I.Q F) C)]
    exact ENNReal.ofReal_le_ofReal hreal
  calc
    _ ≤ I.Q F (A ∪ B ∪ C) := measure_mono hsub
    _ ≤ I.Q F A + I.Q F B + I.Q F C := by
      refine (measure_union_le _ _).trans ?_
      gcongr
      exact measure_union_le _ _
    _ ≤ ENNReal.ofReal (I.plan.δ / 4) + ENNReal.ofReal (I.plan.δ / 4) +
        ENNReal.ofReal (I.plan.δ / 4) := by gcongr
    _ ≤ ENNReal.ofReal I.plan.δ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      linarith

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary
