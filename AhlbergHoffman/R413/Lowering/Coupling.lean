/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Lowering.ChiSquare
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The lowering coupling and the binomial saving

For a finite index set `T`, configurations `y : T → ℝ≥0` with law `∏ F` and independent coins and
replacement values `z : T → Bool × ℝ≥0` with law `∏ auxLaw`, the lowered configuration is
`lowerAll y z e = lower (y e, z e)`.

* `map_lowerAll`: the law of the lowered configuration is `∏ F.withDensity Lden`;
* `measure_coins_lt_le` (the binomial saving): for `H ⊆ T`, the probability that fewer than `x`
  coins of `H` are `true` is at most `exp(x - ε (1 - e^{-1}) |H|)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal unitInterval

namespace AhlbergHoffman.R413

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F] {bHi aLo : ℝ≥0} (ε : I)
variable {T : Type*} [Fintype T]

/-- The lowering of a whole configuration. -/
noncomputable def lowerAll (bHi aLo : ℝ≥0) (p : (T → ℝ≥0) × (T → Bool × ℝ≥0)) : T → ℝ≥0 :=
  fun e => lower bHi aLo (p.1 e, p.2 e)

omit [Fintype T] in
theorem measurable_lowerAll : Measurable (lowerAll (T := T) bHi aLo) := by
  rw [measurable_pi_iff]
  intro e
  exact (measurable_lower bHi aLo).comp
    (((measurable_pi_apply e).comp measurable_fst).prodMk
      ((measurable_pi_apply e).comp measurable_snd))

/-- **The law of the lowered configuration.** -/
theorem map_lowerAll (hab : aLo < bHi) (hL : F (Iic aLo) ≠ 0) :
    ((Measure.pi fun _ : T => F).prod (Measure.pi fun _ : T => auxLaw F aLo ε)).map
        (lowerAll bHi aLo) = Measure.pi fun _ : T => F.withDensity (Lden F bHi aLo ε) := by
  have : IsProbabilityMeasure (Flo F aLo) := by unfold Flo; exact cond_isProbabilityMeasure hL
  have : IsProbabilityMeasure (auxLaw F aLo ε) := by unfold auxLaw; infer_instance
  have hmp := measurePreserving_arrowProdEquivProdArrow ℝ≥0 (Bool × ℝ≥0) T (fun _ => F)
    (fun _ => auxLaw F aLo ε)
  rw [← hmp.map_eq, Measure.map_map measurable_lowerAll hmp.measurable]
  have e : lowerAll bHi aLo ∘ MeasurableEquiv.arrowProdEquivProdArrow ℝ≥0 (Bool × ℝ≥0) T =
      fun ω t => lower bHi aLo (ω t) := by
    ext ω t
    rfl
  rw [e, Measure.pi_map_pi (fun _ => (measurable_lower bHi aLo).aemeasurable)]
  congr 1
  ext1 t
  exact map_lower ε hab hL

/-! ### The binomial saving -/

theorem lintegral_coin (hL : F (Iic aLo) ≠ 0) :
    ∫⁻ x, (if x.1 = true then ENNReal.ofReal (Real.exp (-1)) else 1) ∂(auxLaw F aLo ε) =
      ENNReal.ofReal (1 - (ε : ℝ) * (1 - Real.exp (-1))) := by
  have : IsProbabilityMeasure (Flo F aLo) := by unfold Flo; exact cond_isProbabilityMeasure hL
  have hg : Measurable fun β : Bool => if β = true then ENNReal.ofReal (Real.exp (-1)) else 1 :=
    measurable_of_countable _
  rw [auxLaw, ← lintegral_map (f := fun β : Bool => if β = true then
    ENNReal.ofReal (Real.exp (-1)) else 1) hg measurable_fst, Measure.map_fst_prod, measure_univ,
    one_smul, bernoulliMeasure_def, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  have hε0 : (0 : ℝ) ≤ ε := unitInterval.nonneg ε
  have hε1 : (ε : ℝ) ≤ 1 := unitInterval.le_one ε
  have he : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  rw [ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
  rw [show ((unitInterval.toNNReal ε : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ε from
      (ENNReal.ofReal_coe_nnreal (p := unitInterval.toNNReal ε)).symm,
    show ((unitInterval.toNNReal (σ ε) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 - ε) by
      rw [← unitInterval.coe_symm_eq]
      exact (ENNReal.ofReal_coe_nnreal (p := unitInterval.toNNReal (σ ε))).symm]
  rw [← ENNReal.ofReal_mul hε0, mul_one, ← ENNReal.ofReal_add (by positivity) (by linarith)]
  congr 1
  ring

/-- **The binomial saving**: few successes among `|H|` independent coins are unlikely. -/
theorem measure_coins_lt_le (hL : F (Iic aLo) ≠ 0) (H : Finset T) (x : ℝ) :
    (Measure.pi fun _ : T => auxLaw F aLo ε)
        {z | ((H.filter fun e => (z e).1 = true).card : ℝ) < x} ≤
      ENNReal.ofReal (Real.exp (x - ε * (1 - Real.exp (-1)) * H.card)) := by
  classical
  have : IsProbabilityMeasure (Flo F aLo) := by unfold Flo; exact cond_isProbabilityMeasure hL
  have : IsProbabilityMeasure (auxLaw F aLo ε) := by unfold auxLaw; infer_instance
  set g : Bool × ℝ≥0 → ℝ≥0∞ := fun p => if p.1 = true then ENNReal.ofReal (Real.exp (-1)) else 1
    with hg
  have hgm : Measurable g := (measurable_of_countable fun β : Bool =>
    if β = true then ENNReal.ofReal (Real.exp (-1)) else 1).comp measurable_fst
  set G : (T → Bool × ℝ≥0) → ℝ≥0∞ := fun z => ∏ e ∈ H, g (z e) with hG
  have hGm : Measurable G := Finset.measurable_prod _ fun e _ => hgm.comp (measurable_pi_apply e)
  -- `G` is `exp(-count)`
  have hGval : ∀ z : T → Bool × ℝ≥0, G z =
      ENNReal.ofReal (Real.exp (-((H.filter fun e => (z e).1 = true).card : ℝ))) := by
    intro z
    rw [hG]
    simp only [hg]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 2
    ring
  have hsub : {z : T → Bool × ℝ≥0 | ((H.filter fun e => (z e).1 = true).card : ℝ) < x} ⊆
      {z | ENNReal.ofReal (Real.exp (-x)) ≤ G z} := by
    intro z hz
    simp only [mem_ofPred_eq] at hz ⊢
    rw [hGval]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
  have hpos : ENNReal.ofReal (Real.exp (-x)) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact Real.exp_pos _
  calc (Measure.pi fun _ : T => auxLaw F aLo ε)
        {z | ((H.filter fun e => (z e).1 = true).card : ℝ) < x}
      ≤ (Measure.pi fun _ : T => auxLaw F aLo ε) {z | ENNReal.ofReal (Real.exp (-x)) ≤ G z} :=
        measure_mono hsub
    _ ≤ (∫⁻ z, G z ∂(Measure.pi fun _ : T => auxLaw F aLo ε)) / ENNReal.ofReal (Real.exp (-x)) :=
        meas_ge_le_lintegral_div hGm.aemeasurable hpos ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (1 - (ε : ℝ) * (1 - Real.exp (-1))) ^ H.card /
          ENNReal.ofReal (Real.exp (-x)) := by
        rw [hG, lintegral_pi_prod (auxLaw F aLo ε) (fun _ => g) (fun _ => hgm) H,
          Finset.prod_const, lintegral_coin ε hL]
    _ ≤ ENNReal.ofReal (Real.exp (x - ε * (1 - Real.exp (-1)) * H.card)) := by
        have hε0 : (0 : ℝ) ≤ ε := unitInterval.nonneg ε
        have hε1 : (ε : ℝ) ≤ 1 := unitInterval.le_one ε
        have he : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
        have hb0 : 0 ≤ 1 - (ε : ℝ) * (1 - Real.exp (-1)) := by nlinarith [Real.exp_pos (-1)]
        rw [← ENNReal.ofReal_pow hb0, ← ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
        have h1 : 1 - (ε : ℝ) * (1 - Real.exp (-1)) ≤ Real.exp (-(ε * (1 - Real.exp (-1)))) := by
          have := Real.add_one_le_exp (-(ε * (1 - Real.exp (-1))))
          linarith
        calc (1 - (ε : ℝ) * (1 - Real.exp (-1))) ^ H.card
            ≤ Real.exp (-(ε * (1 - Real.exp (-1)))) ^ H.card := pow_le_pow_left₀ hb0 h1 _
          _ = Real.exp (x - ε * (1 - Real.exp (-1)) * H.card + -x) := by
              rw [← Real.exp_nat_mul]; congr 1; ring

end AhlbergHoffman.R413
