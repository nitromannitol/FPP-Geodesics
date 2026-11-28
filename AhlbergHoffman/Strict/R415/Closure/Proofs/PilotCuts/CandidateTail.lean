/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.Candidates
public import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic

/-! # The power tail of a candidate maximum

`P(t < max_{T} min_i U_{T i}) ≤ |T| (A/t)^m` when the candidates of every tuple of `T` are
independent, integrable, nonnegative and have mean at most `A`. The proof is a union bound over the
tuples, the product of the `m` candidate tails (independence), and Markov's inequality for each
candidate.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCuts

/-- Markov's inequality in the form used for one candidate. -/
theorem measure_lt_le_div {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] (X : Ω → ℝ≥0) (hint : Integrable (fun ω => (X ω : ℝ)) Q)
    {A t : ℝ} (hA : 0 ≤ A) (ht : 0 < t) (hmean : ∫ ω, (X ω : ℝ) ∂Q ≤ A) :
    Q {ω | t < (X ω : ℝ)} ≤ ENNReal.ofReal (A / t) := by
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := Q)
    (Filter.Eventually.of_forall fun ω => (X ω).2) hint t
  have hsub : {ω | t < (X ω : ℝ)} ⊆ {ω | t ≤ (X ω : ℝ)} :=
    fun ω (hω : t < (X ω : ℝ)) => (le_of_lt hω : t ≤ (X ω : ℝ))
  rw [measureReal_def] at hmk
  have hmk' : t * (Q {ω | t ≤ (X ω : ℝ)}).toReal ≤ ∫ ω, (X ω : ℝ) ∂Q := hmk
  refine (measure_mono hsub).trans ?_
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (div_nonneg hA ht.le),
    le_div_iff₀ ht]
  linarith [hmk', hmean]

/-- **The power tail of a candidate maximum.** -/
theorem candidateMaximum_tail {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] {J : ℕ} (m : ℕ+) (U : Fin J → Ω → ℝ≥0)
    (T : Finset (Fin (m : ℕ) → Fin J)) (hind : ∀ tup ∈ T, iIndepFun (fun i => U (tup i)) Q)
    {A t : ℝ} (hA : 0 ≤ A) (ht : 0 < t)
    (hint : ∀ j, Integrable (fun ω => (U j ω : ℝ)) Q) (hmean : ∀ j, ∫ ω, (U j ω : ℝ) ∂Q ≤ A) :
    Q {ω | t < (P4.candidateMaximum m U T ω : ℝ)} ≤
      ENNReal.ofReal ((T.card : ℝ) * (A / t) ^ (m : ℕ)) := by
  classical
  have hsub : {ω | t < (P4.candidateMaximum m U T ω : ℝ)} ⊆
      ⋃ tup ∈ T, ⋂ i ∈ (Finset.univ : Finset (Fin (m : ℕ))),
        (fun ω => U (tup i) ω) ⁻¹' {x : ℝ≥0 | t < (x : ℝ)} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω
    have ht' : t.toNNReal < P4.candidateMaximum m U T ω := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ht.le]
      exact hω
    unfold P4.candidateMaximum at ht'
    obtain ⟨tup, htup, hlt⟩ := Finset.lt_sup_iff.mp ht'
    refine mem_iUnion₂.mpr ⟨tup, htup, mem_iInter₂.mpr fun i _ => ?_⟩
    unfold P4.candidateMinimum at hlt
    have hi := (Finset.lt_inf'_iff _).mp hlt i (Finset.mem_univ i)
    simp only [mem_preimage, mem_ofPred_eq]
    rw [← Real.coe_toNNReal _ ht.le]
    exact_mod_cast hi
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le T _).trans ?_)
  have hone : ∀ tup ∈ T, Q (⋂ i ∈ (Finset.univ : Finset (Fin (m : ℕ))),
      (fun ω => U (tup i) ω) ⁻¹' {x : ℝ≥0 | t < (x : ℝ)}) ≤
        ENNReal.ofReal ((A / t) ^ (m : ℕ)) := by
    intro tup htup
    rw [(hind tup htup).measure_inter_preimage_eq_mul _ fun i _ =>
      measurableSet_lt measurable_const measurable_coe_nnreal_real]
    calc ∏ i ∈ (Finset.univ : Finset (Fin (m : ℕ))),
          Q ((fun ω => U (tup i) ω) ⁻¹' {x : ℝ≥0 | t < (x : ℝ)})
        ≤ ∏ _i ∈ (Finset.univ : Finset (Fin (m : ℕ))), ENNReal.ofReal (A / t) :=
          Finset.prod_le_prod fun i _ =>
            measure_lt_le_div Q (U (tup i)) (hint _) hA ht (hmean _)
      _ = ENNReal.ofReal ((A / t) ^ (m : ℕ)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ENNReal.ofReal_pow (div_nonneg hA ht.le)]
  calc ∑ tup ∈ T, Q (⋂ i ∈ (Finset.univ : Finset (Fin (m : ℕ))),
        (fun ω => U (tup i) ω) ⁻¹' {x : ℝ≥0 | t < (x : ℝ)})
      ≤ ∑ _tup ∈ T, ENNReal.ofReal ((A / t) ^ (m : ℕ)) := Finset.sum_le_sum hone
    _ = ENNReal.ofReal ((T.card : ℝ) * (A / t) ^ (m : ℕ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]

/-- The same tail for candidates read at the image of a map `g` (here the phase assignment), in
the form of `markError ∘ withPhases`. -/
theorem candidateMaximum_comp_tail {Ω Ω' : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] {J : ℕ} (m : ℕ+) (V : Fin J → Ω' → ℝ≥0) (g : Ω → Ω')
    (T : Finset (Fin (m : ℕ) → Fin J))
    (hind : ∀ tup ∈ T, iIndepFun (fun i ω => V (tup i) (g ω)) Q)
    {A t : ℝ} (hA : 0 ≤ A) (ht : 0 < t)
    (hint : ∀ j, Integrable (fun ω => (V j (g ω) : ℝ)) Q)
    (hmean : ∀ j, ∫ ω, (V j (g ω) : ℝ) ∂Q ≤ A) :
    Q {ω | t < (P4.candidateMaximum m V T (g ω) : ℝ)} ≤
      ENNReal.ofReal ((T.card : ℝ) * (A / t) ^ (m : ℕ)) :=
  candidateMaximum_tail Q m (fun j ω => V j (g ω)) T hind hA ht hint hmean

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCuts
