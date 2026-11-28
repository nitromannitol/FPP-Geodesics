/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Infra.Ergodic.IIDPermutationEquiv

/-!
# The product law of the shared triples

For usable thresholds the one-triple law `tripleFactor P b₀` is a probability measure, the infinite
product of it is a triple law, and every triple law equals this product.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

theorem isProbabilityMeasure_edgeLaw (P : Measure Config) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (edgeLaw P) :=
  by unfold edgeLaw; infer_instance

theorem edgeLaw_Ici_ne_zero {P : Measure Config} [IsProbabilityMeasure P] {a₀ b₀ : ℝ≥0}
    (hab : IsUsableThresholds (edgeLaw P) a₀ b₀) : edgeLaw P (Ici b₀) ≠ 0 := by
  have := isProbabilityMeasure_edgeLaw P
  have h : edgeLaw P (Ici b₀) = 1 - edgeLaw P (Iio b₀) := by
    rw [← Set.compl_Iio, prob_compl_eq_one_sub measurableSet_Iio]
  rw [h]
  have h2 := hab.2.2
  intro h0
  have : (1 : ℝ≥0∞) ≤ edgeLaw P (Iio b₀) := by
    have := tsub_eq_zero_iff_le.1 h0
    exact this
  have h3 : (1 / 64 : ℝ≥0∞) < 1 := by
    rw [one_div]; exact ENNReal.inv_lt_one.2 (by norm_num)
  exact absurd (this.trans_lt h2) (not_lt.2 h3.le)

theorem isProbabilityMeasure_tripleFactor {P : Measure Config} [IsProbabilityMeasure P]
    {a₀ b₀ : ℝ≥0} (hab : IsUsableThresholds (edgeLaw P) a₀ b₀) :
    IsProbabilityMeasure (tripleFactor P b₀) := by
  have := isProbabilityMeasure_edgeLaw P
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  have : IsProbabilityMeasure (ProbabilityTheory.cond (edgeLaw P) (Ici b₀)) :=
    ProbabilityTheory.cond_isProbabilityMeasure (edgeLaw_Ici_ne_zero hab)
  unfold tripleFactor
  infer_instance

theorem isTripleLaw_infinitePi {P : Measure Config} [IsProbabilityMeasure P]
    {a₀ b₀ : ℝ≥0} (hab : IsUsableThresholds (edgeLaw P) a₀ b₀) :
    IsTripleLaw P b₀ (Measure.infinitePi fun _ : Edge => tripleFactor P b₀) := by
  have := isProbabilityMeasure_tripleFactor hab
  refine ⟨ProbabilityTheory.iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id), fun e => ?_⟩
  exact (measurePreserving_eval_infinitePi (fun _ : Edge => tripleFactor P b₀) e).hasLaw

theorem eq_infinitePi_of_isTripleLaw {P : Measure Config} [IsProbabilityMeasure P]
    {a₀ b₀ : ℝ≥0} (hab : IsUsableThresholds (edgeLaw P) a₀ b₀)
    {Q : Measure TripleConfig} (hQ : IsTripleLaw P b₀ Q) :
    Q = Measure.infinitePi fun _ : Edge => tripleFactor P b₀ := by
  have := isProbabilityMeasure_tripleFactor hab
  have h := ProbabilityTheory.iIndepFun.hasLaw_infinitePi
    (X := fun (e : Edge) (ω : TripleConfig) => ω e)
    (μ := fun _ => tripleFactor P b₀) hQ.2 hQ.1 measurable_id.aemeasurable
  simpa using h.map_eq

theorem isProbabilityMeasure_of_isTripleLaw {P : Measure Config} [IsProbabilityMeasure P]
    {a₀ b₀ : ℝ≥0} (hab : IsUsableThresholds (edgeLaw P) a₀ b₀)
    {Q : Measure TripleConfig} (hQ : IsTripleLaw P b₀ Q) : IsProbabilityMeasure Q := by
  have := isProbabilityMeasure_tripleFactor hab
  rw [eq_infinitePi_of_isTripleLaw hab hQ]; infer_instance

theorem isProbabilityMeasure_tripleFactor_of_ne {P : Measure Config} [IsProbabilityMeasure P]
    {b₀ : ℝ≥0} (hb : edgeLaw P (Ici b₀) ≠ 0) :
    IsProbabilityMeasure (tripleFactor P b₀) := by
  have := isProbabilityMeasure_edgeLaw P
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  have : IsProbabilityMeasure (ProbabilityTheory.cond (edgeLaw P) (Ici b₀)) :=
    ProbabilityTheory.cond_isProbabilityMeasure hb
  unfold tripleFactor
  infer_instance

theorem tripleFactor_eq_zero {P : Measure Config} {b₀ : ℝ≥0}
    (hb : edgeLaw P (Ici b₀) = 0) : tripleFactor P b₀ = 0 := by
  unfold tripleFactor
  have : (edgeLaw P).restrict (Ici b₀) = 0 := Measure.restrict_eq_zero.2 hb
  simp [ProbabilityTheory.cond, this]

theorem isTripleLaw_eq_zero {P : Measure Config} {b₀ : ℝ≥0}
    (hb : edgeLaw P (Ici b₀) = 0) {Q : Measure TripleConfig} (hQ : IsTripleLaw P b₀ Q) :
    Q = 0 := by
  have h := (hQ.2 (hEdge 0)).map_eq
  rw [tripleFactor_eq_zero hb] at h
  have h2 : (Q.map fun ω : TripleConfig => ω (hEdge 0)) Set.univ = 0 := by rw [h]; rfl
  rw [Measure.map_apply (measurable_pi_apply _) MeasurableSet.univ] at h2
  exact Measure.measure_univ_eq_zero.1 (by simpa using h2)

theorem measurePreserving_tripleShift {P : Measure Config} [IsProbabilityMeasure P]
    {b₀ : ℝ≥0} {Q : Measure TripleConfig} (hQ : IsTripleLaw P b₀ Q) (v : ℤ × ℤ) :
    MeasurePreserving (tripleShift v) Q Q := by
  by_cases hb : edgeLaw P (Ici b₀) = 0
  · have h0 := isTripleLaw_eq_zero hb hQ
    subst h0
    refine ⟨?_, by simp⟩
    exact measurable_pi_iff.2 fun e => measurable_pi_apply _
  · have := isProbabilityMeasure_tripleFactor_of_ne hb
    have h := AhlbergHoffman.measurePreserving_compEquiv (β := ℝ≥0 × ℝ × ℝ≥0)
      hQ.1 hQ.2 (Bridge.edgeShift v)
    rw [AhlbergHoffman.coe_compEquiv] at h
    exact h

theorem measure_preimage_tripleShift {P : Measure Config} [IsProbabilityMeasure P]
    {b₀ : ℝ≥0} {Q : Measure TripleConfig} (hQ : IsTripleLaw P b₀ Q) (v : ℤ × ℤ)
    (s : Set TripleConfig) : Q (tripleShift v ⁻¹' s) = Q s := by
  by_cases hb : edgeLaw P (Ici b₀) = 0
  · simp [isTripleLaw_eq_zero hb hQ]
  · have := isProbabilityMeasure_tripleFactor_of_ne hb
    have h := AhlbergHoffman.measurePreserving_compEquiv (β := ℝ≥0 × ℝ × ℝ≥0)
      hQ.1 hQ.2 (Bridge.edgeShift v)
    have h2 := h.measure_preimage_equiv s
    rwa [AhlbergHoffman.coe_compEquiv] at h2

end AhlbergHoffman.Bigeo.Part2
