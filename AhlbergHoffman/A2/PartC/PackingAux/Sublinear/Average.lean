/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.PackingAux.Sublinear.FiniteField
public import AhlbergHoffman.Strict.Calibration.BoxAverage
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Spatial averages of the finite packing records -/

@[expose] public noncomputable section

open Set SimpleGraph MeasureTheory ProbabilityTheory Filter Classical
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartC.Packing

theorem box_eq_vertexBox (n : ℕ) : box n = Strict.Calibration.vertexBox n := by
  simp only [box, Strict.Calibration.vertexBox, Finset.Icc_prod_def]

def atTranslate (f : Config → Field) (z : Vertex) (ω : Config) : State :=
  translate z (ω, f ω)

theorem measurable_atTranslate {f : Config → Field} (hf : Measurable f) (z : Vertex) :
    Measurable (atTranslate f z) :=
  (continuous_translate z).measurable.comp (measurable_id.prodMk hf)

theorem translate_atTranslate (f : Config → Field) (z u : Vertex) (ω : Config) :
    translate u (atTranslate f z ω) = atTranslate f (z + u) ω := by
  rw [atTranslate, ← translate_add, add_comm u z]
  rfl

def average (P : Measure Config) (f : Config → Field) (N : ℕ) : Measure State :=
  ((box N).card : ℝ≥0∞)⁻¹ • ∑ z ∈ box N, P.map (atTranslate f z)

theorem average_apply (P : Measure Config) {f : Config → Field} (hf : Measurable f) (N : ℕ)
    {A : Set State} (hA : MeasurableSet A) :
    average P f N A = ((box N).card : ℝ≥0∞)⁻¹ *
      ∑ z ∈ box N, P (atTranslate f z ⁻¹' A) := by
  rw [average, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
  congr 1
  exact Finset.sum_congr rfl fun z _ => Measure.map_apply (measurable_atTranslate hf z) hA

theorem box_card_ne_zero (N : ℕ) : (box N).card ≠ 0 := by
  rw [card_box]
  positivity

theorem average_probability (P : Measure Config) [IsProbabilityMeasure P]
    {f : Config → Field} (hf : Measurable f) (N : ℕ) :
    IsProbabilityMeasure (average P f N) := by
  constructor
  rw [average_apply P hf N MeasurableSet.univ]
  simp only [preimage_univ, measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast box_card_ne_zero N) (ENNReal.natCast_ne_top _)

def averagePM (P : Measure Config) [IsProbabilityMeasure P]
    {f : Config → Field} (hf : Measurable f) (N : ℕ) : ProbabilityMeasure State :=
  ⟨average P f N, average_probability P hf N⟩

theorem map_fst_average {P : Measure Config} [IsProbabilityMeasure P]
    (hinv : IsTranslationInvariant P) {f : Config → Field} (hf : Measurable f) (N : ℕ) :
    (average P f N).map Prod.fst = P := by
  ext A hA
  rw [Measure.map_apply measurable_fst hA, average_apply P hf N (measurable_fst hA)]
  have he z : atTranslate f z ⁻¹' (Prod.fst ⁻¹' A) = R418.envAct z ⁻¹' A := rfl
  simp_rw [he, (hinv.measurePreserving_shift _).measure_preimage hA.nullMeasurableSet]
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast box_card_ne_zero N) (ENNReal.natCast_ne_top _), one_mul]

theorem average_shift_le (P : Measure Config) [IsProbabilityMeasure P]
    {f : Config → Field} (hf : Measurable f) (N : ℕ) (u : Vertex)
    {A : Set State} (hA : MeasurableSet A) :
    average P f N (translate u ⁻¹' A) ≤ average P f N A +
      Strict.Calibration.boxTranslationError N (Strict.Calibration.translationRadius u) := by
  rw [average_apply P hf N ((continuous_translate u).measurable hA), average_apply P hf N hA,
    Strict.Calibration.boxTranslationError, ← box_eq_vertexBox, ← mul_add]
  apply mul_le_mul' le_rfl
  have he z : atTranslate f z ⁻¹' (translate u ⁻¹' A) = atTranslate f (z + u) ⁻¹' A := by
    ext ω
    simp only [mem_preimage, translate_atTranslate]
  simp_rw [he, box_eq_vertexBox]
  exact Strict.Calibration.sum_translate_le (fun z => P (atTranslate f z ⁻¹' A))
    (fun _ => prob_le_one) N u

theorem average_eq_one (P : Measure Config) [IsProbabilityMeasure P]
    {f : Config → Field} (hf : Measurable f) (N : ℕ) {A : Set State}
    (hA : MeasurableSet A) (ha : ∀ z ∈ box N, ∀ ω, atTranslate f z ω ∈ A) :
    average P f N A = 1 := by
  rw [average_apply P hf N hA]
  have he z (hz : z ∈ box N) : P (atTranslate f z ⁻¹' A) = 1 := by
    have he' : atTranslate f z ⁻¹' A = univ := by
      ext ω
      exact iff_true_intro (ha z hz ω)
    rw [he', measure_univ]
  rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast box_card_ne_zero N) (ENNReal.natCast_ne_top _)

theorem tight_of_fixed_marginal {P : Measure Config} [IsProbabilityMeasure P]
    (μ : ℕ → ProbabilityMeasure State) (hm : ∀ n, (μ n : Measure State).map Prod.fst = P) :
    IsTightMeasureSet (range fun n => (μ n : Measure State)) := by
  apply IsTightMeasureSet.prodMk
  · apply (isTightMeasureSet_singleton (μ := P)).subset
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact mem_singleton_iff.2 (hm n)
  · exact IsTightMeasureSet.of_compactSpace

theorem measure_real_sum (P : Measure Config) [IsProbabilityMeasure P]
    (S : Finset Vertex) (E : Vertex → Set Config) (hE : ∀ z, MeasurableSet (E z)) :
    ∑ z ∈ S, (P (E z)).toReal = ∫ ω, ((S.filter fun z => ω ∈ E z).card : ℝ) ∂P := by
  have hi z : Integrable ((E z).indicator (fun _ : Config => (1 : ℝ))) P :=
    (integrable_const 1).indicator (hE z)
  calc
    _ = ∑ z ∈ S, ∫ ω, (E z).indicator (fun _ : Config => (1 : ℝ)) ω ∂P := by
      apply Finset.sum_congr rfl
      intro z _
      exact (integral_indicator_one (hE z)).symm
    _ = ∫ ω, ∑ z ∈ S, (E z).indicator (fun _ : Config => (1 : ℝ)) ω ∂P :=
      (integral_finsetSum S fun z _ => hi z).symm
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun ω => by
        simp only [Set.indicator_apply, Finset.sum_boole]

theorem integrable_count (P : Measure Config) [IsProbabilityMeasure P]
    (S : Finset Vertex) (E : Vertex → Set Config) (hE : ∀ z, MeasurableSet (E z)) :
    Integrable (fun ω => ((S.filter fun z => ω ∈ E z).card : ℝ)) P := by
  have hi z : Integrable ((E z).indicator (fun _ : Config => (1 : ℝ))) P :=
    (integrable_const 1).indicator (hE z)
  apply (integrable_finsetSum S fun z _ => hi z).congr
  exact ae_of_all _ fun ω => by simp only [Set.indicator_apply, Finset.sum_boole]

theorem average_real_apply (P : Measure Config) [IsProbabilityMeasure P]
    {f : Config → Field} (hf : Measurable f) (N : ℕ) {A : Set State}
    (hA : MeasurableSet A) :
    (average P f N A).toReal = ((box N).card : ℝ)⁻¹ *
      ∫ ω, (((box N).filter fun z => atTranslate f z ω ∈ A).card : ℝ) ∂P := by
  rw [average_apply P hf N hA, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),
    measure_real_sum P _ _ (fun z => (measurable_atTranslate hf z) hA)]
  simp only [mem_preimage]

end AhlbergHoffman.A2.PartC.Packing
