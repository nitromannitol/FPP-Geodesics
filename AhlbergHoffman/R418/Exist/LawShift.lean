/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Exist.Law

/-!
# The existence proposition: stationarity, arrows and means at a fixed level

* `lawN_preimage_shiftX_le`: a lattice shift moves the uniform parameter interval by `ρ(z)`, so
  the averaged laws are invariant up to `|ρ(z)| / (n + 1)` in total variation;
* `lawN_arrow_gt_le`: the arrow at `x` is missing with probability at most `|ρ(x)| / (n + 1)`;
* `integral_lawN_b`: `E b(0, z) = (n + 1)⁻¹ ∫₀ⁿ⁺¹ (f(t) - f(t - ρ(z))) dt` (stationarity of the
  metric and Fubini);
* `lintegral_lawN_b_le`: the cocycle coordinates are dominated in law by `T(0, z)`, uniformly in
  `n` (uniform integrability).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.R418.Exist

variable {ρ : Plane →L[ℝ] ℝ} {P : Measure Config} {F : Measure ℝ≥0}

theorem volume_Ioc_diff_le (L r : ℝ) :
    volume (Ioc (-r) (L - r) \ Ioc 0 L) ≤ ENNReal.ofReal |r| := by
  rcases le_total 0 r with hr | hr
  · calc volume (Ioc (-r) (L - r) \ Ioc 0 L) ≤ volume (Ioc (-r) 0) := by
          refine measure_mono fun x hx => ?_
          obtain ⟨⟨h1, h2⟩, h3⟩ := hx
          refine ⟨h1, ?_⟩
          by_contra h
          exact h3 ⟨lt_of_not_ge h, by linarith⟩
      _ = ENNReal.ofReal |r| := by rw [Real.volume_Ioc, abs_of_nonneg hr, zero_sub, neg_neg]
  · calc volume (Ioc (-r) (L - r) \ Ioc 0 L) ≤ volume (Ioc L (L - r)) := by
          refine measure_mono fun x hx => ?_
          obtain ⟨⟨h1, h2⟩, h3⟩ := hx
          refine ⟨?_, h2⟩
          by_contra h
          exact h3 ⟨by linarith, le_of_not_gt h⟩
      _ = ENNReal.ofReal |r| := by rw [Real.volume_Ioc, abs_of_nonpos hr]; ring_nf

/-- **Approximate stationarity of the averaged laws.** -/
theorem lawN_preimage_shiftX_le [IsProbabilityMeasure P] [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F) (n : ℕ) (z : ℤ × ℤ) {A : Set Xsp} (hA : MeasurableSet A) :
    lawN ρ P n (shiftX z ⁻¹' A) ≤
      lawN ρ P n A + ENNReal.ofReal |ρ (toPlane z)| / ENNReal.ofReal (n + 1) := by
  set r := ρ (toPlane z) with hr
  set L : ℝ := n + 1 with hL
  set S : Set (ℝ × Config) := {p | Ξ ρ p.1 p.2 ∈ A} with hSdef
  have hS : MeasurableSet S := measurable_Ξ hA
  set G : ℝ → ℝ≥0∞ := fun s => P (Prod.mk s ⁻¹' S) with hG
  have hG1 : ∀ s, G s ≤ 1 := fun s => prob_le_one
  have h1 : lawN ρ P n A = ∫⁻ t, G t ∂(unif L) := by
    rw [lawN_apply hA, Measure.prod_apply hS]
  have hA' : MeasurableSet (shiftX z ⁻¹' A) := (continuous_shiftX z).measurable hA
  have h2 : lawN ρ P n (shiftX z ⁻¹' A) = ∫⁻ t, G (t - r) ∂(unif L) := by
    rw [lawN_apply hA', Measure.prod_apply (s := {p : ℝ × Config | Ξ ρ p.1 p.2 ∈ shiftX z ⁻¹' A})
      (measurable_Ξ hA')]
    refine lintegral_congr fun t => ?_
    have e : Prod.mk t ⁻¹' {p : ℝ × Config | Ξ ρ p.1 p.2 ∈ shiftX z ⁻¹' A} =
        envAct z ⁻¹' (Prod.mk (t - r) ⁻¹' S) := by
      ext ω
      simp only [mem_preimage, mem_ofPred_eq, hSdef, shiftX_Ξ]
      exact Iff.rfl
    rw [e, (Shape.measurePreserving_shift hP z).measure_preimage
      (measurable_prodMk_left hS).nullMeasurableSet]
  have h3 : ∫⁻ t, G (t - r) ∂(unif L) =
      (ENNReal.ofReal L)⁻¹ * ∫⁻ s in Ioc (-r) (L - r), G s := by
    rw [unif, lintegral_smul_measure, smul_eq_mul]
    congr 1
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
      ← lintegral_sub_right_eq_self (fun s => (Ioc (-r) (L - r)).indicator G s) r]
    refine lintegral_congr fun t => ?_
    simp only [Set.indicator_apply, mem_Ioc]
    have : (0 < t ∧ t ≤ L) ↔ (-r < t - r ∧ t - r ≤ L - r) := by
      constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
    simp only [this]
  have h4 : ∫⁻ t, G t ∂(unif L) = (ENNReal.ofReal L)⁻¹ * ∫⁻ s in Ioc 0 L, G s := by
    rw [unif, lintegral_smul_measure, smul_eq_mul]
  have h5 : ∫⁻ s in Ioc (-r) (L - r), G s ≤ (∫⁻ s in Ioc 0 L, G s) + ENNReal.ofReal |r| := by
    calc ∫⁻ s in Ioc (-r) (L - r), G s
        ≤ ∫⁻ s in Ioc 0 L ∪ (Ioc (-r) (L - r) \ Ioc 0 L), G s := by
          refine lintegral_mono_set fun x hx => ?_
          by_cases h : x ∈ Ioc 0 L
          · exact Or.inl h
          · exact Or.inr ⟨hx, h⟩
      _ ≤ (∫⁻ s in Ioc 0 L, G s) + ∫⁻ s in Ioc (-r) (L - r) \ Ioc 0 L, G s :=
          lintegral_union_le _ _ _
      _ ≤ (∫⁻ s in Ioc 0 L, G s) + ENNReal.ofReal |r| := by
          refine add_le_add le_rfl ?_
          calc ∫⁻ s in Ioc (-r) (L - r) \ Ioc 0 L, G s
              ≤ ∫⁻ _ in Ioc (-r) (L - r) \ Ioc 0 L, (1 : ℝ≥0∞) := lintegral_mono fun s => hG1 s
            _ = volume (Ioc (-r) (L - r) \ Ioc 0 L) := by rw [setLIntegral_const, one_mul]
            _ ≤ ENNReal.ofReal |r| := volume_Ioc_diff_le L r
  rw [h2, h3, h1, h4]
  calc (ENNReal.ofReal L)⁻¹ * ∫⁻ s in Ioc (-r) (L - r), G s
      ≤ (ENNReal.ofReal L)⁻¹ * ((∫⁻ s in Ioc 0 L, G s) + ENNReal.ofReal |r|) :=
        mul_le_mul_right h5 _
    _ = (ENNReal.ofReal L)⁻¹ * (∫⁻ s in Ioc 0 L, G s) + ENNReal.ofReal |r| / ENNReal.ofReal L := by
        rw [mul_add, ENNReal.div_eq_inv_mul]

/-- The arrow at `x` is missing with probability at most `|ρ(x)| / (n + 1)`. -/
theorem lawN_arrow_gt_le [IsProbabilityMeasure P] (n : ℕ) (x : ℤ × ℤ) :
    lawN ρ P n {ξ | (3 : ℝ) < ξ (aIdx x)} ≤
      ENNReal.ofReal |ρ (toPlane x)| / ENNReal.ofReal (n + 1) := by
  have hm : MeasurableSet {ξ : Xsp | (3 : ℝ) < ξ (aIdx x)} :=
    measurableSet_lt measurable_const (measurable_pi_apply _)
  rw [lawN_apply hm]
  have e : {p : ℝ × Config | Ξ ρ p.1 p.2 ∈ {ξ : Xsp | (3 : ℝ) < ξ (aIdx x)}} =
      Iic (ρ (toPlane x)) ×ˢ univ := by
    ext p
    simp only [mem_ofPred_eq, Ξ_aIdx, mem_prod, mem_Iic, mem_univ, and_true]
    rw [← arrowCode_eq_four_iff (ρ := ρ) p.1 p.2 x]
    have h4 := arrowCode_le (ρ := ρ) p.1 p.2 x
    constructor
    · intro h
      have : 3 < arrowCode (ρ := ρ) p.1 p.2 x := by exact_mod_cast h
      omega
    · intro h; rw [h]; norm_num
  rw [e, Measure.prod_prod, measure_univ, mul_one, unif, Measure.smul_apply,
    Measure.restrict_apply measurableSet_Iic, smul_eq_mul, ENNReal.div_eq_inv_mul]
  refine mul_le_mul_right ((measure_mono fun t ht => ?_).trans (Real.volume_Ioc.trans_le
    (by rw [sub_zero]))) _
  · exact ⟨ht.2.1, ht.1.trans (le_abs_self _)⟩

theorem integrable_passageTime_snd [IsProbabilityMeasure P] (hP : AssumptionA1 P) (L : ℝ)
    [IsProbabilityMeasure (unif L)] (x y : ℤ × ℤ) :
    Integrable (fun p : ℝ × Config => (passageTime p.2 x y : ℝ)) ((unif L).prod P) := by
  have h : Integrable (fun ω : Config => (passageTime ω x y : ℝ))
      (((unif L).prod P).map Prod.snd) := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
    exact integrable_passageTime_of_assumptionA1 hP x y
  exact h.comp_measurable measurable_snd

/-- **The mean of the cocycle at level `n`.** -/
theorem integral_lawN_b [IsProbabilityMeasure P] (hP : AssumptionA1 P) (hρ : ρ ≠ 0) (n : ℕ)
    (z : ℤ × ℤ) :
    ∫ ξ, ξ (bIdx 0 z) ∂(lawN ρ P n) = ((n : ℝ) + 1)⁻¹ *
      ∫ t in (0 : ℝ)..(n + 1), (meanHit P ρ t - meanHit P ρ (t - ρ (toPlane z))) := by
  rw [lawN, integral_map measurable_Ξ.aemeasurable
    (continuous_apply (bIdx 0 z)).measurable.aestronglyMeasurable]
  simp only [Ξ_bIdx]
  have hint : Integrable (fun p : ℝ × Config => hit ρ p.1 p.2 0 - hit ρ p.1 p.2 z)
      ((unif ((n : ℝ) + 1)).prod P) :=
    (integrable_passageTime_snd hP _ 0 z).mono' ((measurable_hit 0).sub (measurable_hit z)).aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact abs_hit_sub_le hρ p.1 p.2 0 z)
  rw [integral_prod _ hint]
  have hin : ∀ t, ∫ ω, (hit ρ t ω 0 - hit ρ t ω z) ∂P =
      meanHit P ρ t - meanHit P ρ (t - ρ (toPlane z)) := by
    intro t
    rw [integral_sub (integrable_hit hP hρ t 0) (integrable_hit hP hρ t z), integral_hit hP t z]
    rfl
  simp only [hin]
  rw [unif, integral_smul_measure, intervalIntegral.integral_of_le (by positivity),
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

/-- **Uniform integrability**: the cocycle coordinates are dominated in law by `T(0, z)`. -/
theorem lintegral_lawN_b_le [IsProbabilityMeasure P] (hρ : ρ ≠ 0) (n : ℕ) (z : ℤ × ℤ) (M : ℝ) :
    ∫⁻ ξ, ENNReal.ofReal (|ξ (bIdx 0 z)| - M) ∂(lawN ρ P n) ≤
      ∫⁻ ω, ENNReal.ofReal ((passageTime ω 0 z : ℝ) - M) ∂P := by
  have h0 : Measurable fun ξ : Xsp => ξ (bIdx 0 z) := measurable_pi_apply _
  have hg : Measurable fun ξ : Xsp => ENNReal.ofReal (|ξ (bIdx 0 z)| - M) := by fun_prop
  rw [lawN, lintegral_map hg measurable_Ξ]
  calc ∫⁻ p : ℝ × Config, ENNReal.ofReal (|Ξ ρ p.1 p.2 (bIdx 0 z)| - M) ∂((unif (n + 1)).prod P)
      ≤ ∫⁻ p : ℝ × Config, ENNReal.ofReal ((passageTime p.2 0 z : ℝ) - M)
          ∂((unif (n + 1)).prod P) :=
        lintegral_mono fun p => ENNReal.ofReal_le_ofReal (by
          have := abs_hit_sub_le hρ p.1 p.2 0 z
          simp only [Ξ_bIdx]
          linarith)
    _ = ∫⁻ ω, ENNReal.ofReal ((passageTime ω 0 z : ℝ) - M) ∂P := by
        rw [← lintegral_map (f := fun ω : Config => ENNReal.ofReal ((passageTime ω 0 z : ℝ) - M))
          (ENNReal.measurable_ofReal.comp ((Shape.measurable_passageTime_real 0 z).sub
            measurable_const)) measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]

end AhlbergHoffman.R418.Exist
