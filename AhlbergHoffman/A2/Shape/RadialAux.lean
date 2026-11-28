/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Shape.MomentsAux
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.StrongLaw

/-!
# Helpers for the radial limits

* `ae_tendsto_div_natCast_of_identDistrib'`: identically distributed integrable variables are
  `o(n)` almost surely (Borel–Cantelli with `∑_n P(|X| > a n) < ∞`);
* `exists_ae_tendsto_passageTime_div'`: Kingman's theorem for `T(0, n q)` along `θ_q`;
* `ae_comp_latticeShift_eq_of_tendsto`: the Kingman limit is almost surely invariant under every
  shift `θ_h`, because `|T(h, h + n q) - T(0, n q)| ≤ T(0, h) + T(n q, n q + h)` and the last term
  has the law of `T(0, h)`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

/-- A measurable map composed with a measure-preserving map has the same law. -/
theorem identDistrib_comp_of_measurePreserving {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → Ω} (hf : MeasurePreserving f μ μ) {X : Ω → ℝ} (hX : Measurable X) :
    IdentDistrib (X ∘ f) X μ μ :=
  ⟨(hX.comp hf.measurable).aemeasurable, hX.aemeasurable, by
    rw [← Measure.map_map hX hf.measurable, hf.map_eq]⟩

/-- **Identically distributed integrable variables are `o(n)` (helper).** Almost surely. -/
theorem ae_tendsto_div_natCast_of_identDistrib' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {Y : ℕ → Ω → ℝ} (hX : Integrable X μ)
    (hY : ∀ n, IdentDistrib (Y n) X μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => Y n ω / n) atTop (𝓝 0) := by
  have key : ∀ m : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, |Y n ω| * (m + 1) ≤ n := by
    intro m
    set s : ℕ → Set Ω := fun n => {ω | (n : ℝ) < |Y n ω| * (m + 1)} with hsdef
    have hmeas : ∀ n : ℕ, MeasurableSet {y : ℝ | (n : ℝ) < |y| * (m + 1)} := fun n =>
      measurableSet_lt measurable_const (continuous_abs.measurable.mul_const _)
    have hs : ∀ n, μ (s n) = μ {ω | |X ω| * (m + 1) ∈ Set.Ioi (n : ℝ)} := by
      intro n
      have h := (hY n).measure_mem_eq (hmeas n)
      exact h
    have hsum : ∑' n, μ (s n) ≠ ∞ := by
      simp_rw [hs]
      let _ : MeasureSpace Ω := ⟨μ⟩
      have : IsProbabilityMeasure (volume : Measure Ω) := inferInstanceAs (IsProbabilityMeasure μ)
      exact (tsum_prob_mem_Ioi_lt_top (X := fun ω => |X ω| * (m + 1)) (hX.abs.mul_const _)
        (fun ω => by positivity)).ne
    filter_upwards [ae_eventually_notMem hsum] with ω hω
    filter_upwards [hω] with n hn
    simpa only [hsdef, mem_ofPred_eq, not_lt] using hn
  filter_upwards [ae_all_iff.2 key] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hω m)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : (0 : ℝ) < n := by
    have : 1 ≤ n := le_of_max_le_right hn
    exact_mod_cast this
  have h := hN n (le_of_max_le_left hn)
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  rw [Real.dist_eq, sub_zero, abs_div, Nat.abs_cast, div_lt_iff₀ hn1]
  have h2 : |Y n ω| ≤ n * (1 / (m + 1)) := by
    rw [mul_one_div, le_div_iff₀ hm1]
    exact h
  calc |Y n ω| ≤ n * (1 / (m + 1)) := h2
    _ < n * ε := mul_lt_mul_of_pos_left hm hn1
    _ = ε * n := mul_comm _ _

variable {P : Measure Config}

/-- **Kingman's limit (helper).** Kingman's theorem along the direction `q`. -/
theorem exists_ae_tendsto_passageTime_div' [IsProbabilityMeasure P]
    (hinv : IsTranslationInvariant P) (hm : HasMomentTwoPlus P) (q : ℤ × ℤ) :
    ∃ g : Config → ℝ, Measurable g ∧ Integrable g P ∧ ∫ ω, g ω ∂P = timeConstant P q ∧
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (passageTime ω 0 (n • q) : ℝ) / n) atTop (𝓝 (g ω)) := by
  have hmp : MeasurePreserving (⇑(Shape.shift q)) P P := hinv.measurePreserving_shift q
  have hg : ∀ n : ℕ, Integrable (fun ω => (passageTime ω 0 (n • q) : ℝ)) P := fun n =>
    integrable_passageTime_of_moment' hm 0 (n • q)
  have hsub : ∀ n m : ℕ, ∀ᵐ ω ∂P, (passageTime ω 0 ((n + m) • q) : ℝ) ≤
      passageTime ω 0 (n • q) + passageTime ((⇑(Shape.shift q))^[n] ω) 0 (m • q) := fun n m =>
    ae_of_all _ fun ω => by
      rw [Shape.passageTime_iterate_shift, zero_add, add_comm (m • q), ← add_nsmul]
      exact_mod_cast Shape.passageTime_triangle ω 0 (n • q) ((n + m) • q)
  obtain ⟨gLim, hI, hi, hae, -, hint⟩ := exists_tendsto_div_of_subadditive
    (g := fun n ω => (passageTime ω 0 (n • q) : ℝ)) hmp hg hsub ⟨0, by
      rintro _ ⟨n, rfl⟩
      exact div_nonneg (integral_nonneg fun ω => NNReal.coe_nonneg _) (by positivity)⟩
  exact ⟨gLim, hI.mono (MeasurableSpace.invariants_le _) le_rfl, hi, hint, hae⟩

/-- The Kingman limit is almost surely invariant under every shift. -/
theorem ae_comp_latticeShift_eq_of_tendsto [IsProbabilityMeasure P]
    (hinv : IsTranslationInvariant P) (hm : HasMomentTwoPlus P) (q : ℤ × ℤ) {g : Config → ℝ}
    (hg : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (passageTime ω 0 (n • q) : ℝ) / n) atTop (𝓝 (g ω)))
    (h : ℤ × ℤ) : g ∘ latticeShift h =ᵐ[P] g := by
  set X : Config → ℝ := fun ω => (passageTime ω 0 h : ℝ) with hXdef
  have hXm : Measurable X := Shape.measurable_passageTime_real 0 h
  have hX : Integrable X P := integrable_passageTime_of_moment' hm 0 h
  have hY : ∀ n : ℕ, IdentDistrib (X ∘ latticeShift (n • q)) X P P := fun n =>
    identDistrib_comp_of_measurePreserving (hinv (n • q)) hXm
  have hmov := ae_tendsto_div_natCast_of_identDistrib' hX hY
  have hYeq : ∀ (n : ℕ) (ω : Config),
      (X ∘ latticeShift (n • q)) ω = passageTime ω (n • q) (n • q + h) := by
    intro n ω
    simp only [hXdef, Function.comp_apply, passageTime_latticeShift, zero_add, add_comm h]
  have hshift : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (passageTime (latticeShift h ω) 0 (n • q) : ℝ) / n)
      atTop (𝓝 (g (latticeShift h ω))) :=
    (hinv h).quasiMeasurePreserving.ae hg
  filter_upwards [hg, hshift, hmov] with ω h1 h2 h3
  simp only [hYeq] at h3
  have hbound : ∀ n : ℕ, |(passageTime (latticeShift h ω) 0 (n • q) : ℝ) -
      passageTime ω 0 (n • q)| ≤ passageTime ω 0 h + passageTime ω (n • q) (n • q + h) := by
    intro n
    rw [passageTime_latticeShift, zero_add]
    have t1 : (passageTime ω h (n • q + h) : ℝ) ≤ passageTime ω h 0 + passageTime ω 0 (n • q) +
        passageTime ω (n • q) (n • q + h) := by
      have a1 := Shape.passageTime_triangle ω h 0 (n • q + h)
      have a2 := Shape.passageTime_triangle ω 0 (n • q) (n • q + h)
      have b1 : (passageTime ω h (n • q + h) : ℝ) ≤ passageTime ω h 0 + passageTime ω 0 (n • q + h) := by
        exact_mod_cast a1
      have b2 : (passageTime ω 0 (n • q + h) : ℝ) ≤ passageTime ω 0 (n • q) +
          passageTime ω (n • q) (n • q + h) := by exact_mod_cast a2
      linarith
    have t2 : (passageTime ω 0 (n • q) : ℝ) ≤ passageTime ω 0 h + passageTime ω h (n • q + h) +
        passageTime ω (n • q + h) (n • q) := by
      have a1 := Shape.passageTime_triangle ω 0 h (n • q)
      have a2 := Shape.passageTime_triangle ω h (n • q + h) (n • q)
      have b1 : (passageTime ω 0 (n • q) : ℝ) ≤ passageTime ω 0 h + passageTime ω h (n • q) := by
        exact_mod_cast a1
      have b2 : (passageTime ω h (n • q) : ℝ) ≤ passageTime ω h (n • q + h) +
          passageTime ω (n • q + h) (n • q) := by exact_mod_cast a2
      linarith
    have s1 : (passageTime ω h 0 : ℝ) = passageTime ω 0 h := by rw [Shape.passageTime_symm]
    have s2 : (passageTime ω (n • q + h) (n • q) : ℝ) = passageTime ω (n • q) (n • q + h) := by
      rw [Shape.passageTime_symm]
    rw [abs_le]
    constructor <;> linarith
  have hb : Tendsto (fun n : ℕ => ((passageTime ω 0 h : ℝ) + passageTime ω (n • q) (n • q + h)) / n)
      atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (passageTime ω 0 h : ℝ)).add h3
    rw [add_zero] at this
    refine this.congr fun n => ?_
    rw [add_div]
  have hdiff : Tendsto (fun n : ℕ => ((passageTime (latticeShift h ω) 0 (n • q) : ℝ) -
      passageTime ω 0 (n • q)) / n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hb
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (hbound n) (Nat.cast_nonneg n)
  have hsum := h1.add hdiff
  rw [add_zero] at hsum
  have hsum' : Tendsto (fun n : ℕ => (passageTime (latticeShift h ω) 0 (n • q) : ℝ) / n) atTop
      (𝓝 (g ω)) := hsum.congr fun n => by rw [← add_div, add_sub_cancel]
  exact tendsto_nhds_unique h2 hsum'

end AhlbergHoffman.A2
