/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.NonAffine.Means.Basic

/-!
# Means along the empirical mixtures: formulas for `empMixture`

Integral and lintegral formulas for `Q_N^#` as an average of pushforwards of `P ⊗ Unif(K_N)` restricted to `S`.
-/

@[expose] public section

open MeasureTheory Filter Set Finset
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.PartD

section Formulas

variable (P : Measure Config) [IsProbabilityMeasure P] {H : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
  {B : Config → ℤ × ℤ → ℤ × ℤ → ℝ} (hHm : ∀ x k, Measurable fun ω => H ω x k)
  (hBm : ∀ x y, Measurable fun ω => B ω x y) (S : Set (Config × (ℤ × ℤ))) (N : ℕ)
  (hS : MeasurableSet S) (hqpos : 0 < (P.prod (uniformBox N)) S)

include hHm hBm in
theorem lintegral_empMixture_eq {g : Config × CocycleSpace → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(empMixture P H hHm B hBm S hS N hqpos) =
      ((P.prod (uniformBox N)) S)⁻¹ * (((boxFinset N).card : ℝ≥0∞)⁻¹ *
        ∑ k ∈ boxFinset N, ∫⁻ p in S, g (empPoint H B p.1 (p.2 + k)) ∂(P.prod (uniformBox N))) := by
  unfold empMixture
  rw [lintegral_smul_measure, lintegral_smul_measure, lintegral_finsetSum_measure (boxFinset N) g
    (fun k => ((P.prod (uniformBox N)).restrict S).map fun p => empPoint H B p.1 (p.2 + k))]
  simp only [smul_eq_mul]
  have hk : ∀ k ∈ boxFinset N, ∫⁻ x, g x ∂(((P.prod (uniformBox N)).restrict S).map
      fun p => empPoint H B p.1 (p.2 + k)) =
      ∫⁻ p in S, g (empPoint H B p.1 (p.2 + k)) ∂(P.prod (uniformBox N)) := fun k _ =>
    lintegral_map hg (measurable_empPoint_shift hHm hBm k)
  rw [Finset.sum_congr rfl hk]

include hHm hBm in
theorem empMixture_univ (hq0 : (P.prod (uniformBox N)) S ≠ 0)
    (hq : (P.prod (uniformBox N)) S ≠ ∞) : empMixture P H hHm B hBm S hS N hqpos Set.univ = 1 := by
  have h := lintegral_empMixture_eq P hHm hBm S N hS hqpos (g := fun _ => 1) measurable_const
  simp only [lintegral_const, one_mul, Finset.sum_const, nsmul_eq_mul] at h
  rw [h]
  have hc : ((boxFinset N).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (card_boxFinset_pos N).ne'
  rw [Measure.restrict_apply_univ] at *
  have hc' : ((boxFinset N).card : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  rw [← mul_assoc ((boxFinset N).card : ℝ≥0∞)⁻¹, ENNReal.inv_mul_cancel hc hc', one_mul, ENNReal.inv_mul_cancel hq0 hq]

include hHm hBm in
theorem integral_empMixture_eq {g : Config × CocycleSpace → ℝ} (hg : Measurable g)
    (hint : ∀ k ∈ boxFinset N, Integrable (fun p => g (empPoint H B p.1 (p.2 + k)))
      ((P.prod (uniformBox N)).restrict S)) :
    ∫ x, g x ∂(empMixture P H hHm B hBm S hS N hqpos) =
      ((P.prod (uniformBox N)) S).toReal⁻¹ * (((boxFinset N).card : ℝ)⁻¹ *
        ∑ k ∈ boxFinset N, ∫ p in S, g (empPoint H B p.1 (p.2 + k)) ∂(P.prod (uniformBox N))) := by
  unfold empMixture
  have hI : ∀ k ∈ boxFinset N, Integrable g (((P.prod (uniformBox N)).restrict S).map
      fun p => empPoint H B p.1 (p.2 + k)) := fun k hk =>
    (integrable_map_measure hg.aestronglyMeasurable
      (measurable_empPoint_shift hHm hBm k).aemeasurable).2 (hint k hk)
  rw [integral_smul_measure, integral_smul_measure,
    integral_finsetSum_measure (f := g) (s := boxFinset N)
      (μ := fun k => ((P.prod (uniformBox N)).restrict S).map
        fun p => empPoint H B p.1 (p.2 + k)) hI]
  have hk : ∀ k ∈ boxFinset N, ∫ x, g x ∂(((P.prod (uniformBox N)).restrict S).map
      fun p => empPoint H B p.1 (p.2 + k)) =
      ∫ p in S, g (empPoint H B p.1 (p.2 + k)) ∂(P.prod (uniformBox N)) := fun k _ =>
    integral_map (measurable_empPoint_shift hHm hBm k).aemeasurable hg.aestronglyMeasurable
  rw [Finset.sum_congr rfl hk, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp only [smul_eq_mul]

end Formulas

end AhlbergHoffman.A2.PartD
