/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.NonAffine.Means.Mixture
public import AhlbergHoffman.R418.Rayb.Busemann
public import AhlbergHoffman.Statements.IsBusemann

/-!
# Means along the empirical mixtures: domination by passage times and tail bounds

For an almost-sure Busemann family, `|b^{(u)}(0, e)| ≤ T_ω(u, u + e)` (Theorem-1.1 (iv) step 7); the edge
increments of the mixtures `Q_N^#` have tails bounded by those of `T(0, e)`.
-/

@[expose] public section

open MeasureTheory Filter Set Finset
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.PartD

variable {P : Measure Config} [IsProbabilityMeasure P] {H : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
  {B : Config → ℤ × ℤ → ℤ × ℤ → ℝ}

omit [IsProbabilityMeasure P] in
theorem ae_abs_busemann_le (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω)) (N : ℕ) (k e : ℤ × ℤ) :
    ∀ᵐ p ∂(P.prod (uniformBox N)),
      |B p.1 (p.2 + k) (p.2 + k + e)| ≤ (passageTime p.1 (p.2 + k) (p.2 + k + e) : ℝ) := by
  filter_upwards [ae_fst_of_ae P hBH N] with p hp
  exact R418.isBusemann_abs_le hp _ _

theorem measurable_edgeCoord (e : ℤ × ℤ) :
    Measurable fun x : Config × CocycleSpace => x.2.1 0 e :=
  (measurable_pi_apply e).comp ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd))

theorem continuous_edgeCoord (e : ℤ × ℤ) :
    Continuous fun x : Config × CocycleSpace => x.2.1 0 e :=
  (continuous_apply e).comp ((continuous_apply 0).comp (continuous_fst.comp continuous_snd))

theorem lintegral_tail_empMixture (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (hmp : ∀ z : ℤ × ℤ, MeasurePreserving (latticeShift z) P P)
    (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω)) (S : Set (Config × (ℤ × ℤ))) (N : ℕ) (hS : MeasurableSet S) (hqpos : 0 < (P.prod (uniformBox N)) S) (e : ℤ × ℤ)
    (M : ℝ) :
    ∫⁻ x, ENNReal.ofReal (|x.2.1 0 e| - M) ∂(empMixture P H hHm B hBm S hS N hqpos) ≤
      ((P.prod (uniformBox N)) S)⁻¹ * ∫⁻ ω, ENNReal.ofReal ((passageTime ω 0 e : ℝ) - M) ∂P := by
  have hg : Measurable fun x : Config × CocycleSpace => ENNReal.ofReal (|x.2.1 0 e| - M) :=
    ((continuous_abs.measurable.comp (measurable_edgeCoord e)).sub_const M).ennreal_ofReal
  rw [lintegral_empMixture_eq P hHm hBm S N hS hqpos hg]
  refine mul_le_mul' le_rfl ?_
  have hk : ∀ k ∈ boxFinset N, ∫⁻ p in S, ENNReal.ofReal (|(empPoint H B p.1 (p.2 + k)).2.1 0 e| - M)
      ∂(P.prod (uniformBox N)) ≤ ∫⁻ ω, ENNReal.ofReal ((passageTime ω 0 e : ℝ) - M) ∂P := by
    intro k _
    calc _ ≤ ∫⁻ p, ENNReal.ofReal (|(empPoint H B p.1 (p.2 + k)).2.1 0 e| - M)
          ∂(P.prod (uniformBox N)) := setLIntegral_le_lintegral _ _
      _ ≤ ∫⁻ p, ENNReal.ofReal ((passageTime p.1 (p.2 + k) (p.2 + k + e) : ℝ) - M)
          ∂(P.prod (uniformBox N)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_abs_busemann_le hBH N k e] with p hp
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [empPoint, add_zero]
        linarith
      _ = _ := lintegral_passageTime_shift P hmp N (fun t => ENNReal.ofReal (t - M))
          (by fun_prop) k e
  calc ((boxFinset N).card : ℝ≥0∞)⁻¹ * ∑ k ∈ boxFinset N, ∫⁻ p in S,
        ENNReal.ofReal (|(empPoint H B p.1 (p.2 + k)).2.1 0 e| - M) ∂(P.prod (uniformBox N))
      ≤ ((boxFinset N).card : ℝ≥0∞)⁻¹ * ∑ _k ∈ boxFinset N,
        ∫⁻ ω, ENNReal.ofReal ((passageTime ω 0 e : ℝ) - M) ∂P :=
        mul_le_mul' le_rfl (Finset.sum_le_sum hk)
    _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        have hc : ((boxFinset N).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (card_boxFinset_pos N).ne'
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc (ENNReal.natCast_ne_top _), one_mul]

end AhlbergHoffman.A2.PartD
