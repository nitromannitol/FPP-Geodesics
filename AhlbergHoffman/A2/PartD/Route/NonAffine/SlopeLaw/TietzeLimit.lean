/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.NonAffine.SlopeLaw.PhiKAux
public import AhlbergHoffman.A2.PartD.Infra.CommonPortmanteau
public import AhlbergHoffman.A2.PartD.Infra.Lusin

/-!
# The limit of the test functions `Φ_k`

The probability property of the mixtures and the marginal convergence are hypotheses of
`tendsto_integral_phiK_proof_of`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace AhlbergHoffman.A2.PartD

theorem tietze_empMixture_nonmetric_eq_zero (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hHm : ∀ x k, Measurable fun ω => H ω x k) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hBm : ∀ x y, Measurable fun ω => B ω x y) (S : Set (Config × (ℤ × ℤ))) (N : ℕ) (hS : MeasurableSet S) (hqpos : 0 < (P.prod (uniformBox N)) S) :
    empMixture P H hHm B hBm S hS N hqpos (Prod.fst ⁻¹' {ω | ¬ IsMetricConfig ω}) = 0 := by
  have hmetμ : ∀ᵐ p ∂(P.prod (uniformBox N)), IsMetricConfig p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_isMetricConfig P hP)
  have h0 : (P.prod (uniformBox N)) {p | ¬ IsMetricConfig p.1} = 0 := ae_iff.1 hmetμ
  unfold empMixture
  simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply]
  refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_))
  have hNm : MeasurableSet (Prod.fst ⁻¹' {ω : Config | ¬ IsMetricConfig ω} : Set (Config × CocycleSpace)) :=
    (measurableSet_isMetricConfig_proof.compl).preimage measurable_fst
  rw [Measure.map_apply (mixFlow_measurable_empPoint H hHm B hBm k) hNm,
    Measure.restrict_apply (hNm.preimage (mixFlow_measurable_empPoint H hHm B hBm k))]
  refine measure_mono_null (inter_subset_left.trans ?_) h0
  intro p hp
  exact fun hm => hp (AhlbergHoffman.A2.PartC.isMetricConfig_latticeShift hm _)

/-- **Convergence of the test functions**, with the probability of the mixtures (`hD117`) and the marginal
convergence (`hD118`, along the subsequence) as hypotheses. -/
theorem tendsto_integral_phiK_proof_of
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ}
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u)) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (L : ℕ → ℕ) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (S : ℕ → Set (Config × (ℤ × ℤ))) (hS : ∀ m, MeasurableSet (S m))
    {qs : ℝ} (hqs : 0 < qs)
    (hq : ∀ m, ENNReal.ofReal qs ≤ (P.prod (uniformBox (L m))) (S m)) (φ : ℕ → ℕ) (Q : Measure (Config × CocycleSpace))
    (hmix : IsMixtureLimit P H hHm B hBm S hS L (fun m => (ENNReal.ofReal_pos.2 hqs).trans_le (hq m)) φ Q)
    (hD117 : ∀ m, IsProbabilityMeasure (empMixture P H hHm B hBm (S (φ m)) (hS (φ m)) (L (φ m)) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq (φ m)))))
    (hD118 : ∀ B' : Set Config, MeasurableSet B' → Tendsto (fun m =>
      (empMixture P H hHm B hBm (S (φ m)) (hS (φ m)) (L (φ m)) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq (φ m)))) (Prod.fst ⁻¹' B')) atTop (𝓝 (P B')))
    (k : ℕ) :
    Tendsto (fun m => ∫ x, phiK M Gm Ga Gb k x ∂(empMixture P H hHm B hBm (S (φ m)) (hS (φ m)) (L (φ m)) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq (φ m))))) atTop
      (𝓝 (∫ x, phiK M Gm Ga Gb k x ∂Q)) := by
  classical
  have hGmm : ∀ x j, Measurable fun ω => Gm ω x j := fun x j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply x).comp hGm.1.1)
  have hGam : ∀ x j, Measurable fun ω => Ga ω x j := fun x j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply x).comp hGa.1.1)
  have hGbm : ∀ x j, Measurable fun ω => Gb ω x j := fun x j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply x).comp hGb.1.1)
  -- `Q` is a probability measure
  have hQprob : IsProbabilityMeasure Q := by
    have h1 := hmix (BoundedContinuousFunction.const _ 1)
    have h2 : ∀ m, ∫ x, (BoundedContinuousFunction.const (Config × CocycleSpace) (1 : ℝ)) x
        ∂(empMixture P H hHm B hBm (S (φ m)) (hS (φ m)) (L (φ m)) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq (φ m)))) = 1 := fun m => by
      have := hD117 m
      simp
    simp only [h2] at h1
    have h3 := tendsto_nhds_unique h1 tendsto_const_nhds
    have h4 : (Q univ).toReal = 1 := by simpa [measureReal_def] using h3
    exact ⟨(ENNReal.toReal_eq_one_iff _).1 h4⟩
  let νm : ℕ → ProbabilityMeasure (Config × CocycleSpace) := fun m =>
    ⟨empMixture P H hHm B hBm (S (φ m)) (hS (φ m)) (L (φ m)) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq (φ m))), hD117 m⟩
  let ν0 : ProbabilityMeasure (Config × CocycleSpace) := ⟨Q, hQprob⟩
  have hν : Tendsto νm atTop (𝓝 ν0) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => hmix f
  have hPN : P {ω | ¬ IsMetricConfig ω} = 0 := ae_iff.1 (ae_isMetricConfig P hP)
  have hQN : Q (Prod.fst ⁻¹' {ω | ¬ IsMetricConfig ω}) = 0 := by
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨U, hsub, hU, hlt⟩ := Set.exists_isOpen_lt_of_lt (μ := P) {ω | ¬ IsMetricConfig ω}
      (ε : ℝ≥0∞) (by rw [hPN]; exact_mod_cast hε)
    have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν (hU.preimage continuous_fst)
    have h2 : liminf (fun i => ((νm i : ProbabilityMeasure _) : Measure (Config × CocycleSpace)) (Prod.fst ⁻¹' U)) atTop = P U :=
      (hD118 U hU.measurableSet).liminf_eq
    rw [h2] at h1
    calc Q (Prod.fst ⁻¹' {ω | ¬ IsMetricConfig ω}) ≤ Q (Prod.fst ⁻¹' U) := measure_mono (preimage_mono hsub)
      _ ≤ P U := h1
      _ ≤ 0 + ε := by rw [zero_add]; exact hlt.le
  have hξm : Measurable (phiKXi M Gm Ga Gb) := measurable_phiKXi M hM hGmm hGam hGbm
  have hξ := lusin_exists_isClosed_continuousOn P hξm
  have hD20 := commonMarginal_tendsto_integral P hν hD118 hξm hξ (phiKBcf k)
  have hae : ∀ μ : Measure (Config × CocycleSpace), μ (Prod.fst ⁻¹' {ω | ¬ IsMetricConfig ω}) = 0 →
      ∫ x, phiK M Gm Ga Gb k x ∂μ = ∫ p, phiKBcf k (phiKXi M Gm Ga Gb p.1, p.2) ∂μ := by
    intro μ hμ
    refine integral_congr_ae ?_
    have : ∀ᵐ x ∂μ, IsMetricConfig x.1 := by
      rw [ae_iff]; simpa using hμ
    filter_upwards [this] with x hx using phiK_eq_phiKFun M Gm Ga Gb k x hx
  rw [hae Q hQN]
  refine hD20.congr fun m => ?_
  exact (hae _ (tietze_empMixture_nonmetric_eq_zero P hP H hHm B hBm _ _ (hS (φ m)) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq (φ m))))).symm

end AhlbergHoffman.A2.PartD
