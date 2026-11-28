/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.Shape.Basic
public import Mathlib.MeasureTheory.Measure.Tight

/-!
# Stationarity, marginal and tightness of the flow laws

The flow laws `ν_N` have `Ω`-marginal `P`, are invariant under the joint shifts, and form a tight family;
the first two properties pass to weak limits. The Borel measurability of the flow and its covariance
enter as explicit first hypotheses (`flowLaw_stationary_tight_of`, `flowLimit_stationary_marginal_of`).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace AhlbergHoffman.A2.PartD

variable {Ωs : Set Config}

/-- The offset reduction `U ↦ U'` with `U - z = U' + (2N + 1) q₀`, `U' ∈ K_N`. -/
def flowLawReduce (N : ℕ) (z U : ℤ × ℤ) : ℤ × ℤ := (U - z) - (blockOrigin N 0 (U - z))

theorem flowLawReduce_mem (N : ℕ) (z U : ℤ × ℤ) : flowLawReduce N z U ∈ boxFinset N :=
  sub_blockOrigin_mem_boxFinset N 0 (U - z)

theorem flowLawReduce_eq (N : ℕ) (z U : ℤ × ℤ) :
    ∃ q₀ : ℤ × ℤ, U - z = flowLawReduce N z U + (2 * (N : ℤ) + 1) • q₀ :=
  ⟨(((U - z).1 - 0 + N) / (2 * N + 1), ((U - z).2 - 0 + N) / (2 * N + 1)), by
    simp [flowLawReduce, blockOrigin]⟩

private theorem int_eq_of_mod (N : ℕ) {a b q1 q2 c : ℤ} (ha : |a| ≤ N) (hb : |b| ≤ N)
    (h : a - c - (2 * N + 1) * q1 = b - c - (2 * N + 1) * q2) : a = b := by
  rw [abs_le] at ha hb
  have h2 : (2 * (N : ℤ) + 1) * (q1 - q2) = a - b := by linear_combination (-1 : ℤ) * h
  have hN : (0 : ℤ) ≤ N := by positivity
  rcases lt_trichotomy (q1 - q2) 0 with h0 | h0 | h0
  · nlinarith
  · rw [h0] at h2; linarith
  · nlinarith

theorem flowLawReduce_injOn (N : ℕ) (z : ℤ × ℤ) : Set.InjOn (flowLawReduce N z) (boxFinset N) := by
  intro U1 h1 U2 h2 h
  rw [Finset.mem_coe, mem_boxFinset] at h1 h2
  simp only [flowLawReduce, blockOrigin, zero_add, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero, sub_zero] at h
  obtain ⟨e1, e2⟩ := h
  exact Prod.ext (int_eq_of_mod N h1.1 h2.1 (c := z.1) e1)
    (int_eq_of_mod N h1.2 h2.2 (c := z.2) e2)

theorem flowLawReduce_image (N : ℕ) (z : ℤ × ℤ) :
    (boxFinset N).image (flowLawReduce N z) = boxFinset N := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨U, -, rfl⟩ := Finset.mem_image.1 hx
    exact flowLawReduce_mem N z U
  · rw [Finset.card_image_of_injOn (flowLawReduce_injOn N z)]

theorem measurable_flowLawReduce (N : ℕ) (z : ℤ × ℤ) : Measurable (flowLawReduce N z) :=
  measurable_of_countable _

theorem uniformBox_apply_compl (N : ℕ) : uniformBox N ((boxFinset N : Set (ℤ × ℤ))ᶜ) = 0 := by
  unfold uniformBox
  rw [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply]
  have : ∀ k ∈ boxFinset N, (Measure.dirac k) ((boxFinset N : Set (ℤ × ℤ))ᶜ) = 0 := by
    intro k hk
    rw [Measure.dirac_apply' _ MeasurableSet.of_discrete]
    simp [hk]
  rw [Finset.sum_eq_zero this, smul_zero]

instance uniformBox_isProbabilityMeasure (N : ℕ) : IsProbabilityMeasure (uniformBox N) := by
  constructor
  unfold uniformBox
  rw [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.dirac_apply,
    smul_eq_mul]
  have hc : ((boxFinset N).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (card_boxFinset_pos N).ne'
  simp [ENNReal.inv_mul_cancel hc (ENNReal.natCast_ne_top _)]

theorem map_flowLawReduce_uniformBox (N : ℕ) (z : ℤ × ℤ) :
    (uniformBox N).map (flowLawReduce N z) = uniformBox N := by
  have hm := measurable_flowLawReduce N z
  unfold uniformBox
  rw [Measure.map_smul]
  congr 1
  have : ∀ s : Finset (ℤ × ℤ), (∑ k ∈ s, Measure.dirac k).map (flowLawReduce N z) =
      ∑ k ∈ s, Measure.dirac (flowLawReduce N z k) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.map_add _ _ hm, ih,
        Measure.map_dirac' hm]
  rw [this, ← Finset.sum_image (f := fun k => (Measure.dirac k : Measure (ℤ × ℤ)))
    (flowLawReduce_injOn N z), flowLawReduce_image]
  exact hm.aemeasurable

theorem continuous_flowShift (z : ℤ × ℤ) : Continuous (flowShift z) :=
  continuous_pi fun v => continuous_pi fun e =>
    (continuous_apply (e.shift z)).comp (continuous_apply (v + z))

theorem continuous_latticeShift (z : ℤ × ℤ) : Continuous (latticeShift z) :=
  continuous_pi fun _ => continuous_apply _

theorem continuous_jointShift (z : ℤ × ℤ) :
    Continuous (fun p : Config × FlowSpace => (latticeShift z p.1, flowShift z p.2)) :=
  ((continuous_latticeShift z).comp continuous_fst).prodMk
    ((continuous_flowShift z).comp continuous_snd)

/-- Stationarity, marginal and tightness of the flow laws, with the measurability and the covariance of the flow
as hypotheses. -/
theorem flowLaw_stationary_tight_of
    (h40 : ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
      (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
      (_ : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
      {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (_ : IsCanonicalFamily P Gm r) (_ : IsOmegaStar P Gm Ωs) (N : ℕ),
      ∀ᵐ ω ∂P, ∀ (z U U' q₀ : ℤ × ℤ), U ∈ boxFinset N → U' ∈ boxFinset N →
        U - z = U' + (2 * (N : ℤ) + 1) • q₀ →
        flowN M Gm Ωs N (latticeShift z ω) U' = flowShift z (flowN M Gm Ωs N ω U))
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r) (hΩs : IsOmegaStar P Gm Ωs)
    (hflow : ∀ N, AEMeasurable (fun p : Config × (ℤ × ℤ) => (p.1, flowN M Gm Ωs N p.1 p.2))
      (P.prod (uniformBox N))) :
    (∀ N, IsProbabilityMeasure (flowLaw P M Gm Ωs N (hflow N))) ∧
      (∀ N, (flowLaw P M Gm Ωs N (hflow N)).map Prod.fst = P) ∧
      (∀ N (z : ℤ × ℤ), (flowLaw P M Gm Ωs N (hflow N)).map (fun p => (latticeShift z p.1, flowShift z p.2)) =
        flowLaw P M Gm Ωs N (hflow N)) ∧
      IsTightMeasureSet {μ | ∃ N, μ = flowLaw P M Gm Ωs N (hflow N)} := by
  have hF := hflow
  have hcov := h40 P hP M hM hGm hΩs
  have hprob : ∀ N, IsProbabilityMeasure (flowLaw P M Gm Ωs N (hflow N)) := fun N => by
    unfold flowLaw
    infer_instance
  have hmarg : ∀ N, (flowLaw P M Gm Ωs N (hflow N)).map Prod.fst = P := fun N => by
    unfold flowLaw
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hF N)]
    change Measure.map Prod.fst (P.prod (uniformBox N)) = P
    simp [Measure.map_fst_prod]
  refine ⟨hprob, hmarg, ?_, ?_⟩
  · intro N z
    have hS : Measurable (fun p : Config × FlowSpace => (latticeShift z p.1, flowShift z p.2)) :=
      (continuous_jointShift z).measurable
    set μ : Measure (Config × (ℤ × ℤ)) := P.prod (uniformBox N) with hμ
    set T : Config × (ℤ × ℤ) → Config × (ℤ × ℤ) := Prod.map (latticeShift z) (flowLawReduce N z)
      with hT
    have hTm : Measurable T :=
      (measurable_latticeShift z).prodMap (measurable_flowLawReduce N z)
    have hTμ : μ.map T = μ := by
      rw [hμ, hT, ← Measure.map_prod_map _ _ (measurable_latticeShift z)
        (measurable_flowLawReduce N z), map_flowLawReduce_uniformBox,
        (hP.ergodic.1 z).map_eq]
    have hae : (fun p => (latticeShift z p.1, flowShift z (flowN M Gm Ωs N p.1 p.2))) =ᵐ[μ]
        fun p => (fun q : Config × (ℤ × ℤ) => (q.1, flowN M Gm Ωs N q.1 q.2)) (T p) := by
      have h1 : ∀ᵐ p ∂μ, ∀ (z' U U' q₀ : ℤ × ℤ), U ∈ boxFinset N → U' ∈ boxFinset N →
          U - z' = U' + (2 * (N : ℤ) + 1) • q₀ →
          flowN M Gm Ωs N (latticeShift z' p.1) U' = flowShift z' (flowN M Gm Ωs N p.1 U) :=
        Measure.quasiMeasurePreserving_fst.ae (hcov N)
      have h2 : ∀ᵐ p ∂μ, p.2 ∈ boxFinset N := by
        have : ∀ᵐ U ∂(uniformBox N), U ∈ boxFinset N := by
          rw [ae_iff]
          exact uniformBox_apply_compl N
        exact Measure.quasiMeasurePreserving_snd.ae this
      filter_upwards [h1, h2] with p hp1 hp2
      obtain ⟨q₀, hq⟩ := flowLawReduce_eq N z p.2
      have := hp1 z p.2 (flowLawReduce N z p.2) q₀ hp2 (flowLawReduce_mem N z p.2) hq
      show (latticeShift z p.1, flowShift z (flowN M Gm Ωs N p.1 p.2)) =
        (latticeShift z p.1, flowN M Gm Ωs N (latticeShift z p.1) (flowLawReduce N z p.2))
      rw [this]
    have hFT : AEMeasurable (fun q : Config × (ℤ × ℤ) => (q.1, flowN M Gm Ωs N q.1 q.2)) (μ.map T) := by
      rw [hTμ]; exact hF N
    unfold flowLaw
    rw [← hμ]
    rw [AEMeasurable.map_map_of_aemeasurable hS.aemeasurable (hF N)]
    have : (fun p : Config × FlowSpace => (latticeShift z p.1, flowShift z p.2)) ∘
        (fun q : Config × (ℤ × ℤ) => (q.1, flowN M Gm Ωs N q.1 q.2)) =
        fun p => (latticeShift z p.1, flowShift z (flowN M Gm Ωs N p.1 p.2)) := rfl
    rw [this, Measure.map_congr hae]
    exact (AEMeasurable.map_map_of_aemeasurable hFT hTm.aemeasurable).symm.trans
      (congrArg (Measure.map _) hTμ)
  · rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    have hP1 : IsTightMeasureSet {P} := isTightMeasureSet_singleton
    obtain ⟨K, hK, hKε⟩ := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 hP1) ε hε
    refine ⟨K ×ˢ (univ : Set FlowSpace), hK.prod isCompact_univ, ?_⟩
    rintro _ ⟨N, rfl⟩
    have : (K ×ˢ (univ : Set FlowSpace))ᶜ = Prod.fst ⁻¹' Kᶜ := by
      ext x; simp
    rw [this, ← Measure.map_apply measurable_fst hK.isClosed.measurableSet.compl, hmarg N]
    exact hKε P rfl

/-- Weak limits of the flow laws keep the marginal and the joint shift invariance, with the measurability and the
covariance of the flow as hypotheses. -/
theorem flowLimit_stationary_marginal_of
    (h39 : ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
      (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
      (_ : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
      {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (_ : IsCanonicalFamily P Gm r) (_ : IsOmegaStar P Gm Ωs) (N : ℕ),
      AEMeasurable (fun p : Config × (ℤ × ℤ) => (p.1, flowN M Gm Ωs N p.1 p.2)) (P.prod (uniformBox N)))
    (h40 : ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
      (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
      (_ : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
      {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (_ : IsCanonicalFamily P Gm r) (_ : IsOmegaStar P Gm Ωs) (N : ℕ),
      ∀ᵐ ω ∂P, ∀ (z U U' q₀ : ℤ × ℤ), U ∈ boxFinset N → U' ∈ boxFinset N →
        U - z = U' + (2 * (N : ℤ) + 1) • q₀ →
        flowN M Gm Ωs N (latticeShift z ω) U' = flowShift z (flowN M Gm Ωs N ω U))
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r) (hΩs : IsOmegaStar P Gm Ωs)
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    (L : ℕ → ℕ) (νs : ℕ → ProbabilityMeasure (Config × FlowSpace))
    (hνs : ∀ m, ∃ h, (νs m : Measure (Config × FlowSpace)) = flowLaw P M Gm Ωs (L m) h)
    (ν : ProbabilityMeasure (Config × FlowSpace)) (hν : Tendsto νs atTop (𝓝 ν)) :
    (ν : Measure (Config × FlowSpace)).map Prod.fst = P ∧
      ∀ z : ℤ × ℤ, (ν : Measure (Config × FlowSpace)).map
        (fun p => (latticeShift z p.1, flowShift z p.2)) = (ν : Measure (Config × FlowSpace)) := by
  obtain ⟨-, hmarg, hstat, -⟩ := flowLaw_stationary_tight_of h40 P hP M hM hGm hΩs (h39 P hP M hM hGm hΩs)
  refine ⟨?_, fun z => ?_⟩
  · have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous νs ν hν
      (continuous_fst : Continuous (Prod.fst : Config × FlowSpace → Config))
    have h2 : (fun m => ProbabilityMeasure.map (νs m) (Prod.fst : Config × FlowSpace → Config)) = fun _ => (⟨P, inferInstance⟩ : ProbabilityMeasure Config) := by
      funext m
      apply Subtype.ext
      show Measure.map _ (νs m : Measure (Config × FlowSpace)) = _
      rw [(hνs m).choose_spec]
      exact hmarg _
    rw [h2] at h1
    have := tendsto_nhds_unique h1 tendsto_const_nhds
    simpa using congrArg (fun q : ProbabilityMeasure Config => (q : Measure Config)) this
  · have hf := continuous_jointShift z
    have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous νs ν hν hf
    have h2 : (fun m => ProbabilityMeasure.map (νs m) (fun p : Config × FlowSpace => (latticeShift z p.1, flowShift z p.2))) = νs := by
      funext m
      apply Subtype.ext
      show Measure.map _ (νs m : Measure (Config × FlowSpace)) = _
      rw [(hνs m).choose_spec]
      exact (hstat _ z).trans (hνs m).choose_spec.symm
    rw [h2] at h1
    have := ProbabilityMeasure.t2Space (Config × FlowSpace)
    have := tendsto_nhds_unique h1 hν
    simpa using congrArg (fun q : ProbabilityMeasure (Config × FlowSpace) =>
      (q : Measure (Config × FlowSpace))) this

end AhlbergHoffman.A2.PartD
