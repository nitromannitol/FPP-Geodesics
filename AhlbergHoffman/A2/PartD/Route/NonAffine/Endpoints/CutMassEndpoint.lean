/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.NonAffine.Endpoints.Squeeze
public import AhlbergHoffman.A2.PartD.Route.NonAffine.Endpoints.EtaStepMain
public import AhlbergHoffman.A2.PartD.Route.NonAffine.SlopeLaw.TietzeLimit
public import AhlbergHoffman.A2.PartD.Route.NonAffine.SlopeLaw.MixtureFlow

/-!
# The limit of the endpoint cut masses

Off `bad_k` the integrand differs from `Φ_k` by at most
`η_{a,k} + η_{b,k}` (by the squeeze); on `bad_k` both lie in `[0, 1]`. The limits of the three pieces are the
convergence of the test functions and the squeeze error (both proved) and the limit of the test functions and the
exceptional sets, which are hypotheses `h133`, `h134` of `tendsto_integral_cutMass_endpoint_of`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartD

theorem endpoints_etaStep_bounds' (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (ω : Config) (k : ℕ) :
    0 ≤ etaStep M G ω k ∧ etaStep M G ω k ≤ 1 := by
  refine ⟨NNReal.coe_nonneg _, ?_⟩
  unfold etaStep
  exact_mod_cast ProbabilityMeasure.apply_le_one (M ω 0) _

/-- **The limit of the mean cut mass**, with the limit of the test functions (`h133`) and of the exceptional sets
(`h134`) as hypotheses. -/
theorem tendsto_integral_cutMass_endpoint_of (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u)) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω))
    (S : ℕ → Set (Config × (ℤ × ℤ))) (hS : ∀ m, MeasurableSet (S m))
    {qs : ℝ} (hqs : 0 < qs)
    (hq : ∀ m, ENNReal.ofReal qs ≤ (P.prod (uniformBox (L m))) (S m)) (φ : ℕ → ℕ) (hφ : StrictMono φ) (Q : Measure (Config × CocycleSpace))
    (hmix : IsMixtureLimit P H hHm B hBm S hS L (fun m => (ENNReal.ofReal_pos.2 hqs).trans_le (hq m)) φ Q)
    (hst : IsStationaryLaw P Q) (R : Config × CocycleSpace → Plane →L[ℝ] ℝ)
    (h133 : Tendsto (fun k => ∫ x, phiK M Gm Ga Gb k x ∂Q) atTop (𝓝 ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + (Q {p | R p = b}).toReal * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)))))
    (h134 : (∀ k, limsup (fun m => (empMixture P H hHm B hBm (S (φ m)) (hS (φ m)) (L (φ m)) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq (φ m)))) (badK Ga Gb Gm k)) atTop ≤
        Q (badK Ga Gb Gm k)) ∧
      Tendsto (fun k => Q (badK Ga Gb Gm k)) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ x, cutMass (M x.1 0) x.1 0 (Gm x.1 0) (arrowPath x.2.2 0)
        ∂(empMixture P H hHm B hBm (S (φ m)) (hS (φ m)) (L (φ m)) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq (φ m))))) atTop
      (𝓝 ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + (Q {p | R p = b}).toReal * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)))) := by
  classical
  set T : ℝ := ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + (Q {p | R p = b}).toReal * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P))) with hT
  have hQprob : IsProbabilityMeasure Q := ⟨by
    rw [← preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst MeasurableSet.univ,
      hst.1]
    exact measure_univ⟩
  set Qm : ℕ → Measure (Config × CocycleSpace) :=
    fun m => empMixture P H hHm B hBm (S (φ m)) (hS (φ m)) (L (φ m)) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq (φ m))) with hQm
  have hLφ : Tendsto (L ∘ φ) atTop atTop := hL.comp hφ.tendsto_atTop
  have hpos : ∀ m, 0 < (P.prod (uniformBox (L (φ m)))) (S (φ m)) := fun m =>
    lt_of_lt_of_le (by simpa using hqs) (hq _)
  have hprob : ∀ m, IsProbabilityMeasure (Qm m) := fun m =>
    isProbabilityMeasure_empMixture_proof P H hHm B hBm _ (hS _) (hpos m)
  have hmarg := tendsto_empMixture_marginal_proof P hP H hHm B hBm (L ∘ φ) hLφ (S ∘ φ)
    (fun m => hS _) hqs (fun m => hq _)
  have hGam : ∀ x k, Measurable fun ω => Ga ω x k := fun x j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply x).comp hGa.1.1)
  have hGbm : ∀ x k, Measurable fun ω => Gb ω x k := fun x j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply x).comp hGb.1.1)
  have hGmm : ∀ x k, Measurable fun ω => Gm ω x k := fun x j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply x).comp hGm.1.1)
  have h132 : ∀ k, Tendsto (fun m => ∫ x, phiK M Gm Ga Gb k x ∂(Qm m)) atTop
      (𝓝 (∫ x, phiK M Gm Ga Gb k x ∂Q)) := fun k =>
    tendsto_integral_phiK_proof_of P hP hGa hGb hGm M hM H hHm L B hBm S hS hqs hq φ Q hmix hprob (fun B' hB' => hmarg B' hB') k
  obtain ⟨hη1, hη2⟩ := tendsto_integral_etaStep_proof P hP hGa hGb M hM H hHm L hL
    B hBm S hS hqs hq φ hφ
  have hgood : ∀ m, ∀ᵐ x ∂(Qm m), x ∈ endpointGood Ga Gb Gm := fun m => by
    have h0 := empMixture_compl_eq_zero hHm hBm (S := S (φ m)) (hS (φ m)) (L (φ m)) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq (φ m)))
      (measurableSet_endpointGood hGam hGbm hGmm)
      (ae_empPoint_mem_endpointGood P hP hab hGa hGb hGm H hH B hBH)
    rw [ae_iff]
    exact h0
  -- measurable surrogates
  let F : Config × CocycleSpace → ℝ := fun x =>
    ({p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1}.indicator
      fun p => cutMass (M p.1 0) p.1 0 (Gm p.1 0) p.2) (x.1, arrowPath x.2.2 0)
  have hFm : Measurable F :=
    (measurable_cutMass_indicator_metric M hM hGmm 0).comp
      (measurable_fst.prodMk (mixFlow_measurable_arrowPath_zero.comp measurable_snd.snd))
  have hFeq : ∀ x : Config × CocycleSpace, IsMetricConfig x.1 →
      F x = cutMass (M x.1 0) x.1 0 (Gm x.1 0) (arrowPath x.2.2 0) := fun x hx => by
    simp only [F]
    exact indicator_of_mem (show (x.1, arrowPath x.2.2 0) ∈
      {p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1} from hx) _
  have hfb : ∀ x : Config × CocycleSpace,
      ‖cutMass (M x.1 0) x.1 0 (Gm x.1 0) (arrowPath x.2.2 0)‖ ≤ 1 := fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (cutMass_nonneg _ _ _ _ _)]
    exact cutMass_le_one _ _ _ _ _
  have hf_int : ∀ m, Integrable (fun x : Config × CocycleSpace =>
      cutMass (M x.1 0) x.1 0 (Gm x.1 0) (arrowPath x.2.2 0)) (Qm m) := fun m => by
    have := hprob m
    refine Integrable.of_bound ?_ 1 (Eventually.of_forall hfb)
    refine hFm.aestronglyMeasurable.congr ?_
    filter_upwards [hgood m] with x hx using hFeq x hx.1
  have hphi_int : ∀ m k, Integrable (phiK M Gm Ga Gb k) (Qm m) := fun m k => by
    have := hprob m
    have hΦm : Measurable fun x : Config × CocycleSpace =>
        phiKBcf k (phiKXi M Gm Ga Gb x.1, x.2) :=
      (phiKBcf k).continuous.measurable.comp
        (((measurable_phiKXi M hM hGmm hGam hGbm).comp measurable_fst).prodMk measurable_snd)
    refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun x => ?_)
    · refine hΦm.aestronglyMeasurable.congr ?_
      filter_upwards [hgood m] with x hx using (phiK_eq_phiKFun M Gm Ga Gb k x hx.1).symm
    · have := phiK_mem_Icc M Gm Ga Gb k x
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [this.1, this.2]
  have heta_int : ∀ m k, Integrable (fun x : Config × CocycleSpace =>
      etaStep M Ga x.1 k + etaStep M Gb x.1 k) (Qm m) := fun m k => by
    have := hprob m
    have hm : Measurable fun x : Config × CocycleSpace =>
        {ω : Config | IsMetricConfig ω}.indicator (fun ω => etaStep M Ga ω k) x.1 +
          {ω : Config | IsMetricConfig ω}.indicator (fun ω => etaStep M Gb ω k) x.1 :=
      ((measurable_etaStep_indicator M hM hGam k).comp measurable_fst).add
        ((measurable_etaStep_indicator M hM hGbm k).comp measurable_fst)
    have hmx : ∀ x : Config × CocycleSpace, IsMetricConfig x.1 →
        {ω : Config | IsMetricConfig ω}.indicator (fun ω => etaStep M Ga ω k) x.1 +
          {ω : Config | IsMetricConfig ω}.indicator (fun ω => etaStep M Gb ω k) x.1 =
        etaStep M Ga x.1 k + etaStep M Gb x.1 k := fun x hx => by
      have hx' : x.1 ∈ {ω : Config | IsMetricConfig ω} := hx
      simp only [indicator_of_mem hx']
    refine Integrable.of_bound ?_ 2 (Eventually.of_forall fun x => ?_)
    · refine hm.aestronglyMeasurable.congr ?_
      filter_upwards [hgood m] with x hx using hmx x hx.1
    · have h1 := endpoints_etaStep_bounds' M Ga x.1 k
      have h2 := endpoints_etaStep_bounds' M Gb x.1 k
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hbad_meas : ∀ k, MeasurableSet (badK Ga Gb Gm k) := fun k =>
    measurableSet_badK hGam hGbm hGmm k
  -- the key inequality
  have hkey : ∀ m k, |(∫ x, cutMass (M x.1 0) x.1 0 (Gm x.1 0) (arrowPath x.2.2 0) ∂(Qm m)) -
      ∫ x, phiK M Gm Ga Gb k x ∂(Qm m)| ≤
      (∫ x, (etaStep M Ga x.1 k + etaStep M Gb x.1 k) ∂(Qm m)) + ((Qm m) (badK Ga Gb Gm k)).toReal := by
    intro m k
    have := hprob m
    have hind : Integrable ((badK Ga Gb Gm k).indicator (1 : Config × CocycleSpace → ℝ)) (Qm m) :=
      (integrable_const (1 : ℝ)).indicator (hbad_meas k)
    rw [← integral_sub (hf_int m) (hphi_int m k)]
    have h1 := norm_integral_le_of_norm_le ((heta_int m k).add hind)
      (μ := Qm m) (f := fun x => cutMass (M x.1 0) x.1 0 (Gm x.1 0) (arrowPath x.2.2 0) -
        phiK M Gm Ga Gb k x)
      (by
        filter_upwards [hgood m] with x hx
        rw [Real.norm_eq_abs]
        have := endpoints_abs_sub_phiK_le M (Ga := Ga) (Gb := Gb) (Gm := Gm) k hx
        simpa [add_assoc] using this)
    rw [Real.norm_eq_abs] at h1
    refine h1.trans (le_of_eq ?_)
    show ∫ x, (etaStep M Ga x.1 k + etaStep M Gb x.1 k + (badK Ga Gb Gm k).indicator 1 x) ∂(Qm m) = _
    rw [integral_add (heta_int m k) hind, integral_indicator_one (hbad_meas k), measureReal_def]
  -- the final epsilon argument
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε8 : 0 < ε / 8 := by positivity
  have hk1 : ∀ᶠ k in atTop, ∫ ω, (etaStep M Ga ω k + etaStep M Gb ω k) ∂P < ε / 8 :=
    hη2.eventually_lt_const hε8
  have hk2 : ∀ᶠ k in atTop, Q (badK Ga Gb Gm k) < ENNReal.ofReal (ε / 8) :=
    h134.2.eventually_lt_const (ENNReal.ofReal_pos.2 hε8)
  have hk3 : ∀ᶠ k in atTop, dist (∫ x, phiK M Gm Ga Gb k x ∂Q) T < ε / 4 :=
    Metric.tendsto_nhds.1 h133 (ε / 4) (by positivity)
  obtain ⟨k, hk1', hk2', hk3'⟩ := (hk1.and (hk2.and hk3)).exists
  have hA : ∀ᶠ m in atTop, ∫ x, (etaStep M Ga x.1 k + etaStep M Gb x.1 k) ∂(Qm m) < ε / 4 :=
    (hη1 k).eventually_lt_const (by linarith)
  have hB : ∀ᶠ m in atTop, ((Qm m) (badK Ga Gb Gm k)).toReal < ε / 4 := by
    have hlt : limsup (fun m => Qm m (badK Ga Gb Gm k)) atTop < ENNReal.ofReal (ε / 4) :=
      lt_of_le_of_lt (h134.1 k) (hk2'.trans (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.2 (by linarith)))
    filter_upwards [eventually_lt_of_limsup_lt hlt] with m hm
    exact ENNReal.toReal_lt_of_lt_ofReal hm
  have hC : ∀ᶠ m in atTop, dist (∫ x, phiK M Gm Ga Gb k x ∂(Qm m))
      (∫ x, phiK M Gm Ga Gb k x ∂Q) < ε / 4 :=
    Metric.tendsto_nhds.1 (h132 k) (ε / 4) (by positivity)
  filter_upwards [hA, hB, hC] with m hA' hB' hC'
  rw [Real.dist_eq] at hk3' hC' ⊢
  have h1 := hkey m k
  have h2 := abs_sub_le (∫ x, cutMass (M x.1 0) x.1 0 (Gm x.1 0) (arrowPath x.2.2 0) ∂(Qm m))
    (∫ x, phiK M Gm Ga Gb k x ∂(Qm m)) (∫ x, phiK M Gm Ga Gb k x ∂Q)
  have h3 := abs_sub_le (∫ x, cutMass (M x.1 0) x.1 0 (Gm x.1 0) (arrowPath x.2.2 0) ∂(Qm m))
    (∫ x, phiK M Gm Ga Gb k x ∂Q) T
  linarith

end AhlbergHoffman.A2.PartD
