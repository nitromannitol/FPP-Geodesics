/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.FlowLaw
public import AhlbergHoffman.A2.PartD.Route.LimitSelection
public import AhlbergHoffman.A2.PartD.Route.CodedRays
public import AhlbergHoffman.A2.PartD.Route.CutMassMeasurable
public import AhlbergHoffman.A2.PartD.Route.MetricEventMeasurable

/-!
# The cell-mass identity for the empirical mixtures

The cell-averaged mass of the end of `h` against the mixture
`Q_N^#` equals the integral of the cut mass of the end of the arrow path.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartD

theorem mixFlow_measurable_arrowPath_zero :
    Measurable fun d : ℤ × ℤ → ℤ × ℤ => (arrowPath d 0 : ℕ → ℤ × ℤ) := by
  refine measurable_pi_iff.2 fun k => ?_
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have h : (fun d : ℤ × ℤ → ℤ × ℤ => arrowPath d 0 (k + 1)) =
        fun d => arrowPath d 0 k + d (arrowPath d 0 k) := by
      funext d
      simp only [arrowPath, Function.iterate_succ_apply']
    rw [h]
    refine ih.add ?_
    have hev : Measurable fun q : (ℤ × ℤ → ℤ × ℤ) × (ℤ × ℤ) => q.1 q.2 :=
      measurable_from_prod_countable_left fun y => measurable_pi_apply y
    exact hev.comp (measurable_id.prodMk ih)

theorem mixFlow_measurable_empPoint (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hHm : ∀ x k, Measurable fun ω => H ω x k) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hBm : ∀ x y, Measurable fun ω => B ω x y) (k : ℤ × ℤ) :
    Measurable fun p : Config × (ℤ × ℤ) => empPoint H B p.1 (p.2 + k) := by
  refine measurable_from_prod_countable_left (f := fun p : Config × (ℤ × ℤ) => empPoint H B p.1 (p.2 + k)) fun u => ?_
  show Measurable fun ω => empPoint H B ω (u + k)
  refine (AhlbergHoffman.A2.measurable_latticeShift _).prodMk (Measurable.prodMk ?_ ?_)
  · exact measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y => hBm _ _
  · exact measurable_pi_iff.2 fun x => (hHm _ 1).sub measurable_const

theorem mixFlow_arrowPath_shift (H : ℤ × ℤ → ℕ → ℤ × ℤ)
    (hA : ∀ x, arrowPath (fun y => H y 1 - y) x = H x) (u : ℤ × ℤ) :
    arrowPath (fun x => H (u + x) 1 - (u + x)) 0 = fun j => H u j - u := by
  have key : ∀ j, arrowPath (fun x => H (u + x) 1 - (u + x)) 0 j + u =
      arrowPath (fun y => H y 1 - y) u j := by
    intro j
    induction j with
    | zero => simp [arrowPath]
    | succ j ih =>
      simp only [arrowPath, Function.iterate_succ_apply'] at ih ⊢
      rw [← ih]
      set y := (fun y => y + (H (u + y) 1 - (u + y)))^[j] 0
      simp only [add_comm u y]
      abel
  funext j
  have := key j
  rw [hA] at this
  rw [← this]; abel

/-- **The flow identity in the mixture.** -/
theorem integral_cellMass_eq_integral_empMixture_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a : Plane →L[ℝ] ℝ}
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGm : IsCanonicalFamily P Gm (-a))
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u)) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω)) (N : ℕ)
    {S : Set (Config × (ℤ × ℤ))} (hS : MeasurableSet S) (hSN : S ⊆ univ ×ˢ ↑(boxFinset N))
    (hq : 0 < (P.prod (uniformBox N)) S) :
    ((P.prod (uniformBox N)) S).toReal⁻¹ *
        ∫ p in S, cellMass M (Gm p.1 0) N p.1 p.2 0 (H p.1 0) ∂(P.prod (uniformBox N)) =
      ∫ x, cutMass (M x.1 0) x.1 0 (Gm x.1 0) (arrowPath x.2.2 0) ∂(empMixture P H hHm B hBm S hS N hq) := by
  classical
  set μ : Measure (Config × (ℤ × ℤ)) := P.prod (uniformBox N) with hμ
  have hGmm : ∀ x k, Measurable fun ω => Gm ω x k := fun x k =>
    (measurable_pi_apply k).comp ((measurable_pi_apply x).comp hGm.1.1)
  -- the measurable version of the integrand
  let F : Config × CocycleSpace → ℝ := fun x =>
    ({p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1}.indicator
      fun p => cutMass (M p.1 0) p.1 0 (Gm p.1 0) p.2) (x.1, arrowPath x.2.2 0)
  have hFm : Measurable F :=
    (measurable_cutMass_indicator_metric M hM hGmm 0).comp
      (measurable_fst.prodMk (mixFlow_measurable_arrowPath_zero.comp measurable_snd.snd))
  have hFeq : ∀ x : Config × CocycleSpace, IsMetricConfig x.1 →
      F x = cutMass (M x.1 0) x.1 0 (Gm x.1 0) (arrowPath x.2.2 0) := fun x hx => by
    simp only [F]
    exact indicator_of_mem (show (x.1, arrowPath x.2.2 0) ∈ {p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1} from hx) _
  have hFb : ∀ x, |F x| ≤ 1 := fun x => by
    simp only [F, indicator]
    split_ifs
    · rw [abs_of_nonneg (cutMass_nonneg _ _ _ _ _)]; exact cutMass_le_one _ _ _ _ _
    · simp
  have hφm := mixFlow_measurable_empPoint H hHm B hBm
  set ν := μ.restrict S with hν
  have hcpos : (0 : ℝ) < ((boxFinset N).card : ℝ) := by exact_mod_cast card_boxFinset_pos N
  -- the right side as an average of integrals against `ν`
  have hmet_shift : ∀ (k : ℤ × ℤ) (p : Config × (ℤ × ℤ)), IsMetricConfig p.1 →
      IsMetricConfig (empPoint H B p.1 (p.2 + k)).1 := fun k p hp =>
    AhlbergHoffman.A2.PartC.isMetricConfig_latticeShift hp _
  have hmetμ : ∀ᵐ p ∂μ, IsMetricConfig p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_isMetricConfig P hP)
  have hmetν : ∀ᵐ p ∂ν, IsMetricConfig p.1 := ae_restrict_of_ae hmetμ
  have hae : ∀ k : ℤ × ℤ, ∀ᵐ x ∂(ν.map fun p => empPoint H B p.1 (p.2 + k)), IsMetricConfig x.1 := by
    intro k
    rw [ae_map_iff (hφm k).aemeasurable]
    · filter_upwards [hmetν] with p hp using hmet_shift k p hp
    · exact (measurableSet_isMetricConfig_proof).preimage measurable_fst
  have hmap : ∀ k : ℤ × ℤ, ∫ x, cutMass (M x.1 0) x.1 0 (Gm x.1 0) (arrowPath x.2.2 0)
      ∂(ν.map fun p => empPoint H B p.1 (p.2 + k)) = ∫ p, F (empPoint H B p.1 (p.2 + k)) ∂ν := by
    intro k
    rw [← integral_map (hφm k).aemeasurable hFm.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hae k] with x hx using (hFeq x hx).symm
  have hint : ∀ k : ℤ × ℤ, Integrable (fun p => F (empPoint H B p.1 (p.2 + k))) ν := fun k =>
    Integrable.of_bound ((hFm.comp (hφm k)).aestronglyMeasurable) 1
      (Eventually.of_forall fun p => by simpa using hFb _)
  have hD130 := ae_cellMass_eq_avg_shift_proof P hP hGm M hM H hH
  have hpt : ∀ᵐ p ∂ν, cellMass M (Gm p.1 0) N p.1 p.2 0 (H p.1 0) =
      ((boxFinset N).card : ℝ)⁻¹ * ∑ k ∈ boxFinset N, F (empPoint H B p.1 (p.2 + k)) := by
    have h1 : ∀ᵐ ω ∂P, IsMetricConfig ω ∧ IsAllRootFamily ω (H ω) ∧ IsBusemann ω (H ω 0) (B ω) ∧
        ∀ (N : ℕ) (U : ℤ × ℤ), U ∈ boxFinset N →
          cellMass M (Gm ω 0) N ω U 0 (H ω 0) = ((boxFinset N).card : ℝ)⁻¹ *
            ∑ k ∈ boxFinset N, cutMass (M (latticeShift (U + k) ω) 0) (latticeShift (U + k) ω) 0
              (Gm (latticeShift (U + k) ω) 0) (fun j => H ω (U + k) j - (U + k)) := by
      filter_upwards [ae_isMetricConfig P hP, hH, hBH, hD130] with ω h1 h2 h3 h4
      exact ⟨h1, h2.1, h3, h4⟩
    have h2 : ∀ᵐ p ∂μ, IsMetricConfig p.1 ∧ IsAllRootFamily p.1 (H p.1) ∧
        IsBusemann p.1 (H p.1 0) (B p.1) ∧ ∀ (N : ℕ) (U : ℤ × ℤ), U ∈ boxFinset N →
          cellMass M (Gm p.1 0) N p.1 U 0 (H p.1 0) = ((boxFinset N).card : ℝ)⁻¹ *
            ∑ k ∈ boxFinset N, cutMass (M (latticeShift (U + k) p.1) 0) (latticeShift (U + k) p.1) 0
              (Gm (latticeShift (U + k) p.1) 0) (fun j => H p.1 (U + k) j - (U + k)) :=
      Measure.quasiMeasurePreserving_fst.ae h1
    filter_upwards [ae_restrict_of_ae h2, ae_restrict_mem hS] with p hp hpS
    obtain ⟨hmet, hroot, hbus, h130⟩ := hp
    have hU : p.2 ∈ boxFinset N := by
      have := hSN hpS
      exact_mod_cast (Set.mem_prod.1 this).2
    rw [h130 N p.2 hU]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hFeq _ (hmet_shift k p hmet)]
    have hrec := (isRecovering_of_isAllRootFamily_proof hmet hroot hbus).2.2.2.2.2
    exact congrArg (fun g => cutMass (M (latticeShift (p.2 + k) p.1) 0) (latticeShift (p.2 + k) p.1) 0
      (Gm (latticeShift (p.2 + k) p.1) 0) g) (mixFlow_arrowPath_shift _ hrec (p.2 + k)).symm
  have hL : ∫ p in S, cellMass M (Gm p.1 0) N p.1 p.2 0 (H p.1 0) ∂μ =
      ((boxFinset N).card : ℝ)⁻¹ * ∑ k ∈ boxFinset N, ∫ p, F (empPoint H B p.1 (p.2 + k)) ∂ν := by
    rw [← integral_finsetSum _ fun k _ => hint k, ← integral_const_mul]
    exact integral_congr_ae hpt
  have hR : ∫ x, cutMass (M x.1 0) x.1 0 (Gm x.1 0) (arrowPath x.2.2 0) ∂(empMixture P H hHm B hBm S hS N hq) =
      (((P.prod (uniformBox N)) S)⁻¹).toReal * (((boxFinset N).card : ℝ≥0∞)⁻¹.toReal *
        ∑ k ∈ boxFinset N, ∫ p, F (empPoint H B p.1 (p.2 + k)) ∂ν) := by
    unfold empMixture
    rw [integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul]
    rw [integral_finsetSum_measure]
    · rw [Finset.sum_congr rfl fun k _ => hmap k]
    · intro k _
      have hF : Integrable F (ν.map fun p => empPoint H B p.1 (p.2 + k)) :=
        (integrable_map_measure hFm.aestronglyMeasurable (hφm k).aemeasurable).2 (hint k)
      refine hF.congr ?_
      filter_upwards [hae k] with x hx using hFeq x hx
  rw [hR, hL, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_natCast]

end AhlbergHoffman.A2.PartD
