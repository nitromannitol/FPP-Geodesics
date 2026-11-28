/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.BoxAverages
public import AhlbergHoffman.A2.PartD.Route.FlowLaw
public import AhlbergHoffman.A2.Shape.Basic
public import AhlbergHoffman.Infra.WeakLimit

/-!
# Empirical cocycle mixtures: probability and marginals

The mixtures `Q_N^#` are probability measures, and their `Ω`-marginals
converge setwise to `P`, by stationarity in the offset and the `L¹` box ergodic theorem.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace AhlbergHoffman.A2.PartD

open AhlbergHoffman.A2

section Basic

variable {H : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {B : Config → ℤ × ℤ → ℤ × ℤ → ℝ}

theorem emp_measurable_shift (k : ℤ × ℤ) :
    Measurable fun p : Config × (ℤ × ℤ) => latticeShift (p.2 + k) p.1 :=
  measurable_from_prod_countable_left fun y => measurable_latticeShift (y + k)

theorem emp_measurable_empPoint (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hBm : ∀ x y, Measurable fun ω => B ω x y) (k : ℤ × ℤ) :
    Measurable fun p : Config × (ℤ × ℤ) => empPoint H B p.1 (p.2 + k) := by
  refine measurable_from_prod_countable_left fun u => ?_
  have hd : ∀ x : ℤ × ℤ, Measurable fun ω : Config => H ω (u + k + x) 1 - (u + k + x) := fun x =>
    (Measurable.of_discrete (f := fun z : ℤ × ℤ => z - (u + k + x))).comp (hHm _ 1)
  have hb : ∀ x y : ℤ × ℤ, Measurable fun ω : Config => B ω (u + k + x) (u + k + y) :=
    fun x y => hBm _ _
  exact (measurable_latticeShift (u + k)).prodMk
    ((Measurable.of_eval fun x => Measurable.of_eval fun y => hb x y).prodMk
      (Measurable.of_eval hd))

theorem emp_apply (P : Measure Config) [IsProbabilityMeasure P]
    (hHm : ∀ x k, Measurable fun ω => H ω x k) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    {S : Set (Config × (ℤ × ℤ))} (hS : MeasurableSet S) (N : ℕ) (hq : 0 < (P.prod (uniformBox N)) S) {A : Set (Config × CocycleSpace)}
    (hA : MeasurableSet A) :
    empMixture P H hHm B hBm S hS N hq A = ((P.prod (uniformBox N)) S)⁻¹ * (((boxFinset N).card : ℝ≥0∞)⁻¹ *
      ∑ k ∈ boxFinset N, (P.prod (uniformBox N))
        (S ∩ (fun p : Config × (ℤ × ℤ) => empPoint H B p.1 (p.2 + k)) ⁻¹' A)) := by
  unfold empMixture
  simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Measure.map_apply (emp_measurable_empPoint hHm hBm k) hA,
    Measure.restrict_apply ((emp_measurable_empPoint hHm hBm k) hA), Set.inter_comm]

theorem isProbabilityMeasure_empMixture_proof (P : Measure Config) [IsProbabilityMeasure P]
    (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (N : ℕ) {S : Set (Config × (ℤ × ℤ))} (hS : MeasurableSet S)
    (hq : 0 < (P.prod (uniformBox N)) S) : IsProbabilityMeasure (empMixture P H hHm B hBm S hS N hq) := by
  refine ⟨?_⟩
  rw [emp_apply P hHm hBm hS N hq MeasurableSet.univ]
  simp only [Set.preimage_univ, Set.inter_univ, Finset.sum_const, nsmul_eq_mul]
  have hc0 : ((boxFinset N).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (card_boxFinset_pos N).ne'
  have hct : ((boxFinset N).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← mul_assoc _ _ ((P.prod (uniformBox N)) S), ENNReal.inv_mul_cancel hc0 hct, one_mul,
    ENNReal.inv_mul_cancel hq.ne' (measure_ne_top _ _)]

/-- The average over `k ∈ K_N` of `F (θ_{U + k} ω)`. -/
noncomputable def empAvg (N : ℕ) (F : Config → ℝ) (p : Config × (ℤ × ℤ)) : ℝ :=
  ((boxFinset N).card : ℝ)⁻¹ * ∑ k ∈ boxFinset N, F (latticeShift (p.2 + k) p.1)

/-- The box average of `F` over `[-N, N]²`. -/
noncomputable def empBoxAvg (N : ℕ) (F : Config → ℝ) (ω : Config) : ℝ :=
  (∑ i ∈ Finset.Icc (-(N : ℤ)) N, ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
    F (latticeShift (i, j) ω)) / (2 * N + 1) ^ 2

theorem emp_measurable_empAvg {F : Config → ℝ} (hF : Measurable F) (N : ℕ) :
    Measurable (empAvg N F) :=
  Measurable.const_mul (Finset.measurable_sum _ fun k _ => hF.comp (emp_measurable_shift k)) _

theorem emp_measurable_empBoxAvg {F : Config → ℝ} (hF : Measurable F) (N : ℕ) :
    Measurable (empBoxAvg N F) :=
  Measurable.div_const (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    hF.comp (measurable_latticeShift (i, j))) _

theorem emp_abs_empAvg_le {F : Config → ℝ} {C : ℝ} (hF : ∀ ω, |F ω| ≤ C) (N : ℕ)
    (p : Config × (ℤ × ℤ)) : |empAvg N F p| ≤ C := by
  have hc : (0 : ℝ) < (boxFinset N).card := by exact_mod_cast card_boxFinset_pos N
  unfold empAvg
  rw [abs_mul, abs_of_pos (inv_pos.mpr hc), inv_mul_le_iff₀ hc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ boxFinset N, |F (latticeShift (p.2 + k) p.1)| ≤ ∑ _k ∈ boxFinset N, C :=
        Finset.sum_le_sum fun k _ => hF _
    _ = _ := by simp [mul_comm]

theorem emp_empAvg_eq (N : ℕ) (F : Config → ℝ) (ω : Config) (u : ℤ × ℤ) :
    empAvg N F (ω, u) = empBoxAvg N F (latticeShift u ω) := by
  unfold empAvg empBoxAvg
  have hcard : ((boxFinset N).card : ℝ) = (2 * N + 1) ^ 2 := by
    rw [card_boxFinset]; push_cast; ring
  rw [hcard, inv_mul_eq_div]
  congr 1
  unfold boxFinset
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  show F (latticeShift (u + (i, j)) ω) = F (latticeShift (i, j) (latticeShift u ω))
  rw [latticeShift_eq_shift, latticeShift_eq_shift, latticeShift_eq_shift]
  rw [Shape.shift_shift]

theorem emp_integral_empAvg_abs (P : Measure Config) [IsProbabilityMeasure P]
    (hP : IsTranslationInvariant P) {F : Config → ℝ} (hF : Measurable F) {C : ℝ}
    (hFb : ∀ ω, |F ω| ≤ C) (N : ℕ) (c : ℝ) :
    ∫ p, |empAvg N F p - c| ∂(P.prod (uniformBox N)) = ∫ ω, |empBoxAvg N F ω - c| ∂P := by
  have hmeas : Measurable fun p : Config × (ℤ × ℤ) => |empAvg N F p - c| :=
    continuous_abs.measurable.comp ((emp_measurable_empAvg hF N).sub_const c)
  have hint : Integrable (fun p : Config × (ℤ × ℤ) => |empAvg N F p - c|) (P.prod (uniformBox N)) :=
    Integrable.of_bound hmeas.aestronglyMeasurable (C + |c|)
      (Filter.Eventually.of_forall fun p => by
        simp only [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (by linarith [emp_abs_empAvg_le hFb N p]))
  rw [integral_prod_symm _ hint]
  have key : ∀ u : ℤ × ℤ, ∫ x, |empAvg N F (x, u) - c| ∂P = ∫ ω, |empBoxAvg N F ω - c| ∂P := by
    intro u
    have h1 : ∀ x, |empAvg N F (x, u) - c| = (fun ω => |empBoxAvg N F ω - c|) (latticeShift u x) :=
      fun x => by rw [emp_empAvg_eq]
    simp_rw [h1]
    have hm : Measurable fun ω => |empBoxAvg N F ω - c| :=
      continuous_abs.measurable.comp ((emp_measurable_empBoxAvg hF N).sub_const c)
    rw [← integral_map (measurable_latticeShift u).aemeasurable hm.aestronglyMeasurable,
      (hP u).map_eq]
  simp_rw [key]
  simp

theorem emp_toReal_eq (P : Measure Config) [IsProbabilityMeasure P]
    (hHm : ∀ x k, Measurable fun ω => H ω x k) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    {S : Set (Config × (ℤ × ℤ))} (hS : MeasurableSet S) (N : ℕ) (hq : 0 < (P.prod (uniformBox N)) S) {A : Set Config}
    (hA : MeasurableSet A) :
    (empMixture P H hHm B hBm S hS N hq (Prod.fst ⁻¹' A)).toReal =
      ((P.prod (uniformBox N)) S).toReal⁻¹ * ∫ p, S.indicator (1 : Config × (ℤ × ℤ) → ℝ) p *
        empAvg N (A.indicator (1 : Config → ℝ)) p ∂(P.prod (uniformBox N)) := by
  have hA' : MeasurableSet (Prod.fst ⁻¹' A : Set (Config × CocycleSpace)) := measurable_fst hA
  have hFm : Measurable (A.indicator (1 : Config → ℝ)) := measurable_one.indicator hA
  have hFb : ∀ ω, |A.indicator (1 : Config → ℝ) ω| ≤ 1 := fun ω => by
    by_cases h : ω ∈ A <;> simp [h]
  have hSm : Measurable (S.indicator (1 : Config × (ℤ × ℤ) → ℝ)) := measurable_one.indicator hS
  have hSb : ∀ p, |S.indicator (1 : Config × (ℤ × ℤ) → ℝ) p| ≤ 1 := fun p => by
    by_cases h : p ∈ S <;> simp [h]
  have hk : ∀ k ∈ boxFinset N, ((P.prod (uniformBox N)) (S ∩
      (fun p : Config × (ℤ × ℤ) => empPoint H B p.1 (p.2 + k)) ⁻¹' (Prod.fst ⁻¹' A))).toReal =
      ∫ p, S.indicator (1 : Config × (ℤ × ℤ) → ℝ) p * A.indicator (1 : Config → ℝ) (latticeShift (p.2 + k) p.1)
        ∂(P.prod (uniformBox N)) := by
    intro k _
    have hT : MeasurableSet (S ∩ (fun p : Config × (ℤ × ℤ) => empPoint H B p.1 (p.2 + k)) ⁻¹'
        (Prod.fst ⁻¹' A)) := hS.inter ((emp_measurable_empPoint hHm hBm k) hA')
    rw [← measureReal_def, ← integral_indicator_one hT]
    congr 1
    funext p
    by_cases h1 : p ∈ S <;> by_cases h2 : latticeShift (p.2 + k) p.1 ∈ A <;>
      simp [Set.indicator, h1, h2, empPoint]
  have hint : ∀ k ∈ boxFinset N, Integrable (fun p : Config × (ℤ × ℤ) =>
      S.indicator (1 : Config × (ℤ × ℤ) → ℝ) p * A.indicator (1 : Config → ℝ) (latticeShift (p.2 + k) p.1)) (P.prod (uniformBox N)) := by
    intro k _
    refine Integrable.of_bound (hSm.mul (hFm.comp (emp_measurable_shift k))).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |S.indicator (1 : Config × (ℤ × ℤ) → ℝ) p| * |A.indicator (1 : Config → ℝ) (latticeShift (p.2 + k) p.1)| ≤ 1 * 1 :=
          mul_le_mul (hSb p) (hFb _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  rw [emp_apply P hHm hBm hS N hq hA', ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_inv, ENNReal.toReal_sum (fun k _ => measure_ne_top _ _), ENNReal.toReal_natCast]
  congr 1
  have h2 : ∀ p : Config × (ℤ × ℤ), S.indicator (1 : Config × (ℤ × ℤ) → ℝ) p * empAvg N (A.indicator (1 : Config → ℝ)) p =
      ((boxFinset N).card : ℝ)⁻¹ * ∑ k ∈ boxFinset N,
        S.indicator (1 : Config × (ℤ × ℤ) → ℝ) p * A.indicator (1 : Config → ℝ) (latticeShift (p.2 + k) p.1) := fun p => by
    unfold empAvg
    rw [mul_left_comm, Finset.mul_sum]
  simp_rw [h2]
  rw [integral_const_mul, integral_finsetSum _ hint]
  rw [Finset.sum_congr rfl hk]

theorem emp_marginal_bound (P : Measure Config) [IsProbabilityMeasure P]
    (hP : IsTranslationInvariant P)
    (hHm : ∀ x k, Measurable fun ω => H ω x k) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    {S : Set (Config × (ℤ × ℤ))} (hS : MeasurableSet S) (N : ℕ)
    (hq : 0 < (P.prod (uniformBox N)) S) {A : Set Config} (hA : MeasurableSet A) :
    |(empMixture P H hHm B hBm S hS N hq (Prod.fst ⁻¹' A)).toReal - (P A).toReal| ≤
      ((P.prod (uniformBox N)) S).toReal⁻¹ *
        ∫ ω, |empBoxAvg N (A.indicator (1 : Config → ℝ)) ω - (P A).toReal| ∂P := by
  set μ : Measure (Config × (ℤ × ℤ)) := P.prod (uniformBox N) with hμ
  have hq' : 0 < (μ S).toReal := ENNReal.toReal_pos hq.ne' (measure_ne_top _ _)
  have hFm : Measurable (A.indicator (1 : Config → ℝ)) := measurable_one.indicator hA
  have hFb : ∀ ω, |A.indicator (1 : Config → ℝ) ω| ≤ 1 := fun ω => by
    by_cases h : ω ∈ A <;> simp [h]
  have hSm : Measurable (S.indicator (1 : Config × (ℤ × ℤ) → ℝ)) := measurable_one.indicator hS
  have hSb : ∀ p, |S.indicator (1 : Config × (ℤ × ℤ) → ℝ) p| ≤ 1 := fun p => by
    by_cases h : p ∈ S <;> simp [h]
  have hI : ∀ {f : Config × (ℤ × ℤ) → ℝ} {C : ℝ}, Measurable f → (∀ p, |f p| ≤ C) →
      Integrable f μ := fun {f C} hf hC =>
    Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun p => by
      simpa [Real.norm_eq_abs] using hC p)
  set c0 := (P A).toReal with hc0
  have hint1 : Integrable (fun p => S.indicator (1 : Config × (ℤ × ℤ) → ℝ) p *
      empAvg N (A.indicator (1 : Config → ℝ)) p) μ := by
    refine hI (C := 1) (hSm.mul (emp_measurable_empAvg hFm N)) fun p => ?_
    rw [abs_mul]
    calc _ ≤ (1 : ℝ) * 1 :=
          mul_le_mul (hSb p) (emp_abs_empAvg_le hFb N p) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hb : ∫ p, S.indicator (1 : Config × (ℤ × ℤ) → ℝ) p * c0 ∂μ = (μ S).toReal * c0 := by
    rw [integral_mul_const, integral_indicator_one hS, measureReal_def]
  have hint2 : Integrable (fun p => S.indicator (1 : Config × (ℤ × ℤ) → ℝ) p * c0) μ :=
    hI (C := |c0|) (hSm.mul measurable_const) fun p => by
      rw [abs_mul]
      calc _ ≤ (1 : ℝ) * |c0| := mul_le_mul_of_nonneg_right (hSb p) (abs_nonneg _)
        _ = |c0| := one_mul _
  have hdiff : (empMixture P H hHm B hBm S hS N hq (Prod.fst ⁻¹' A)).toReal - c0 = (μ S).toReal⁻¹ *
      ∫ p, S.indicator (1 : Config × (ℤ × ℤ) → ℝ) p *
        (empAvg N (A.indicator (1 : Config → ℝ)) p - c0) ∂μ := by
    simp_rw [mul_sub]
    rw [integral_sub hint1 hint2, hb, emp_toReal_eq P hHm hBm hS N hq hA, mul_sub,
      ← mul_assoc, inv_mul_cancel₀ hq'.ne', one_mul]
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hq')]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hq').le
  rw [← emp_integral_empAvg_abs P hP hFm hFb N c0]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg ?_ ?_ ?_)
  · exact Filter.Eventually.of_forall fun p => abs_nonneg _
  · refine hI (C := 1 + |c0|) ?_ fun p => ?_
    · exact continuous_abs.measurable.comp ((emp_measurable_empAvg hFm N).sub_const c0)
    · rw [abs_abs]
      exact (abs_sub _ _).trans (by linarith [emp_abs_empAvg_le hFb N p])
  · refine Filter.Eventually.of_forall fun p => ?_
    beta_reduce
    rw [abs_mul]
    calc _ ≤ 1 * |empAvg N (A.indicator (1 : Config → ℝ)) p - c0| :=
          mul_le_mul_of_nonneg_right (hSb p) (abs_nonneg _)
      _ = _ := one_mul _

theorem tendsto_empMixture_marginal_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hHm : ∀ x k, Measurable fun ω => H ω x k) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hBm : ∀ x y, Measurable fun ω => B ω x y) (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (S : ℕ → Set (Config × (ℤ × ℤ)))
    (hS : ∀ m, MeasurableSet (S m)) {qs : ℝ} (hqs : 0 < qs)
    (hq : ∀ m, ENNReal.ofReal qs ≤ (P.prod (uniformBox (L m))) (S m)) :
    ∀ B' : Set Config, MeasurableSet B' → Tendsto (fun m =>
      (empMixture P H hHm B hBm (S m) (hS m) (L m) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq m))) (Prod.fst ⁻¹' B')) atTop
      (𝓝 (P B')) := by
  intro B' hB'
  have hFm : Measurable (B'.indicator (1 : Config → ℝ)) := measurable_one.indicator hB'
  have hFb : ∀ ω, |B'.indicator (1 : Config → ℝ) ω| ≤ 1 := fun ω => by
    by_cases h : ω ∈ B' <;> simp [h]
  have hmean : ∫ ω, B'.indicator (1 : Config → ℝ) ω ∂P = (P B').toReal := by
    rw [integral_indicator_one hB', measureReal_def]
  have ha := tendsto_integral_abs_latticeSquareAverage_sub P hP.ergodic hFm hFb
  rw [hmean] at ha
  have ha' : Tendsto (fun m => ∫ ω, |empBoxAvg (L m) (B'.indicator (1 : Config → ℝ)) ω -
      (P B').toReal| ∂P) atTop (𝓝 0) := ha.comp hL
  have hq' : ∀ m, qs ≤ ((P.prod (uniformBox (L m))) (S m)).toReal := fun m => by
    have := ENNReal.toReal_mono (measure_ne_top _ _) (hq m)
    rwa [ENNReal.toReal_ofReal hqs.le] at this
  have hbound : ∀ m, |(empMixture P H hHm B hBm (S m) (hS m) (L m) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq m)) (Prod.fst ⁻¹' B')).toReal - (P B').toReal| ≤
      qs⁻¹ * ∫ ω, |empBoxAvg (L m) (B'.indicator (1 : Config → ℝ)) ω - (P B').toReal| ∂P :=
    fun m => by
      have hpos : 0 < (P.prod (uniformBox (L m))) (S m) :=
        lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hqs) (hq m)
      refine (emp_marginal_bound P hP.ergodic.1 hHm hBm (hS m) (L m) hpos hB').trans ?_
      refine mul_le_mul_of_nonneg_right (inv_anti₀ hqs (hq' m)) ?_
      exact integral_nonneg fun ω => abs_nonneg _
  have hreal : Tendsto (fun m =>
      (empMixture P H hHm B hBm (S m) (hS m) (L m) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq m)) (Prod.fst ⁻¹' B')).toReal) atTop (𝓝 (P B').toReal) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun m => abs_nonneg _) (fun m => ?_) (by simpa using ha'.const_mul qs⁻¹)
    exact hbound m
  have hfin : ∀ m, empMixture P H hHm B hBm (S m) (hS m) (L m) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq m)) (Prod.fst ⁻¹' B') ≠ ⊤ := fun m => by
    have := isProbabilityMeasure_empMixture_proof P H hHm B hBm (L m) (hS m)
      (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hqs) (hq m))
    exact measure_ne_top _ _
  exact (ENNReal.tendsto_toReal_iff hfin (measure_ne_top _ _)).mp hreal

end Basic

end AhlbergHoffman.A2.PartD
