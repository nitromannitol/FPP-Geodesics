/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.FlowLaw
public import AhlbergHoffman.A2.Shape.Basic
public import AhlbergHoffman.A2.PartD.Infra.CommonPortmanteau

/-!
# Measure-theoretic facts on the empirical mixtures

Measurability of the empirical points, total mass of the mixtures, the lower bound of the mixture of a set
that contains almost every empirical point, and the identification of the `Ω`-marginal of a weak limit.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

open scoped ENNReal

namespace AhlbergHoffman.A2.PartD

theorem measurable_endsIccMix_empPoint (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hHm : ∀ x k, Measurable fun ω => H ω x k) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hBm : ∀ x y, Measurable fun ω => B ω x y) (k : ℤ × ℤ) :
    Measurable fun p : Config × (ℤ × ℤ) => empPoint H B p.1 (p.2 + k) := by
  refine measurable_from_prod_countable_left (fun u => ?_)
  have h1 : Measurable fun ω : Config => latticeShift (u + k) ω := measurable_latticeShift _
  have h2 : Measurable fun ω : Config => (fun x y => B ω (u + k + x) (u + k + y)) :=
    measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y => hBm _ _
  have h3 : Measurable fun ω : Config => (fun x => H ω (u + k + x) 1 - (u + k + x)) :=
    measurable_pi_iff.2 fun x => (hHm _ 1).sub measurable_const
  exact h1.prodMk (h2.prodMk h3)

theorem endsIccMix_card_ne_zero (N : ℕ) : ((boxFinset N).card : ℝ≥0∞) ≠ 0 := by
  have : (boxFinset N).Nonempty := ⟨0, by simp [boxFinset]⟩
  exact_mod_cast this.card_pos.ne'

theorem endsIccMix_apply_ge (P : Measure Config) [IsProbabilityMeasure P]
    (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y) (N : ℕ)
    (S : Set (Config × (ℤ × ℤ))) (hS : MeasurableSet S) (hq : (P.prod (uniformBox N)) S ≠ 0) (A : Set (Config × CocycleSpace))
    (hA : ∀ᵐ ω ∂P, ∀ u : ℤ × ℤ, empPoint H B ω u ∈ A) :
    1 ≤ empMixture P H hHm B hBm S hS N (pos_iff_ne_zero.2 hq) A := by
  set μ := P.prod (uniformBox N) with hμ
  have hqt : μ S ≠ ⊤ := measure_ne_top _ _
  have hA' : ∀ k ∈ boxFinset N, μ S ≤ ((μ.restrict S).map fun p : Config × (ℤ × ℤ) =>
      empPoint H B p.1 (p.2 + k)) A := by
    intro k hk
    have hae : ∀ᵐ p ∂μ, empPoint H B p.1 (p.2 + k) ∈ A :=
      (Measure.quasiMeasurePreserving_fst (μ := P) (ν := uniformBox N)).ae hA |>.mono
        fun p hp => hp _
    have hae' : ∀ᵐ p ∂μ.restrict S, empPoint H B p.1 (p.2 + k) ∈ A := ae_restrict_of_ae hae
    have h1 : (μ.restrict S) {p : Config × (ℤ × ℤ) | empPoint H B p.1 (p.2 + k) ∈ A} =
        μ S := by
      rw [← Measure.restrict_apply_univ S]
      exact measure_congr (ae_eq_univ.2 (ae_iff.1 hae'))
    rw [← h1]
    exact Measure.le_map_apply
      (measurable_endsIccMix_empPoint H hHm B hBm k).aemeasurable A
  unfold empMixture
  rw [Measure.smul_apply, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply]
  simp only [smul_eq_mul]
  have hsum : ((boxFinset N).card : ℝ≥0∞) * μ S ≤ ∑ k ∈ boxFinset N, ((μ.restrict S).map fun p :
      Config × (ℤ × ℤ) => empPoint H B p.1 (p.2 + k)) A := by
    calc ((boxFinset N).card : ℝ≥0∞) * μ S = ∑ k ∈ boxFinset N, μ S := by simp
      _ ≤ _ := Finset.sum_le_sum hA'
  have hcard := endsIccMix_card_ne_zero N
  have hcardt : ((boxFinset N).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h1 : (μ S)⁻¹ * (((boxFinset N).card : ℝ≥0∞)⁻¹ * (((boxFinset N).card : ℝ≥0∞) * μ S)) = 1 := by
    rw [← mul_assoc ((boxFinset N).card : ℝ≥0∞)⁻¹, ENNReal.inv_mul_cancel hcard hcardt, one_mul,
      ENNReal.inv_mul_cancel hq hqt]
  calc (1 : ℝ≥0∞) = _ := h1.symm
    _ ≤ _ := by gcongr

theorem endsIccMix_isProbabilityMeasure (P : Measure Config) [IsProbabilityMeasure P]
    (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y) (N : ℕ)
    (S : Set (Config × (ℤ × ℤ))) (hS : MeasurableSet S) (hq : (P.prod (uniformBox N)) S ≠ 0) :
    IsProbabilityMeasure (empMixture P H hHm B hBm S hS N (pos_iff_ne_zero.2 hq)) := by
  set μ := P.prod (uniformBox N) with hμ
  have hqt : μ S ≠ ⊤ := measure_ne_top _ _
  refine ⟨?_⟩
  unfold empMixture
  rw [Measure.smul_apply, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply]
  simp only [smul_eq_mul]
  have hk : ∀ k ∈ boxFinset N, ((μ.restrict S).map fun p : Config × (ℤ × ℤ) =>
      empPoint H B p.1 (p.2 + k)) Set.univ = μ S := by
    intro k hk
    rw [Measure.map_apply_of_aemeasurable
      (measurable_endsIccMix_empPoint H hHm B hBm k).aemeasurable MeasurableSet.univ]
    simp
  rw [Finset.sum_congr rfl hk]
  have hcard := endsIccMix_card_ne_zero N
  have hcardt : ((boxFinset N).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc ((boxFinset N).card : ℝ≥0∞)⁻¹,
    ENNReal.inv_mul_cancel hcard hcardt, one_mul, ENNReal.inv_mul_cancel hq hqt]

theorem endsIccMix_isProbabilityMeasure_of_limit {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μs : ℕ → Measure X) [∀ m, IsProbabilityMeasure (μs m)]
    (Q : Measure X)
    (hlim : ∀ f : BoundedContinuousFunction X ℝ,
      Tendsto (fun m => ∫ x, f x ∂(μs m)) atTop (𝓝 (∫ x, f x ∂Q))) : IsProbabilityMeasure Q := by
  have h := hlim (BoundedContinuousFunction.const X 1)
  simp only [BoundedContinuousFunction.const_apply, integral_const, probReal_univ, smul_eq_mul,
    mul_one] at h
  have h1 : Q.real univ = 1 := tendsto_nhds_unique tendsto_const_nhds h |>.symm
  refine ⟨?_⟩
  have : (Q univ).toReal = 1 := h1
  exact (ENNReal.toReal_eq_one_iff _).1 this

theorem endsIccMix_map_fst_eq {Ω Y : Type*} [TopologicalSpace Ω] [PolishSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P] {ν : ℕ → ProbabilityMeasure (Ω × Y)}
    {ν₀ : ProbabilityMeasure (Ω × Y)} (hν : Tendsto ν atTop (𝓝 ν₀))
    (hmarg : ∀ B : Set Ω, MeasurableSet B →
      Tendsto (fun m => (ν m : Measure (Ω × Y)) (Prod.fst ⁻¹' B)) atTop (𝓝 (P B))) :
    (ν₀ : Measure (Ω × Y)).map Prod.fst = P := by
  set ρ : Measure Ω := (ν₀ : Measure (Ω × Y)).map Prod.fst with hρ
  have : IsProbabilityMeasure ρ := inferInstance
  have hclosed : ∀ K : Set Ω, IsClosed K → P K ≤ ρ K := by
    intro K hK
    have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hν
      (hK.preimage (continuous_fst (X := Ω) (Y := Y)))
    rw [(hmarg K hK.measurableSet).limsup_eq] at h1
    rwa [hρ, Measure.map_apply measurable_fst hK.measurableSet]
  have hge : ∀ A : Set Ω, MeasurableSet A → P A ≤ ρ A := by
    intro A hA
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨K, hKA, hKc, hK⟩ := hA.exists_isClosed_lt_add (measure_ne_top P A)
      (show (ε : ℝ≥0∞) ≠ 0 by exact_mod_cast hε.ne')
    calc P A ≤ P K + ε := hK.le
      _ ≤ ρ K + ε := add_le_add_left (hclosed K hKc) _
      _ ≤ ρ A + ε := add_le_add_left (measure_mono hKA) _
  refine (Measure.ext fun A hA => ?_).symm
  refine le_antisymm (hge A hA) ?_
  have h1 := hge Aᶜ hA.compl
  rw [prob_compl_eq_one_sub hA, prob_compl_eq_one_sub hA] at h1
  have hρ1 : ρ A ≤ 1 := prob_le_one
  have hP1 : P A ≤ 1 := prob_le_one
  calc ρ A = 1 - (1 - ρ A) := (ENNReal.sub_sub_cancel ENNReal.one_ne_top hρ1).symm
    _ ≤ 1 - (1 - P A) := tsub_le_tsub_left h1 1
    _ = P A := ENNReal.sub_sub_cancel ENNReal.one_ne_top hP1

end AhlbergHoffman.A2.PartD
