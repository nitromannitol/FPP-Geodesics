/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part2.DivGainAux2

/-!
# Helpers for P2-17: conditional probabilities of few raises and of no raise

From the posterior (P2-12, as `PostHyp`): for a finite set `E` of edges in the region and a measurable set
`A'`, the mass of `{env ∈ A'}` carrying fewer than `K` raises on `E` (resp. no raise on `E`) is controlled by
pointwise bounds on the posterior probabilities.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

/-- The conclusion of P2-12 at one site and radius. -/
def PostHyp (S : PertSetup μ D₀) (P : Measure Config) (Q : Measure TripleConfig) (k : ℤ) (R : ℕ) : Prop :=
  ∀ (I O : Finset Edge), (∀ e ∈ I, e ∈ S.region k R) → (∀ e ∈ O, e ∈ S.region k R) → Disjoint I O →
    ∀ A : Set Config, MeasurableSet A →
      Q {ω | S.env P k R ω ∈ A ∧ (∀ e ∈ I, S.ξ P e ω) ∧ ∀ e ∈ O, ¬ S.ξ P e ω} =
        ∫⁻ ω in S.env P k R ⁻¹' A,
          (∏ e ∈ I, ENNReal.ofReal (S.postProb P e (S.env P k R ω e))) *
            ∏ e ∈ O, ENNReal.ofReal (1 - S.postProb P e (S.env P k R ω e)) ∂Q

theorem measurable_postProb_env (S : PertSetup μ D₀) (P : Measure Config) (k : ℤ) (R : ℕ) (e : Edge) :
    Measurable fun ω : TripleConfig => S.postProb P e (S.env P k R ω e) := by
  have h1 : Measurable fun ω : TripleConfig => S.env P k R ω e :=
    (measurable_pi_apply e).comp (S.measurable_env P k R)
  unfold PertSetup.postProb
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le measurable_const h1

open Classical in
/-- **Few raises.** -/
theorem measure_few_raises_le (S : PertSetup μ D₀) (P : Measure Config) (hη : 0 < S.η)
    (Q : Measure TripleConfig) (k : ℤ) (R : ℕ) (hpost : PostHyp S P Q k R) (E : Finset Edge)
    (hE : ∀ e ∈ E, e ∈ S.region k R) (K : ℕ) (A : Set Config) (hA : MeasurableSet A) (c : ℝ)
    (hc : ∀ᵐ ω ∂Q, S.env P k R ω ∈ A →
      (K : ℝ) < ∑ e ∈ E, S.postProb P e (S.env P k R ω e) ∧
        (∑ e ∈ E, S.postProb P e (S.env P k R ω e)) /
          ((∑ e ∈ E, S.postProb P e (S.env P k R ω e)) - K) ^ 2 ≤ c) :
    Q (S.env P k R ⁻¹' A ∩ {ω | ((E.filter fun e => S.ξ P e ω).card) < K}) ≤
      ENNReal.ofReal c * Q (S.env P k R ⁻¹' A) := by
  classical
  have hmA : MeasurableSet (S.env P k R ⁻¹' A) := (S.measurable_env P k R) hA
  set T : Finset (Finset Edge) := E.powerset.filter fun I => I.card < K with hT
  have hset : S.env P k R ⁻¹' A ∩ {ω | ((E.filter fun e => S.ξ P e ω).card) < K} =
      ⋃ I ∈ T, {ω | S.env P k R ω ∈ A ∧ (∀ e ∈ I, S.ξ P e ω) ∧ ∀ e ∈ E \ I, ¬ S.ξ P e ω} := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_iUnion, hT, Finset.mem_filter,
      Finset.mem_powerset, exists_prop]
    constructor
    · rintro ⟨hA', hcard⟩
      refine ⟨E.filter fun e => S.ξ P e ω, ⟨Finset.filter_subset _ _, hcard⟩, hA', ?_, ?_⟩
      · intro e he; exact (Finset.mem_filter.1 he).2
      · intro e he
        have := Finset.mem_sdiff.1 he
        intro hξ
        exact this.2 (Finset.mem_filter.2 ⟨this.1, hξ⟩)
    · rintro ⟨I, ⟨hIE, hIc⟩, hA', h1, h2⟩
      refine ⟨hA', ?_⟩
      have : E.filter (fun e => S.ξ P e ω) = I := by
        ext e
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨heE, hξ⟩
          by_contra hI
          exact h2 e (Finset.mem_sdiff.2 ⟨heE, hI⟩) hξ
        · intro heI; exact ⟨hIE heI, h1 e heI⟩
      rw [this]; exact hIc
  have hmeas : ∀ I ∈ T, MeasurableSet {ω | S.env P k R ω ∈ A ∧ (∀ e ∈ I, S.ξ P e ω) ∧
      ∀ e ∈ E \ I, ¬ S.ξ P e ω} := by
    intro I _
    have h1 : MeasurableSet {ω | ∀ e ∈ I, S.ξ P e ω} := by
      have : {ω | ∀ e ∈ I, S.ξ P e ω} = ⋂ e ∈ I, {ω | S.ξ P e ω} := by ext; simp
      rw [this]; exact Finset.measurableSet_biInter _ fun e _ => S.measurableSet_ξ P e
    have h2 : MeasurableSet {ω | ∀ e ∈ E \ I, ¬ S.ξ P e ω} := by
      have : {ω | ∀ e ∈ E \ I, ¬ S.ξ P e ω} = ⋂ e ∈ E \ I, {ω | S.ξ P e ω}ᶜ := by ext; simp
      rw [this]; exact Finset.measurableSet_biInter _ fun e _ => (S.measurableSet_ξ P e).compl
    exact hmA.inter (h1.inter h2)
  have hdisj : Set.PairwiseDisjoint (↑T : Set (Finset Edge)) fun I =>
      {ω | S.env P k R ω ∈ A ∧ (∀ e ∈ I, S.ξ P e ω) ∧ ∀ e ∈ E \ I, ¬ S.ξ P e ω} := by
    intro I hI J hJ hIJ
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨-, h1, h2⟩ ⟨-, h3, h4⟩
    have hI' := (Finset.mem_powerset.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hI)).1)
    have hJ' := (Finset.mem_powerset.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hJ)).1)
    apply hIJ
    ext e
    constructor
    · intro heI
      by_contra heJ
      exact h4 e (Finset.mem_sdiff.2 ⟨hI' heI, heJ⟩) (h1 e heI)
    · intro heJ
      by_contra heI
      exact h2 e (Finset.mem_sdiff.2 ⟨hJ' heJ, heI⟩) (h3 e heJ)
  rw [hset, measure_biUnion_finset hdisj hmeas]
  have hterm : ∀ I ∈ T, Q {ω | S.env P k R ω ∈ A ∧ (∀ e ∈ I, S.ξ P e ω) ∧ ∀ e ∈ E \ I, ¬ S.ξ P e ω} =
      ∫⁻ ω in S.env P k R ⁻¹' A,
        (∏ e ∈ I, ENNReal.ofReal (S.postProb P e (S.env P k R ω e))) *
          ∏ e ∈ E \ I, ENNReal.ofReal (1 - S.postProb P e (S.env P k R ω e)) ∂Q := by
    intro I hI
    have hIE := Finset.mem_powerset.1 (Finset.mem_filter.1 hI).1
    exact hpost I (E \ I) (fun e he => hE e (hIE he)) (fun e he => hE e (Finset.mem_sdiff.1 he).1)
      Finset.disjoint_sdiff A hA
  rw [Finset.sum_congr rfl hterm]
  have hms : ∀ I ∈ T, Measurable fun ω : TripleConfig =>
      (∏ e ∈ I, ENNReal.ofReal (S.postProb P e (S.env P k R ω e))) *
        ∏ e ∈ E \ I, ENNReal.ofReal (1 - S.postProb P e (S.env P k R ω e)) := by
    intro I _
    refine (Finset.measurable_prod _ fun e _ => ?_).mul (Finset.measurable_prod _ fun e _ => ?_)
    · exact ENNReal.measurable_ofReal.comp (measurable_postProb_env S P k R e)
    · exact ENNReal.measurable_ofReal.comp (measurable_const.sub (measurable_postProb_env S P k R e))
  rw [← lintegral_finsetSum _ fun I hI => hms I hI]
  calc ∫⁻ ω in S.env P k R ⁻¹' A, ∑ I ∈ T,
        (∏ e ∈ I, ENNReal.ofReal (S.postProb P e (S.env P k R ω e))) *
          ∏ e ∈ E \ I, ENNReal.ofReal (1 - S.postProb P e (S.env P k R ω e)) ∂Q
      ≤ ∫⁻ ω in S.env P k R ⁻¹' A, ENNReal.ofReal c ∂Q := by
        refine lintegral_mono_ae ?_
        refine (ae_restrict_iff' hmA).2 ?_
        filter_upwards [hc] with ω hω hωA
        obtain ⟨hK, hle⟩ := hω hωA
        have h0 : ∀ e ∈ E, 0 ≤ S.postProb P e (S.env P k R ω e) := fun e _ => postProb_nonneg S P hη _ _
        have h1 : ∀ e ∈ E, S.postProb P e (S.env P k R ω e) ≤ 1 := fun e _ => postProb_le_one S P hη _ _
        have htail := poissonBinomial_tail_le E (fun e => S.postProb P e (S.env P k R ω e)) h0 h1 K hK
        have hconv : ∑ I ∈ T,
            (∏ e ∈ I, ENNReal.ofReal (S.postProb P e (S.env P k R ω e))) *
              ∏ e ∈ E \ I, ENNReal.ofReal (1 - S.postProb P e (S.env P k R ω e)) =
            ENNReal.ofReal (∑ I ∈ T, (∏ e ∈ I, S.postProb P e (S.env P k R ω e)) *
              ∏ e ∈ E \ I, (1 - S.postProb P e (S.env P k R ω e))) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          · refine Finset.sum_congr rfl fun I hI => ?_
            have hIE := Finset.mem_powerset.1 (Finset.mem_filter.1 hI).1
            rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun e he => h0 e (hIE he)),
              ENNReal.ofReal_prod_of_nonneg (fun e he => h0 e (hIE he)),
              ENNReal.ofReal_prod_of_nonneg (fun e he => sub_nonneg.2 (h1 e (Finset.mem_sdiff.1 he).1))]
          · intro I hI
            have hIE := Finset.mem_powerset.1 (Finset.mem_filter.1 hI).1
            exact mul_nonneg (Finset.prod_nonneg fun e he => h0 e (hIE he))
              (Finset.prod_nonneg fun e he => sub_nonneg.2 (h1 e (Finset.mem_sdiff.1 he).1))
        rw [hconv]
        refine ENNReal.ofReal_le_ofReal ((?_ : _ ≤ _).trans hle)
        have hT' : T = E.powerset.filter (fun A => (A.card : ℝ) < K) := by
          ext I; simp [hT]
        rw [hT']
        exact htail
    _ = ENNReal.ofReal c * Q (S.env P k R ⁻¹' A) := by
        rw [setLIntegral_const]

/-- **No raise.** -/
theorem measure_no_raise_le (S : PertSetup μ D₀) (P : Measure Config) (hη : 0 < S.η)
    (Q : Measure TripleConfig) (k : ℤ) (R : ℕ) (hpost : PostHyp S P Q k R) (E : Finset Edge)
    (hE : ∀ e ∈ E, e ∈ S.region k R) (A : Set Config) (hA : MeasurableSet A) (c : ℝ)
    (hc : ∀ᵐ ω ∂Q, S.env P k R ω ∈ A →
      Real.exp (-∑ e ∈ E, S.postProb P e (S.env P k R ω e)) ≤ c) :
    Q (S.env P k R ⁻¹' A ∩ {ω | ∀ e ∈ E, ¬ S.ξ P e ω}) ≤ ENNReal.ofReal c * Q (S.env P k R ⁻¹' A) := by
  classical
  have hmA : MeasurableSet (S.env P k R ⁻¹' A) := (S.measurable_env P k R) hA
  have h := hpost ∅ E (by simp) hE (Finset.disjoint_empty_left _) A hA
  have hset : S.env P k R ⁻¹' A ∩ {ω | ∀ e ∈ E, ¬ S.ξ P e ω} =
      {ω | S.env P k R ω ∈ A ∧ (∀ e ∈ (∅ : Finset Edge), S.ξ P e ω) ∧ ∀ e ∈ E, ¬ S.ξ P e ω} := by
    ext ω; simp
  rw [hset, h]
  calc ∫⁻ ω in S.env P k R ⁻¹' A,
        (∏ e ∈ (∅ : Finset Edge), ENNReal.ofReal (S.postProb P e (S.env P k R ω e))) *
          ∏ e ∈ E, ENNReal.ofReal (1 - S.postProb P e (S.env P k R ω e)) ∂Q
      ≤ ∫⁻ ω in S.env P k R ⁻¹' A, ENNReal.ofReal c ∂Q := by
        refine lintegral_mono_ae ?_
        refine (ae_restrict_iff' hmA).2 ?_
        filter_upwards [hc] with ω hω hωA
        have h1 : ∀ e ∈ E, S.postProb P e (S.env P k R ω e) ≤ 1 := fun e _ => postProb_le_one S P hη _ _
        simp only [Finset.prod_empty, one_mul]
        rw [← ENNReal.ofReal_prod_of_nonneg (fun e he => sub_nonneg.2 (h1 e he))]
        exact ENNReal.ofReal_le_ofReal
          ((prod_one_sub_le_exp_neg_sum E _ h1).trans (hω hωA))
    _ = _ := by rw [setLIntegral_const]

end AhlbergHoffman.Bigeo.Part2
