/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Infra.FlowValue

public import AhlbergHoffman.A2.PartD.Route.Psi.Step1.Basic
public import AhlbergHoffman.A2.PartD.Route.Psi.Step4.Counting

/-!
# Atomlessness of the flow label
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal unitInterval

namespace AhlbergHoffman.A2.PartD

variable {Ωs : Set Config}

open Classical

/-- A measurable full set on which an almost sure property holds. -/
theorem na_exists_set (P : Measure Config) {p : Config → Prop} (h : ∀ᵐ ω ∂P, p ω) :
    ∃ G : Set Config, MeasurableSet G ∧ P Gᶜ = 0 ∧ ∀ ω ∈ G, p ω := by
  have h0 : P {ω | ¬ p ω} = 0 := ae_iff.1 h
  refine ⟨(toMeasurable P {ω | ¬ p ω})ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, ?_⟩
  · rw [compl_compl, measure_toMeasurable]; exact h0
  · intro ω hω
    by_contra hc
    exact hω (subset_toMeasurable _ _ hc)

/-- For a finite measurable `K₀` and `δ > 0`, some `k ≥ 1` has `P(K₀ > k) ≤ δ`. -/
theorem na_exists_tail_le (P : Measure Config) [IsProbabilityMeasure P] {K0 : Config → ℕ}
    (hK0 : Measurable K0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, 1 ≤ k ∧ P {ω | k < K0 ω} ≤ ENNReal.ofReal δ := by
  have hm : ∀ k : ℕ, MeasurableSet {ω | k < K0 ω} := fun k => hK0 (measurableSet_Ioi (a := k))
  have hanti : Antitone fun k : ℕ => {ω | k < K0 ω} := fun i j hij ω hω => lt_of_le_of_lt hij hω
  have ht := tendsto_measure_iInter_atTop (μ := P) (fun k => (hm k).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  have hempty : (⋂ k : ℕ, {ω | k < K0 ω}) = ∅ := by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
    exact ⟨K0 ω, le_rfl⟩
  rw [hempty, measure_empty] at ht
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal δ := ENNReal.ofReal_pos.2 hδ
  obtain ⟨k, hk1, hk2⟩ := ((ht.eventually (gt_mem_nhds hpos)).and (eventually_ge_atTop 1)).exists
  exact ⟨k, hk2, hk1.le⟩

/-- Open-set bound for events of the base configuration under the limit law. -/
theorem na_limit_fst_le (P : Measure Config) [IsProbabilityMeasure P]
    {νs : ℕ → ProbabilityMeasure (Config × FlowSpace)}
    (ν : ProbabilityMeasure (Config × FlowSpace)) (hν : Tendsto νs atTop (𝓝 ν))
    (hmarg : ∀ m, (νs m : Measure (Config × FlowSpace)).map Prod.fst = P) {B : Set Config}
    (hB : MeasurableSet B) :
    (ν : Measure (Config × FlowSpace)) {p | p.1 ∈ B} ≤ P B := by
  have hξ : Measurable fun ω : Config => if ω ∈ B then true else false :=
    Measurable.ite hB measurable_const measurable_const
  have hO : IsOpen {q : Bool × FlowSpace | q.1 = true} :=
    (isOpen_discrete ({true} : Set Bool)).preimage continuous_fst
  have key := measure_le_liminf_of_isOpen_label (Z := Bool) P hν hmarg hξ hO
  have hset : {p : Config × FlowSpace | ((if p.1 ∈ B then true else false), p.2) ∈
      {q : Bool × FlowSpace | q.1 = true}} = Prod.fst ⁻¹' B := by
    ext p; simp
  have hset' : {p : Config × FlowSpace | p.1 ∈ B} = Prod.fst ⁻¹' B := rfl
  rw [hset] at key
  rw [hset']
  refine key.trans ?_
  refine (liminf_le_limsup).trans (limsup_le_of_le (by isBoundedDefault)
    (Eventually.of_forall fun m => ?_))
  rw [← Measure.map_apply measurable_fst hB, hmarg m]

theorem noAtoms_flowLabel_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a : Plane →L[ℝ] ℝ} {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGm : IsCanonicalFamily P Gm (-a))
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {Ωs : Set Config} (hΩs : IsOmegaStar P Gm Ωs)
    (L : ℕ → ℕ) (νs : ℕ → ProbabilityMeasure (Config × FlowSpace))
    (hνs : ∀ m, ∃ h, (νs m : Measure (Config × FlowSpace)) = flowLaw P M Gm Ωs (L m) h)
    (ν : ProbabilityMeasure (Config × FlowSpace)) (hν : Tendsto νs atTop (𝓝 ν))
    (a0 b0 : Config → ℕ → ℤ × ℤ) (K0 : Config → ℕ)
    (ha0 : ∀ i, Measurable fun ω => a0 ω i) (hb0 : ∀ i, Measurable fun ω => b0 ω i)
    (hK0 : Measurable K0)
    (habK : ∀ᵐ ω ∂P, EndsCCW (Ga ω 0) (a0 ω) (Gb ω 0) ∧ EndsCCW (Ga ω 0) (b0 ω) (Gb ω 0) ∧
      EndsLT (Gm ω 0) (a0 ω) (b0 ω) ∧ ∀ k : ℕ, 1 ≤ k → K0 ω ≤ k →
        IsGoodRay (Gm ω 0) ω 0 k (a0 ω) ∧ IsGoodRay (Gm ω 0) ω 0 k (b0 ω))
    (Ψ : Config × FlowSpace → ℝ) (hΨm : Measurable Ψ)
    (hΨ : ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), FlowAgrees Gm Ga Gb Ψ p) :
    NullSingletonClass ((ν : Measure (Config × FlowSpace)).map Ψ) := by
  obtain ⟨hprob, hmarg0, -, -⟩ := flowLaw_stationary_tight_proof P hP M hM hGm hΩs
    (aemeasurable_flowN_proof P hP M hM hGm hΩs)
  have hmarg : ∀ m, (νs m : Measure (Config × FlowSpace)).map Prod.fst = P := fun m => by
    rw [(hνs m).choose_spec]; exact hmarg0 _
  obtain ⟨G, hGmeas, hG0, hGgood⟩ := na_exists_set P (p := fun ω =>
    ω ∈ Ωs ∧ IsMetricConfig ω ∧ (∀ x, Gm ω x ∈ rays ω x) ∧ (∀ x y, Coalesce (Gm ω x) (Gm ω y)) ∧
      (EndsCCW (Ga ω 0) (a0 ω) (Gb ω 0) ∧ EndsCCW (Ga ω 0) (b0 ω) (Gb ω 0) ∧
      EndsLT (Gm ω 0) (a0 ω) (b0 ω) ∧ ∀ k : ℕ, 1 ≤ k → K0 ω ≤ k →
        IsGoodRay (Gm ω 0) ω 0 k (a0 ω) ∧ IsGoodRay (Gm ω 0) ω 0 k (b0 ω)))
    (by
      filter_upwards [ae_isMetricConfig P hP, hGm.1.2.1, hGm.1.2.2.2, habK, hΩs.ae_mem] with ω h1 h2 h3 h4 hωs
      exact ⟨hωs, h1, h2, h3, h4⟩)
  have hGae : ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), p.1 ∈ G := by
    have h0 : (ν : Measure (Config × FlowSpace)) {p | p.1 ∈ Gᶜ} = 0 :=
      le_antisymm (hG0 ▸ na_limit_fst_le P ν hν hmarg hGmeas.compl) zero_le
    rw [ae_iff]
    simpa using h0
  have key : ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ α : ℝ,
      (ν : Measure (Config × FlowSpace)) {p | Ψ p ∈ Ioo (α - ε) (α + ε)} ≤
        P {ω | k < K0 ω} + ENNReal.ofReal (2 * ε * 4 ^ k) := by
    intro k hk ε hε α
    set A : Set Config := G ∩ {ω | K0 ω ≤ k} with hA
    have hAm : MeasurableSet A := hGmeas.inter (hK0 (measurableSet_Iic (a := k)))
    set ξ : Config → Step1Z := fun ω =>
      ((if ω ∈ A then true else false), (a0 ω (k - 1), a0 ω k), (b0 ω (k - 1), b0 ω k)) with hξdef
    have hξ : Measurable ξ :=
      (Measurable.ite hAm measurable_const measurable_const).prodMk
        (((ha0 (k - 1)).prodMk (ha0 k)).prodMk ((hb0 (k - 1)).prodMk (hb0 k)))
    set O : Set (Step1Z × FlowSpace) := {q | q.1.1 = true ∧
      step1FlowAt q.2 0 q.1.2.1 ∈ Ioo (α - ε) (α + ε) ∧
      step1FlowAt q.2 0 q.1.2.2 ∈ Ioo (α - ε) (α + ε)} with hOdef
    have hO : IsOpen O :=
      ((isOpen_discrete ({true} : Set Bool)).preimage (continuous_fst.comp continuous_fst)).inter
        ((isOpen_Ioo.preimage (step1_continuous_flowAt_label 0 fun z => z.2.1)).inter
          (isOpen_Ioo.preimage (step1_continuous_flowAt_label 0 fun z => z.2.2)))
    have hSm : MeasurableSet {p : Config × FlowSpace | (ξ p.1, p.2) ∈ O} :=
      (hξ.comp measurable_fst |>.prodMk measurable_snd) hO.measurableSet
    -- the bound at the finite levels
    have hlev : ∀ m, (νs m : Measure (Config × FlowSpace)) {p | (ξ p.1, p.2) ∈ O} ≤
        ENNReal.ofReal (2 * ε * 4 ^ k) := by
      intro m
      rw [(hνs m).choose_spec]
      unfold flowLaw
      rw [Measure.map_apply_of_aemeasurable (aemeasurable_flowN_proof P hP M hM hGm hΩs _) hSm]
      have hsub : (fun p : Config × (ℤ × ℤ) => (p.1, flowN M Gm Ωs (L m) p.1 p.2)) ⁻¹'
          {p : Config × FlowSpace | (ξ p.1, p.2) ∈ O} ⊆ Gᶜ ×ˢ univ ∪
          {p : Config × (ℤ × ℤ) | (0 : ℤ × ℤ) ∈ hitSet M Gm a0 b0 K0 k α ε (L m) p.1 p.2} := by
        rintro ⟨ω, U⟩ h
        by_cases hωG : ω ∈ G
        · right
          have h1 : (if ω ∈ A then true else false) = true := h.1
          have hωA : ω ∈ A := by
            by_contra hn
            simp only [hn, ite_false] at h1
            exact Bool.false_ne_true h1
          have hK : K0 ω ≤ k := hωA.2
          obtain ⟨hωs, hmet, hrays, hco, -, -, -, hgoodk⟩ := hGgood ω hωG
          obtain ⟨ga, gb⟩ := hgoodk k hk hK
          have ea := step1_flowValue_eq_cellMass M Gm hmet hωs
            (hco 0 0) ga hk (L m) U (le_refl k)
          have eb := step1_flowValue_eq_cellMass M Gm hmet hωs
            (hco 0 0) gb hk (L m) U (le_refl k)
          have h2 : (step1FlowAt (flowN M Gm Ωs (L m) ω U) 0 ((a0 ω) (k - 1), (a0 ω) k)) ∈ Ioo (α - ε) (α + ε) := h.2.1
          have h3 : (step1FlowAt (flowN M Gm Ωs (L m) ω U) 0 ((b0 ω) (k - 1), (b0 ω) k)) ∈ Ioo (α - ε) (α + ε) := h.2.2
          rw [ea] at h2
          rw [eb] at h3
          have h0 : (0 : ℤ × ℤ) ∈ cellBlock (L m) U 0 :=
            Finset.mem_image.2 ⟨0 - blockOrigin (L m) U 0, sub_blockOrigin_mem_boxFinset _ _ _, by abel⟩
          exact Finset.mem_filter.2 ⟨h0, by simpa [latticeShift_zero] using hK,
            by simpa [latticeShift_zero] using h2, by simpa [latticeShift_zero] using h3⟩
        · left
          exact ⟨hωG, mem_univ _⟩
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      have hz : (P.prod (uniformBox (L m))) (Gᶜ ×ˢ univ) = 0 := by
        rw [Measure.prod_prod, hG0, zero_mul]
      rw [hz, zero_add]
      exact (hitSet_card_le_proof P hP hGm M hM a0 b0 K0 ha0 hb0 hK0
        (by filter_upwards [habK] with ω h using h.2.2.2)
        (by filter_upwards [habK] with ω h using h.2.2.1) k hk α ε hε (L m)).2
    have hOlim : (ν : Measure (Config × FlowSpace)) {p | (ξ p.1, p.2) ∈ O} ≤
        ENNReal.ofReal (2 * ε * 4 ^ k) := by
      refine (measure_le_liminf_of_isOpen_label (Z := Step1Z) P hν hmarg hξ hO).trans ?_
      exact (liminf_le_limsup).trans (limsup_le_of_le (by isBoundedDefault)
        (Eventually.of_forall hlev))
    have hKle : (ν : Measure (Config × FlowSpace)) {p | k < K0 p.1} ≤ P {ω | k < K0 ω} :=
      na_limit_fst_le P ν hν hmarg (B := {ω | k < K0 ω}) (hK0 (measurableSet_Ioi (a := k)))
    calc (ν : Measure (Config × FlowSpace)) {p | Ψ p ∈ Ioo (α - ε) (α + ε)}
        ≤ (ν : Measure (Config × FlowSpace)) ({p | k < K0 p.1} ∪ {p | (ξ p.1, p.2) ∈ O}) := by
          refine measure_mono_ae ?_
          filter_upwards [hΨ, hGae] with p hp hpG hmem
          by_cases hK : K0 p.1 ≤ k
          · right
            have hpA : p.1 ∈ A := ⟨hpG, hK⟩
            obtain ⟨_, hmet, hrays, hco, hca, hcb, -, hgoodk⟩ := hGgood p.1 hpG
            obtain ⟨ga, gb⟩ := hgoodk k hk hK
            have hadj : ∀ g : ℕ → ℤ × ℤ, IsGoodRay (Gm p.1 0) p.1 0 k g →
                grid.Adj (g (k - 1)) (g k) := fun g hg => by
              have := hg.1.2.1 (k - 1)
              rwa [show k - 1 + 1 = k by omega] at this
            refine ⟨by simp [ξ, hpA], ?_, ?_⟩
            · show step1FlowAt p.2 0 (a0 p.1 (k - 1), a0 p.1 k) ∈ _
              unfold step1FlowAt
              simp only [hadj _ ga, dite_true]
              rw [hp 0 k (a0 p.1) ga hca k le_rfl ⟨_, hadj _ ga⟩ rfl]
              exact hmem
            · show step1FlowAt p.2 0 (b0 p.1 (k - 1), b0 p.1 k) ∈ _
              unfold step1FlowAt
              simp only [hadj _ gb, dite_true]
              rw [hp 0 k (b0 p.1) gb hcb k le_rfl ⟨_, hadj _ gb⟩ rfl]
              exact hmem
          · left
            exact not_le.1 hK
      _ ≤ (ν : Measure (Config × FlowSpace)) {p | k < K0 p.1} +
          (ν : Measure (Config × FlowSpace)) {p | (ξ p.1, p.2) ∈ O} := measure_union_le _ _
      _ ≤ _ := add_le_add hKle hOlim
  refine ⟨fun α => ?_⟩
  rw [Measure.map_apply hΨm (measurableSet_singleton α)]
  refine le_antisymm ?_ zero_le
  refine ENNReal.le_of_forall_pos_le_add fun e he _ => ?_
  have he' : (0 : ℝ) < (e : ℝ) / 2 := by
    have : (0 : ℝ) < e := NNReal.coe_pos.2 he
    positivity
  obtain ⟨k, hk1, hk⟩ := na_exists_tail_le P hK0 he'
  have hεpos : (0 : ℝ) < ((e : ℝ) / 2) / (2 * 4 ^ k) := by positivity
  have hmain := key k hk1 _ hεpos α
  have e2 : 2 * (((e : ℝ) / 2) / (2 * 4 ^ k)) * 4 ^ k = (e : ℝ) / 2 := by
    field_simp
  rw [e2] at hmain
  calc (ν : Measure (Config × FlowSpace)) (Ψ ⁻¹' {α})
      ≤ (ν : Measure (Config × FlowSpace)) {p | Ψ p ∈ Ioo (α - ((e : ℝ) / 2) / (2 * 4 ^ k))
          (α + ((e : ℝ) / 2) / (2 * 4 ^ k))} := by
        refine measure_mono fun p hp => ?_
        have hp' : Ψ p = α := hp
        simp only [mem_ofPred_eq, hp']
        constructor <;> linarith
    _ ≤ _ := hmain
    _ ≤ ENNReal.ofReal ((e : ℝ) / 2) + ENNReal.ofReal ((e : ℝ) / 2) := add_le_add hk le_rfl
    _ = 0 + e := by
        rw [← ENNReal.ofReal_add he'.le he'.le, add_halves, ENNReal.ofReal_coe_nnreal, zero_add]

end AhlbergHoffman.A2.PartD
