/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.Psi.Step4.NoAtoms
public import AhlbergHoffman.A2.PartD.Route.Psi.Bracketing.Geometry
public import AhlbergHoffman.A2.PartD.Route.Psi.CellAverages
public import AhlbergHoffman.A2.PartD.Route.Psi.Measurability
public import AhlbergHoffman.A2.PartD.Route.Psi.CutOrder
public import AhlbergHoffman.A2.PartD.Route.CylinderMax
public import AhlbergHoffman.A2.PartD.Route.FlowLaw
public import AhlbergHoffman.A2.PartC.SectorAux.Basic

/-!
# Support of the flow label

The first conjunct of the support-and-mean statement: a label `Ψ` agreeing with the flow along good rays of the
gap is carried by `[c_a, c_b]` under every weak limit of the flow laws.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal unitInterval

namespace AhlbergHoffman.A2.PartD

/-- The coded good rays at the root `x`: the code `Q` has a cylinder maximum inside the gap. -/
def supCode (Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (gmax : ℤ × ℤ → List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ)
    (x : ℤ × ℤ) (Q : List (ℤ × ℤ)) (ω : Config) : Prop :=
  1 ≤ Q.length ∧ (cyl ω x Q).Nonempty ∧ Q ≠ pathPrefix (Gm ω x) Q.length ∧
    EndsCCW (Ga ω x) (gmax x Q ω) (Gb ω x)

theorem sup_cellMass_le_avgLT (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (E g h : ℕ → ℤ × ℤ) (N : ℕ) (ω : Config) (U : ℤ × ℤ) (hgh : EndsLT E g h) :
    cellMass M E N ω U 0 g ≤
      (∑ k ∈ boxFinset N, cutMassLT (M ω (blockOrigin N U 0 + k)) ω (blockOrigin N U 0 + k) E h) /
        ((boxFinset N).card : ℝ) := by
  unfold cellMass
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ => ?_) (Nat.cast_nonneg _)
  unfold cutMass cutMassLT
  have hsub : {x | x ∈ rays ω (blockOrigin N U 0 + k) ∧ EndsLE E x g} ⊆
      {x | x ∈ rays ω (blockOrigin N U 0 + k) ∧ EndsLT E x h} :=
    fun x hx => ⟨hx.1, EndsLE.trans_endsLT hx.2 hgh⟩
  exact_mod_cast (M ω (blockOrigin N U 0 + k)).apply_mono hsub

theorem flowLabel_support (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    (hGm : IsCanonicalFamily P Gm (-a))
    (hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x))
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {Ωs : Set Config} (hΩs : IsOmegaStar P Gm Ωs)
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (νs : ℕ → ProbabilityMeasure (Config × FlowSpace))
    (hνs : ∀ m, ∃ h, (νs m : Measure (Config × FlowSpace)) = flowLaw P M Gm Ωs (L m) h)
    (ν : ProbabilityMeasure (Config × FlowSpace)) (hν : Tendsto νs atTop (𝓝 ν))
    (Ψ : Config × FlowSpace → ℝ) (hΨm : Measurable Ψ)
    (hΨ : ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), FlowAgrees Gm Ga Gb Ψ p) :
    ((ν : Measure (Config × FlowSpace)).map Ψ)
        (Icc (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)
          (∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P))ᶜ = 0 := by
  classical
  obtain ⟨gmax, hgm, hgmax⟩ := exists_measurable_cylMax_proof P hP hGm
  obtain ⟨hprob, hmarg0, -, -⟩ := flowLaw_stationary_tight_proof P hP M hM hGm hΩs
    (aemeasurable_flowN_proof P hP M hM hGm hΩs)
  have hmarg : ∀ m, (νs m : Measure (Config × FlowSpace)).map Prod.fst = P := fun m => by
    rw [(hνs m).choose_spec]; exact hmarg0 _
  set ca : ℝ := ∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P with hca
  set cb : ℝ := ∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P with hcb
  have hcodes : ∀ᵐ ω ∂P, ∃ Q, supCode Ga Gb Gm gmax 0 Q ω := by
    filter_upwards [ae_exists_code_bracket P hP hab hGa hGb hGm gmax hgmax, hne] with ω hbr hn
    obtain ⟨h, hh, hJh⟩ := hn 0
    obtain ⟨Q, h1, h2, h3, h4, -⟩ := (hbr 0 h hh hJh).1
    exact ⟨Q, h1, h2, h3, h4⟩
  obtain ⟨G, hGmeas, hG0, hGgood⟩ := na_exists_set P (p := fun ω =>
    ω ∈ Ωs ∧ IsMetricConfig ω ∧ (∀ x, Gm ω x ∈ rays ω x) ∧ (∀ x y, Coalesce (Gm ω x) (Gm ω y)) ∧
      EndsCCW (Gm ω 0) (Ga ω 0) (Gb ω 0) ∧
      (∀ (v : ℤ × ℤ) (Q : List (ℤ × ℤ)), (cyl ω v Q).Nonempty →
        Q ≠ pathPrefix (Gm ω v) Q.length →
        gmax v Q ω ∈ cyl ω v Q ∧ ∀ g ∈ cyl ω v Q, EndsLE (Gm ω v) g (gmax v Q ω)) ∧
      ∃ Q, supCode Ga Gb Gm gmax 0 Q ω)
    (by
      filter_upwards [ae_isMetricConfig P hP, hGm.1.2.1, hGm.1.2.2.2, hΩs.ae_mem,
        ae_endsCCW_neg_left_gap P hP hab hGa hGb hGm, hgmax, hcodes] with ω h1 h2 h3 h4 h5 h6 h7
      exact ⟨h4, h1, h2, h3, h5 0, h6, h7⟩)
  have hGae : ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), p.1 ∈ G := by
    have h0 : (ν : Measure (Config × FlowSpace)) {p | p.1 ∈ Gᶜ} = 0 :=
      le_antisymm (hG0 ▸ na_limit_fst_le P ν hν hmarg hGmeas.compl) zero_le
    rw [ae_iff]
    simpa using h0
  have hend := tendsto_measure_cellAverage_endpoints
  have key : ∀ (Q : List (ℤ × ℤ)) (δ : ℝ), 0 < δ →
      (ν : Measure (Config × FlowSpace)) {p | ((((if p.1 ∈ {ω | supCode Ga Gb Gm gmax 0 Q ω} then true
          else false), ((gmax 0 Q p.1 (Q.length - 1), gmax 0 Q p.1 Q.length),
          (gmax 0 Q p.1 (Q.length - 1), gmax 0 Q p.1 Q.length))) : Step1Z), p.2) ∈
        {q : Step1Z × FlowSpace | q.1.1 = true ∧
          step1FlowAt q.2 0 q.1.2.1 ∈ (Icc (ca - δ) (cb + δ))ᶜ}} = 0 := by
    intro Q δ hδ
    set A : Set Config := {ω | supCode Ga Gb Gm gmax 0 Q ω} with hA
    have hAm : MeasurableSet A := by
      have h1 := measurableSet_code Gm (fun x k =>
        (measurable_pi_apply k).comp ((measurable_pi_apply x).comp hGm.1.1)) 0 Q
      have h2 := PartA.measurableSet_endsCCW ((measurable_pi_apply 0).comp hGa.1.1)
        (measurable_pi_iff.2 (hgm 0 Q)) ((measurable_pi_apply 0).comp hGb.1.1)
      convert h1.inter h2 using 1
      ext ω
      simp only [hA, supCode, mem_inter_iff, mem_ofPred_eq, and_assoc, Function.comp_apply]
    set ξ : Config → Step1Z := fun ω =>
      ((if ω ∈ A then true else false), (gmax 0 Q ω (Q.length - 1), gmax 0 Q ω Q.length),
        (gmax 0 Q ω (Q.length - 1), gmax 0 Q ω Q.length)) with hξdef
    have hξ : Measurable ξ :=
      (Measurable.ite hAm measurable_const measurable_const).prodMk
        (((hgm 0 Q _).prodMk (hgm 0 Q _)).prodMk ((hgm 0 Q _).prodMk (hgm 0 Q _)))
    set O : Set (Step1Z × FlowSpace) := {q | q.1.1 = true ∧
      step1FlowAt q.2 0 q.1.2.1 ∈ (Icc (ca - δ) (cb + δ))ᶜ} with hOdef
    have hO : IsOpen O :=
      ((isOpen_discrete ({true} : Set Bool)).preimage (continuous_fst.comp continuous_fst)).inter
        (isClosed_Icc.isOpen_compl.preimage (step1_continuous_flowAt_label 0 fun z => z.2.1))
    have hSm : MeasurableSet {p : Config × FlowSpace | (ξ p.1, p.2) ∈ O} :=
      (hξ.comp measurable_fst |>.prodMk measurable_snd) hO.measurableSet
    set s : ℕ → ℝ≥0∞ := fun N =>
      (P.prod (uniformBox N)) {p : Config × (ℤ × ℤ) |
        cellMass M (Gm p.1 0) N p.1 p.2 0 (Ga p.1 0) < ca - δ} +
      (P.prod (uniformBox N)) {p : Config × (ℤ × ℤ) |
        cb + δ < (∑ k ∈ boxFinset N, cutMassLT (M p.1 (blockOrigin N p.2 0 + k)) p.1
          (blockOrigin N p.2 0 + k) (Gm p.1 0) (Gb p.1 0)) / ((boxFinset N).card : ℝ)} with hs
    have hlev : ∀ m, (νs m : Measure (Config × FlowSpace)) {p | (ξ p.1, p.2) ∈ O} ≤ s (L m) := by
      intro m
      rw [(hνs m).choose_spec]
      unfold flowLaw
      rw [Measure.map_apply_of_aemeasurable (aemeasurable_flowN_proof P hP M hM hGm hΩs _) hSm]
      have hsub : (fun p : Config × (ℤ × ℤ) => (p.1, flowN M Gm Ωs (L m) p.1 p.2)) ⁻¹'
          {p : Config × FlowSpace | (ξ p.1, p.2) ∈ O} ⊆ Gᶜ ×ˢ univ ∪
          ({p : Config × (ℤ × ℤ) | cellMass M (Gm p.1 0) (L m) p.1 p.2 0 (Ga p.1 0) < ca - δ} ∪
          {p : Config × (ℤ × ℤ) |
            cb + δ < (∑ k ∈ boxFinset (L m), cutMassLT (M p.1 (blockOrigin (L m) p.2 0 + k)) p.1
              (blockOrigin (L m) p.2 0 + k) (Gm p.1 0) (Gb p.1 0)) / ((boxFinset (L m)).card : ℝ)}) := by
        rintro ⟨ω, U⟩ h
        by_cases hωG : ω ∈ G
        · right
          have h1 : (if ω ∈ A then true else false) = true := h.1
          have hωA : ω ∈ A := by
            by_contra hn
            simp only [hn, ite_false] at h1
            exact Bool.false_ne_true h1
          obtain ⟨hωs, hmet, hrays, hco, hord, hmx, -⟩ := hGgood ω hωG
          have hQ : supCode Ga Gb Gm gmax 0 Q ω := hωA
          have hm := hmx 0 Q hQ.2.1 hQ.2.2.1
          have hgood := isGoodRay_of_isMax hQ.2.2.1 hm.1 hm.2
          have hflow := step1_flowValue_eq_cellMass M Gm hmet hωs
            (hco 0 0) hgood hQ.1 (L m) U (le_refl _)
          have hsp := PartC.endsCCW_interval_split hord hQ.2.2.2
          have hlo := cellMass_mono M (Gm ω 0) (L m) ω U 0 (Or.inr (Or.inr hsp.1) : EndsLE _ _ _)
          have hhi := sup_cellMass_le_avgLT M (Gm ω 0) (gmax 0 Q ω) (Gb ω 0) (L m) ω U
            (Or.inr hsp.2)
          have h2 : step1FlowAt (flowN M Gm Ωs (L m) ω U) 0
              (gmax 0 Q ω (Q.length - 1), gmax 0 Q ω Q.length) ∈ (Icc (ca - δ) (cb + δ))ᶜ := h.2
          rw [hflow] at h2
          simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at h2
          rcases h2 with h2 | h2
          · left; exact lt_of_le_of_lt hlo h2
          · right; exact lt_of_lt_of_le h2 hhi
        · left
          exact ⟨hωG, mem_univ _⟩
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      have hz : (P.prod (uniformBox (L m))) (Gᶜ ×ˢ univ) = 0 := by
        rw [Measure.prod_prod, hG0, zero_mul]
      rw [hz, zero_add]
      exact measure_union_le _ _
    have hs0 : Tendsto (fun m => s (L m)) atTop (𝓝 0) := by
      have h := ((hend P hP hGa hGb hGm M hM hδ).1.add (hend P hP hGa hGb hGm M hM hδ).2)
      rw [add_zero] at h
      exact h.comp hL
    have hOlim := measure_le_liminf_of_isOpen_label (Z := Step1Z) P hν hmarg hξ hO
    have hle : atTop.liminf (fun m => (νs m : Measure (Config × FlowSpace))
        {p | (ξ p.1, p.2) ∈ O}) ≤ atTop.liminf (fun m => s (L m)) :=
      liminf_le_liminf (Eventually.of_forall hlev)
    rw [hs0.liminf_eq] at hle
    exact le_antisymm (hOlim.trans hle) zero_le
  have hall : ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), ∀ (Q : List (ℤ × ℤ)) (j : ℕ),
      ¬ ((((if p.1 ∈ {ω | supCode Ga Gb Gm gmax 0 Q ω} then true else false),
          ((gmax 0 Q p.1 (Q.length - 1), gmax 0 Q p.1 Q.length),
          (gmax 0 Q p.1 (Q.length - 1), gmax 0 Q p.1 Q.length))) : Step1Z), p.2) ∈
        {q : Step1Z × FlowSpace | q.1.1 = true ∧
          step1FlowAt q.2 0 q.1.2.1 ∈ (Icc (ca - 1 / ((j : ℝ) + 1)) (cb + 1 / ((j : ℝ) + 1)))ᶜ} :=
    ae_all_iff.2 fun Q => ae_all_iff.2 fun j =>
      measure_eq_zero_iff_ae_notMem.1 (key Q _ (by positivity))
  have hae : ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), Ψ p ∈ Icc ca cb := by
    filter_upwards [hall, hΨ, hGae] with p hp hfa hpG
    obtain ⟨-, -, -, -, -, hmx, Q, hQ⟩ := hGgood p.1 hpG
    have hm := hmx 0 Q hQ.2.1 hQ.2.2.1
    have hgood := isGoodRay_of_isMax hQ.2.2.1 hm.1 hm.2
    have hadj : grid.Adj (gmax 0 Q p.1 (Q.length - 1)) (gmax 0 Q p.1 Q.length) := by
      have := hgood.1.2.1 (Q.length - 1)
      rwa [show Q.length - 1 + 1 = Q.length by have := hQ.1; omega] at this
    have hΨeq : step1FlowAt p.2 0 (gmax 0 Q p.1 (Q.length - 1), gmax 0 Q p.1 Q.length) = Ψ p := by
      unfold step1FlowAt
      rw [dite_eq_left hadj]
      exact hfa 0 Q.length _ hgood hQ.2.2.2 Q.length le_rfl ⟨_, hadj⟩ rfl
    have hmem : ∀ j : ℕ, Ψ p ∈ Icc (ca - 1 / ((j : ℝ) + 1)) (cb + 1 / ((j : ℝ) + 1)) := by
      intro j
      by_contra hn
      refine hp Q j ⟨?_, ?_⟩
      · simp [hQ]
      · show step1FlowAt p.2 0 (gmax 0 Q p.1 (Q.length - 1), gmax 0 Q p.1 Q.length) ∈ _
        rw [hΨeq]; exact hn
    constructor
    · by_contra hn
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 hn))
      have := (hmem j).1
      linarith
    · by_contra hn
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 hn))
      have := (hmem j).2
      linarith
  rw [Measure.map_apply hΨm measurableSet_Icc.compl]
  exact ae_iff.1 hae

end AhlbergHoffman.A2.PartD
