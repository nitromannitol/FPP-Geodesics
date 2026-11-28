/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # The probabilistic core of the collection proposition

The rewards `Y_w = (u_w − a_w)_+` are functions of the observations `𝒢`. A
reward-maximizing chain is chosen from the observations (ties broken by a fixed order) and
its zero-reward sites are omitted. For every chain `Γ` a route is given whose corrected
cost satisfies, pathwise,
  `−B ≤ ∑_{e ∈ route Γ} K_e + ∑_{w ∈ Γ} (−u_w + V_w + K'_w)`,
where `B` is the endpoint calibration error, `K_e` the ordinary corridor costs, `V_w` the
charged attachments and `K'_w` the uncharged connectors of the test at `w`. The charge `a_w`
is the conditional expectation of `V_w` given the observations, and the ordinary costs keep
their unconditional means. Then `E G ≤ E B + Λ C_c + Λ' C_t`, where `Λ, Λ'` bound the route
length and the number of chain sites. This is the selection-and-conditioning argument of
the proposition; the route and its pathwise inequality are the physical inputs.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Access

section Selection

variable {Ω ι : Type*}

/-- The value of a chain. -/
def chainValue (Y : ι → Ω → ℝ) (Γ : Finset ι) (ω : Ω) : ℝ := ∑ w ∈ Γ, Y w ω

/-- The indices (in the fixed enumeration of the chain family) of the maximizing chains. -/
def maxIndices (chains : Finset (Finset ι)) (Y : ι → Ω → ℝ) (ω : Ω) : Finset (Fin chains.card) :=
  Finset.univ.filter fun i => ∀ j,
    chainValue Y (chains.equivFin.symm j) ω ≤ chainValue Y (chains.equivFin.symm i) ω

theorem maxIndices_nonempty (chains : Finset (Finset ι)) (hne : chains.Nonempty)
    (Y : ι → Ω → ℝ) (ω : Ω) : (maxIndices chains Y ω).Nonempty := by
  obtain ⟨Γ, hΓ, hmax⟩ := Finset.exists_max_image chains (fun Γ => chainValue Y Γ ω) hne
  refine ⟨chains.equivFin ⟨Γ, hΓ⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j => ?_⟩⟩
  simp only [Equiv.symm_apply_apply]
  exact hmax _ (chains.equivFin.symm j).2

/-- The first maximizing index. -/
def firstMaxIndex (chains : Finset (Finset ι)) (hne : chains.Nonempty) (Y : ι → Ω → ℝ) (ω : Ω) :
    Fin chains.card :=
  (maxIndices chains Y ω).min' (maxIndices_nonempty chains hne Y ω)

/-- The first maximizing chain in the fixed enumeration of the finite chain family. -/
def firstMaxChain (chains : Finset (Finset ι)) (hne : chains.Nonempty) (Y : ι → Ω → ℝ) (ω : Ω) :
    Finset ι :=
  (chains.equivFin.symm (firstMaxIndex chains hne Y ω) : Finset ι)

theorem firstMaxChain_mem (chains : Finset (Finset ι)) (hne : chains.Nonempty) (Y : ι → Ω → ℝ)
    (ω : Ω) : firstMaxChain chains hne Y ω ∈ chains :=
  Subtype.mem _

theorem le_chainValue_firstMaxChain (chains : Finset (Finset ι)) (hne : chains.Nonempty)
    (Y : ι → Ω → ℝ) (ω : Ω) {Γ : Finset ι} (hΓ : Γ ∈ chains) :
    chainValue Y Γ ω ≤ chainValue Y (firstMaxChain chains hne Y ω) ω := by
  have hmem := Finset.min'_mem (maxIndices chains Y ω) (maxIndices_nonempty chains hne Y ω)
  have h := (Finset.mem_filter.1 hmem).2 (chains.equivFin ⟨Γ, hΓ⟩)
  simp only [Equiv.symm_apply_apply] at h
  exact h

/-- The selected chain with its zero-reward sites omitted. -/
def selectedChain (chains : Finset (Finset ι)) (hne : chains.Nonempty) (Y : ι → Ω → ℝ) (ω : Ω) :
    Finset ι :=
  (firstMaxChain chains hne Y ω).filter fun w => 0 < Y w ω

theorem selectedChain_mem (chains : Finset (Finset ι)) (hne : chains.Nonempty)
    (hsub : ∀ Γ ∈ chains, ∀ Γ' ⊆ Γ, Γ' ∈ chains) (Y : ι → Ω → ℝ) (ω : Ω) :
    selectedChain chains hne Y ω ∈ chains :=
  hsub _ (firstMaxChain_mem chains hne Y ω) _ (Finset.filter_subset _ _)

end Selection

section Measurability

variable {Ω ι : Type*} {𝒢 : MeasurableSpace Ω}

theorem measurableSet_firstMaxIndex_eq (chains : Finset (Finset ι)) (hne : chains.Nonempty)
    {Y : ι → Ω → ℝ} (hY : ∀ w, Measurable[𝒢] (Y w)) (i : Fin chains.card) :
    MeasurableSet[𝒢] {ω | firstMaxIndex chains hne Y ω = i} := by
  have hsum (Δ : Finset ι) : Measurable[𝒢] (chainValue Y Δ) :=
    Finset.measurable_sum _ fun w _ => hY w
  have hmax (k : Fin chains.card) : MeasurableSet[𝒢] {ω | k ∈ maxIndices chains Y ω} := by
    simp only [maxIndices, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (hsum _) (hsum _)
  have heq : {ω | firstMaxIndex chains hne Y ω = i} =
      {ω | i ∈ maxIndices chains Y ω} ∩
        ⋂ k ∈ (Finset.univ.filter fun k : Fin chains.card => k < i),
          {ω | k ∈ maxIndices chains Y ω}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff, Finset.mem_filter,
      Finset.mem_univ, true_and, firstMaxIndex]
    constructor
    · intro h
      refine ⟨h ▸ Finset.min'_mem _ _, fun k hk hkmem => ?_⟩
      have hle := Finset.min'_le _ k hkmem
      rw [h] at hle
      exact absurd hk (not_lt.2 hle)
    · rintro ⟨hi, hmin⟩
      refine le_antisymm (Finset.min'_le _ _ hi) ?_
      by_contra hlt
      push Not at hlt
      exact hmin _ hlt (Finset.min'_mem _ _)
  rw [heq]
  exact (hmax i).inter (Finset.measurableSet_biInter _ fun k _ => (hmax k).compl)

theorem measurableSet_firstMaxChain_eq (chains : Finset (Finset ι)) (hne : chains.Nonempty)
    {Y : ι → Ω → ℝ} (hY : ∀ w, Measurable[𝒢] (Y w)) (Γ : Finset ι) :
    MeasurableSet[𝒢] {ω | firstMaxChain chains hne Y ω = Γ} := by
  by_cases hΓ : Γ ∈ chains
  · have : {ω | firstMaxChain chains hne Y ω = Γ} =
        {ω | firstMaxIndex chains hne Y ω = chains.equivFin ⟨Γ, hΓ⟩} := by
      ext ω
      simp only [mem_ofPred_eq, firstMaxChain]
      constructor
      · intro h
        rw [← Equiv.symm_apply_eq]
        exact Subtype.ext h
      · intro h
        rw [h, Equiv.symm_apply_apply]
    rw [this]
    exact measurableSet_firstMaxIndex_eq chains hne hY _
  · have : {ω | firstMaxChain chains hne Y ω = Γ} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h
      exact hΓ (h ▸ firstMaxChain_mem chains hne Y ω)
    rw [this]
    exact MeasurableSet.empty

theorem measurableSet_mem_selectedChain (chains : Finset (Finset ι)) (hne : chains.Nonempty)
    {Y : ι → Ω → ℝ} (hY : ∀ w, Measurable[𝒢] (Y w)) (w : ι) :
    MeasurableSet[𝒢] {ω | w ∈ selectedChain chains hne Y ω} := by
  have heq : {ω | w ∈ selectedChain chains hne Y ω} =
      ⋃ Γ ∈ chains.filter (w ∈ ·), {ω | firstMaxChain chains hne Y ω = Γ} ∩ {ω | 0 < Y w ω} := by
    ext ω
    simp only [selectedChain, Finset.mem_filter, mem_ofPred_eq, mem_iUnion, mem_inter_iff,
      exists_prop]
    constructor
    · rintro ⟨hw, hpos⟩
      exact ⟨_, ⟨firstMaxChain_mem chains hne Y ω, hw⟩, rfl, hpos⟩
    · rintro ⟨Γ, ⟨-, hw⟩, hΓ, hpos⟩
      exact ⟨hΓ ▸ hw, hpos⟩
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun Γ _ =>
    (measurableSet_firstMaxChain_eq chains hne hY Γ).inter (measurableSet_lt measurable_const (hY w))

theorem measurableSet_filter_pos_eq {Y : ι → Ω → ℝ} (hY : ∀ w, Measurable[𝒢] (Y w))
    (Δ Γ : Finset ι) : MeasurableSet[𝒢] {ω | Δ.filter (fun w => 0 < Y w ω) = Γ} := by
  have heq : {ω | Δ.filter (fun w => 0 < Y w ω) = Γ} =
      ⋂ w ∈ Δ ∪ Γ, {ω | (w ∈ Δ ∧ 0 < Y w ω) ↔ w ∈ Γ} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, Finset.ext_iff, Finset.mem_filter]
    constructor
    · intro h w _
      exact h w
    · intro h w
      by_cases hw : w ∈ Δ ∪ Γ
      · exact h w hw
      · rw [Finset.mem_union, not_or] at hw
        simp only [hw.1, hw.2, false_and]
  rw [heq]
  refine Finset.measurableSet_biInter _ fun w _ => ?_
  by_cases hΔ : w ∈ Δ <;> by_cases hΓ : w ∈ Γ
  · simp only [hΔ, hΓ, true_and, iff_true]
    exact measurableSet_lt measurable_const (hY w)
  · simp only [hΔ, hΓ, true_and, iff_false]
    exact (measurableSet_lt measurable_const (hY w)).compl
  · simp only [hΔ, hΓ, false_and, iff_true, ofPred_false]
    exact MeasurableSet.empty
  · simp only [hΔ, hΓ, false_and, iff_self, ofPred_true]
    exact MeasurableSet.univ

theorem measurableSet_selectedChain_eq (chains : Finset (Finset ι)) (hne : chains.Nonempty)
    {Y : ι → Ω → ℝ} (hY : ∀ w, Measurable[𝒢] (Y w)) (Γ : Finset ι) :
    MeasurableSet[𝒢] {ω | selectedChain chains hne Y ω = Γ} := by
  have heq : {ω | selectedChain chains hne Y ω = Γ} =
      ⋃ Δ ∈ chains, {ω | firstMaxChain chains hne Y ω = Δ} ∩
        {ω | Δ.filter (fun w => 0 < Y w ω) = Γ} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, exists_prop, selectedChain]
    constructor
    · intro h
      exact ⟨_, firstMaxChain_mem chains hne Y ω, rfl, h⟩
    · rintro ⟨Δ, -, hΔ, h⟩
      rw [hΔ]
      exact h
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun Δ _ =>
    (measurableSet_firstMaxChain_eq chains hne hY Δ).inter (measurableSet_filter_pos_eq hY Δ Γ)

end Measurability

section Core

variable {Ω ι κ : Type*}

theorem setIntegral_indicator_sum [MeasurableSpace Ω] {Q : Measure Ω} {α : Type*} (s : Finset α) (A : α → Set Ω)
    (hA : ∀ x, MeasurableSet (A x)) (f : α → Ω → ℝ) (hf : ∀ x, Integrable (f x) Q) :
    ∫ ω, ∑ x ∈ s, (A x).indicator (f x) ω ∂Q = ∑ x ∈ s, ∫ ω in A x, f x ω ∂Q := by
  rw [integral_finsetSum _ fun x _ => (hf x).indicator (hA x)]
  exact Finset.sum_congr rfl fun x _ => integral_indicator (hA x)

/-- **The probabilistic core of the collection proposition**. The
rewards `Y_w = (u_w − a_w)_+` are functions of the observations `𝒢`. Almost surely, every
chain of positive-reward sites has a route whose corrected cost is bounded below by the
endpoint error `−B`; the charged attachments `V_w` have conditional means at most the charges
`a_w`, and the ordinary costs keep bounded conditional means. Then the expected maximal chain
reward is integrable and at most `E B + Λ C_c + Λ' C_t`, where `Λ, Λ'` bound the route
lengths and the numbers of chain sites. -/
theorem collection_core {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] (h𝒢 : 𝒢 ≤ mΩ) (sites : Finset ι) (chains : Finset (Finset ι)) (hne : chains.Nonempty)
    (hsites : ∀ Γ ∈ chains, Γ ⊆ sites) (hsub : ∀ Γ ∈ chains, ∀ Γ' ⊆ Γ, Γ' ∈ chains)
    (edges : Finset κ) (route : Finset ι → Finset κ) (hedges : ∀ Γ ∈ chains, route Γ ⊆ edges)
    {Λ Λ' : ℕ} (hlen : ∀ Γ ∈ chains, (route Γ).card ≤ Λ) (hcard : ∀ Γ ∈ chains, Γ.card ≤ Λ')
    (u a V Kt : ι → Ω → ℝ) (Ke : κ → Ω → ℝ) (B : Ω → ℝ)
    (hu : ∀ w, Measurable[𝒢] (u w)) (ha : ∀ w, Measurable[𝒢] (a w))
    (hpath : ∀ᵐ ω ∂Q, ∀ Γ ∈ chains, (∀ w ∈ Γ, a w ω < u w ω) →
      -B ω ≤ ∑ e ∈ route Γ, Ke e ω + ∑ w ∈ Γ, (-u w ω + V w ω + Kt w ω))
    (hVi : ∀ w, Integrable (V w) Q) (hai : ∀ w, Integrable (a w) Q)
    (hV : ∀ w A, MeasurableSet[𝒢] A → ∫ ω in A, V w ω ∂Q ≤ ∫ ω in A, a w ω ∂Q)
    (hKei : ∀ e, Integrable (Ke e) Q) {Cc : ℝ}
    (hKe : ∀ e A, MeasurableSet[𝒢] A → ∫ ω in A, Ke e ω ∂Q ≤ Cc * (Q A).toReal)
    (hKti : ∀ w, Integrable (Kt w) Q) {Ct : ℝ}
    (hKt : ∀ w A, MeasurableSet[𝒢] A → ∫ ω in A, Kt w ω ∂Q ≤ Ct * (Q A).toReal)
    (hBi : Integrable B Q) (hCc : 0 ≤ Cc) (hCt : 0 ≤ Ct) :
    Integrable (fun ω => chains.sup' hne
        (fun Γ => chainValue (fun w ω => max (u w ω - a w ω) 0) Γ ω)) Q ∧
      ∫ ω, chains.sup' hne (fun Γ => chainValue (fun w ω => max (u w ω - a w ω) 0) Γ ω) ∂Q ≤
        ∫ ω, B ω ∂Q + Λ * Cc + Λ' * Ct := by
  set Y : ι → Ω → ℝ := fun w ω => max (u w ω - a w ω) 0 with hY_def
  have hYm : ∀ w, Measurable[𝒢] (Y w) := fun w => ((hu w).sub (ha w)).max measurable_const
  set Γs : Ω → Finset ι := fun ω => selectedChain chains hne Y ω with hΓs
  have hΓs_mem : ∀ ω, Γs ω ∈ chains := fun ω => selectedChain_mem chains hne hsub Y ω
  -- the events
  let Ae : κ → Set Ω := fun e => {ω | e ∈ route (Γs ω)}
  let Aw : ι → Set Ω := fun w => {ω | w ∈ Γs ω}
  have hAe : ∀ e, MeasurableSet[𝒢] (Ae e) := by
    intro e
    have heq : Ae e = ⋃ Γ ∈ chains.filter (fun Γ => e ∈ route Γ), {ω | Γs ω = Γ} := by
      ext ω
      simp only [Ae, mem_ofPred_eq, mem_iUnion, Finset.mem_filter, exists_prop]
      exact ⟨fun h => ⟨_, ⟨hΓs_mem ω, h⟩, rfl⟩, fun ⟨Γ, ⟨_, h⟩, hΓ⟩ => hΓ ▸ h⟩
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun Γ _ => measurableSet_selectedChain_eq chains hne hYm Γ
  have hAw : ∀ w, MeasurableSet[𝒢] (Aw w) := fun w => measurableSet_mem_selectedChain chains hne hYm w
  -- the pointwise bound
  set R : Ω → ℝ := fun ω => B ω + ∑ e ∈ edges, (Ae e).indicator (Ke e) ω +
    ∑ w ∈ sites, (Aw w).indicator (fun ω => V w ω - a w ω + Kt w ω) ω with hR
  have hG_eq : ∀ ω, chains.sup' hne (fun Γ => chainValue Y Γ ω) = chainValue Y (Γs ω) ω := by
    intro ω
    refine le_antisymm (Finset.sup'_le _ _ fun Γ hΓ => ?_)
      (Finset.le_sup' (f := fun Γ => chainValue Y Γ ω) (hΓs_mem ω))
    refine (le_chainValue_firstMaxChain chains hne Y ω hΓ).trans (le_of_eq ?_)
    show chainValue Y (firstMaxChain chains hne Y ω) ω =
      chainValue Y (selectedChain chains hne Y ω) ω
    unfold chainValue selectedChain
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs with h
    · rfl
    · exact le_antisymm (not_lt.1 h) (le_max_right _ _)
  have hpoint : ∀ᵐ ω ∂Q, chains.sup' hne (fun Γ => chainValue Y Γ ω) ≤ R ω := by
    filter_upwards [hpath] with ω hpathω
    rw [hG_eq ω]
    have hY_eq : chainValue Y (Γs ω) ω = ∑ w ∈ Γs ω, (u w ω - a w ω) := by
      unfold chainValue
      refine Finset.sum_congr rfl fun w hw => ?_
      have hpos : 0 < Y w ω := (Finset.mem_filter.1 hw).2
      exact max_eq_left (le_of_lt (lt_of_lt_of_le hpos (le_of_eq (max_eq_left_iff.2
        (by by_contra h; push Not at h; simp only [hY_def, max_eq_right h.le, lt_irrefl] at hpos)))))
    have hp := hpathω _ (hΓs_mem ω) fun w hw => by
      have hpos : 0 < Y w ω := (Finset.mem_filter.1 hw).2
      by_contra h
      push Not at h
      simp only [hY_def, max_eq_right (sub_nonpos.2 h), lt_irrefl] at hpos
    have he : ∑ e ∈ route (Γs ω), Ke e ω = ∑ e ∈ edges, (Ae e).indicator (Ke e) ω := by
      rw [← Finset.sum_subset (hedges _ (hΓs_mem ω)) (fun e _ he => by
        simp only [indicator_of_notMem (show ω ∉ Ae e from he)])]
      refine Finset.sum_congr rfl fun e he => ?_
      simp only [indicator_of_mem (show ω ∈ Ae e from he)]
    have hw : ∑ w ∈ Γs ω, (V w ω - a w ω + Kt w ω) =
        ∑ w ∈ sites, (Aw w).indicator (fun ω => V w ω - a w ω + Kt w ω) ω := by
      rw [← Finset.sum_subset (hsites _ (hΓs_mem ω)) (fun w _ hw => by
        simp only [indicator_of_notMem (show ω ∉ Aw w from hw)])]
      refine Finset.sum_congr rfl fun w hw => ?_
      simp only [indicator_of_mem (show ω ∈ Aw w from hw)]
    rw [hY_eq, hR]
    simp only
    rw [← he, ← hw]
    have hsplit : ∑ w ∈ Γs ω, (-u w ω + V w ω + Kt w ω) =
        -∑ w ∈ Γs ω, u w ω + ∑ w ∈ Γs ω, (V w ω + Kt w ω) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w _ => by ring
    rw [hsplit] at hp
    have h2 : ∑ w ∈ Γs ω, (u w ω - a w ω) =
        ∑ w ∈ Γs ω, u w ω - ∑ w ∈ Γs ω, a w ω := Finset.sum_sub_distrib _ _
    have h3 : ∑ w ∈ Γs ω, (V w ω - a w ω + Kt w ω) =
        ∑ w ∈ Γs ω, (V w ω + Kt w ω) - ∑ w ∈ Γs ω, a w ω := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by ring
    rw [h2, h3]
    linarith
  -- integrability
  have hRe : Integrable (fun ω => ∑ e ∈ edges, (Ae e).indicator (Ke e) ω) Q :=
    integrable_finsetSum _ fun e _ => (hKei e).indicator (h𝒢 _ (hAe e))
  have hRw : Integrable (fun ω => ∑ w ∈ sites,
      (Aw w).indicator (fun ω => V w ω - a w ω + Kt w ω) ω) Q :=
    integrable_finsetSum _ fun w _ => (((hVi w).sub (hai w)).add (hKti w)).indicator (h𝒢 _ (hAw w))
  have hBe : Integrable (fun ω => B ω + ∑ e ∈ edges, (Ae e).indicator (Ke e) ω) Q := hBi.add hRe
  have hRi : Integrable R Q := hBe.add hRw
  have hFi : ∀ w, Integrable (fun ω => V w ω - a w ω + Kt w ω) Q :=
    fun w => ((hVi w).sub (hai w)).add (hKti w)
  have hGm : Measurable[mΩ] (fun ω => chains.sup' hne (fun Γ => chainValue Y Γ ω)) := by
    have h := Finset.measurable_sup' hne (f := fun Γ ω => chainValue Y Γ ω)
      (fun Γ _ => Finset.measurable_sum _ fun w _ => ((hYm w).mono h𝒢 le_rfl))
    convert h using 1
    funext ω
    rw [Finset.sup'_apply]
  have hG0 : ∀ ω, 0 ≤ chains.sup' hne (fun Γ => chainValue Y Γ ω) := by
    intro ω
    obtain ⟨Γ, hΓ⟩ := hne
    exact (Finset.sum_nonneg fun w _ => le_max_right _ _).trans
      (Finset.le_sup' (f := fun Γ => chainValue Y Γ ω) hΓ)
  have hGi : Integrable (fun ω => chains.sup' hne (fun Γ => chainValue Y Γ ω)) Q :=
    hRi.mono' hGm.aestronglyMeasurable (hpoint.mono fun ω hω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hG0 ω)]
      exact hω)
  refine ⟨hGi, (integral_mono_ae hGi hRi hpoint).trans ?_⟩
  -- integrate the bound
  have hint : ∫ ω, R ω ∂Q = ∫ ω, B ω ∂Q + ∑ e ∈ edges, ∫ ω in Ae e, Ke e ω ∂Q +
      ∑ w ∈ sites, ∫ ω in Aw w, (V w ω - a w ω + Kt w ω) ∂Q := by
    show ∫ ω, (B ω + ∑ e ∈ edges, (Ae e).indicator (Ke e) ω +
      ∑ w ∈ sites, (Aw w).indicator (fun ω => V w ω - a w ω + Kt w ω) ω) ∂Q = _
    rw [integral_add hBe hRw, integral_add hBi hRe,
      setIntegral_indicator_sum _ _ (fun e => h𝒢 _ (hAe e)) _ hKei,
      setIntegral_indicator_sum _ _ (fun w => h𝒢 _ (hAw w)) _ hFi]
  rw [hint]
  have hedge : ∑ e ∈ edges, ∫ ω in Ae e, Ke e ω ∂Q ≤ Λ * Cc := by
    have h1 : ∑ e ∈ edges, ∫ ω in Ae e, Ke e ω ∂Q ≤ ∑ e ∈ edges, Cc * (Q (Ae e)).toReal :=
      Finset.sum_le_sum fun e _ => hKe e _ (hAe e)
    have h2 : ∑ e ∈ edges, (Q (Ae e)).toReal = ∫ ω, ((route (Γs ω)).card : ℝ) ∂Q := by
      have hc : ∀ ω, ((route (Γs ω)).card : ℝ) = ∑ e ∈ edges, (Ae e).indicator (fun _ => (1 : ℝ)) ω := by
        intro ω
        rw [Finset.sum_indicator_eq_sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2
        ext e
        simp only [Finset.mem_filter, Ae, mem_ofPred_eq]
        exact ⟨fun h => ⟨hedges _ (hΓs_mem ω) h, h⟩, fun h => h.2⟩
      simp_rw [hc]
      rw [integral_finsetSum _ fun e _ => (integrable_const (1 : ℝ)).indicator (h𝒢 _ (hAe e))]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [integral_indicator (h𝒢 _ (hAe e)), setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def]
    have h3 : ∫ ω, ((route (Γs ω)).card : ℝ) ∂Q ≤ Λ := by
      calc ∫ ω, ((route (Γs ω)).card : ℝ) ∂Q ≤ ∫ _ω, (Λ : ℝ) ∂Q := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun ω => Nat.cast_nonneg _)
              (integrable_const _) (Eventually.of_forall fun ω => ?_)
            exact Nat.cast_le.2 (hlen _ (hΓs_mem ω))
        _ = Λ := by simp
    calc _ ≤ ∑ e ∈ edges, Cc * (Q (Ae e)).toReal := h1
      _ = Cc * ∫ ω, ((route (Γs ω)).card : ℝ) ∂Q := by rw [← Finset.mul_sum, h2]
      _ ≤ Cc * Λ := mul_le_mul_of_nonneg_left h3 hCc
      _ = Λ * Cc := mul_comm _ _
  have hsite : ∑ w ∈ sites, ∫ ω in Aw w, (V w ω - a w ω + Kt w ω) ∂Q ≤ Λ' * Ct := by
    have h1 : ∀ w ∈ sites, ∫ ω in Aw w, (V w ω - a w ω + Kt w ω) ∂Q ≤ Ct * (Q (Aw w)).toReal := by
      intro w _
      have hVa : IntegrableOn (fun ω => V w ω - a w ω) (Aw w) Q :=
        ((hVi w).sub (hai w)).integrableOn
      rw [integral_add hVa (hKti w).integrableOn,
        integral_sub (hVi w).integrableOn (hai w).integrableOn]
      linarith [hV w _ (hAw w), hKt w _ (hAw w)]
    have h2 : ∑ w ∈ sites, (Q (Aw w)).toReal = ∫ ω, ((Γs ω).card : ℝ) ∂Q := by
      have hc : ∀ ω, ((Γs ω).card : ℝ) = ∑ w ∈ sites, (Aw w).indicator (fun _ => (1 : ℝ)) ω := by
        intro ω
        rw [Finset.sum_indicator_eq_sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2
        ext w
        simp only [Finset.mem_filter, Aw, mem_ofPred_eq]
        exact ⟨fun h => ⟨hsites _ (hΓs_mem ω) h, h⟩, fun h => h.2⟩
      simp_rw [hc]
      rw [integral_finsetSum _ fun w _ => (integrable_const (1 : ℝ)).indicator (h𝒢 _ (hAw w))]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [integral_indicator (h𝒢 _ (hAw w)), setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def]
    have h3 : ∫ ω, ((Γs ω).card : ℝ) ∂Q ≤ Λ' := by
      calc ∫ ω, ((Γs ω).card : ℝ) ∂Q ≤ ∫ _ω, (Λ' : ℝ) ∂Q := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun ω => Nat.cast_nonneg _)
              (integrable_const _) (Eventually.of_forall fun ω => ?_)
            exact Nat.cast_le.2 (hcard _ (hΓs_mem ω))
        _ = Λ' := by simp
    calc _ ≤ ∑ w ∈ sites, Ct * (Q (Aw w)).toReal := Finset.sum_le_sum h1
      _ = Ct * ∫ ω, ((Γs ω).card : ℝ) ∂Q := by rw [← Finset.mul_sum, h2]
      _ ≤ Ct * Λ' := mul_le_mul_of_nonneg_left h3 hCt
      _ = Λ' * Ct := mul_comm _ _
  linarith

end Core

end AhlbergHoffman.Strict.R415.Recipes.Access
