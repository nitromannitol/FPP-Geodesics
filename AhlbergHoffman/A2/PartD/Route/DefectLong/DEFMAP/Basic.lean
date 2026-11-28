/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.DefectX3.Coupling
public import AhlbergHoffman.A2.PartD.Route.DefectX3.Fork
public import AhlbergHoffman.A2.PartD.Route.DefectX3.Defect
public import AhlbergHoffman.A2.PartB.TransferAux.Lowering
public import AhlbergHoffman.A2.PartB.TransferAux.Output

/-! # The finite-edit defect lemma: reduction to a suffix and conditional lowering -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace AhlbergHoffman.A2.PartD

/-- **The finite-edit defect lemma, coupling part**, proved from the finite-edit coupling theorem. -/
theorem ae_coalesce_of_finite_edit_proof (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {r : Plane →L[ℝ] ℝ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hG : IsCanonicalFamily P G r) (F : Finset Edge) (π : Measure (Config × Config))
    (h1 : π.map Prod.fst = P) (h2 : π.map Prod.snd = P)
    (hF : ∀ᵐ p ∂π, ∀ e, e ∉ F → p.1 e = p.2 e) :
    ∀ᵐ p ∂π, Coalesce (G p.1 0) (G p.2 0) := by
  filter_upwards [ae_coalesce_of_coupling P hP hG F π h1 h2 hF] with p hp using hp 0 0

/-- **Reduction to a suffix**, from the fork lemma. -/
theorem ae_failure_in_competingEvents_proof (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : IsCoalescingFamily P G)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, (∃ B, IsBusemann ω (G ω 0) B ∧ ∃ v g, g ∈ rays ω v ∧ g ≠ G ω v ∧
        BddAbove (Set.range (defect ω B v g))) →
      ∃ (v' : ℤ × ℤ) (P' Q : List (ℤ × ℤ)), P'.length = Q.length ∧ P' ≠ Q ∧
        ω ∈ competingEvent G δ v' P' Q := by
  filter_upwards [ae_isMetricConfig P hP, hG.2.1, hG.2.2.2] with ω hm hr hc
  rintro ⟨B, hB, v, g, hg, hne, hbdd⟩
  obtain ⟨i, hfork, hsmall⟩ :=
    exists_fork_of_bddAbove_defect hm hr hc hB hg hne hbdd (half_pos hδ)
  refine ⟨g i, [g (i + 1)], [G ω (g i) 1], rfl, ?_, B, hB, ⟨fun k => g (i + k),
    ⟨R418.Trap.mem_rays_suffix hg i, ?_⟩, hsmall⟩, ⟨hr (g i), ?_⟩⟩
  · intro h
    exact hfork (List.cons.inj h).1
  · intro j hj
    have : j = 0 := by simpa using hj
    subst this
    rfl
  · intro j hj
    have : j = 0 := by simpa using hj
    subst this
    rfl

/-- **Conditional lowering**, from the conditional lowering inequality and the finite-edit coalescence. -/
theorem condExp_lowering_of_coalescence_proof (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {r : Plane →L[ℝ] ℝ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hG : IsCanonicalFamily P G r) (e : Edge)
    {c δ' : ℝ} (hlow : ∀ᵐ ω ∂P, δ' < condExp (otherEdges e) P
      ({ω' : Config | (ω' e : ℝ) < c}.indicator fun _ => (1 : ℝ)) ω)
    {Gfull : Set Config} (hGfull : MeasurableSet Gfull) (hGae : ∀ᵐ ω ∂P, ω ∈ Gfull)
    {I R : Set Config} (hI : MeasurableSet I) (hR : MeasurableSet R)
    (hIR : ∀ ω ∈ I, ∀ s : ℝ≥0, (s : ℝ) < c → Function.update ω e s ∈ Gfull →
      Coalesce (G ω 0) (G (Function.update ω e s) 0) → Function.update ω e s ∈ R) :
    (fun ω => δ' * P[I.indicator (fun _ => (1 : ℝ)) | otherEdges e] ω) ≤ᵐ[P]
      P[R.indicator (fun _ => (1 : ℝ)) | otherEdges e] := by
  obtain ⟨Ω₀, hΩ, hΩae, -, hedit⟩ := exists_finite_edit_good_set P hP hG
  have hHae : ∀ᵐ ω ∂P, ω ∈ Gfull ∩ Ω₀ := by
    filter_upwards [hGae, hΩae] with ω h1 h2 using ⟨h1, h2⟩
  have hH : MeasurableSet (Gfull ∩ Ω₀) := hGfull.inter hΩ
  have key := PartB.condExp_indicator_le_of_lower P e hlow (hI.inter hΩ)
    (hR.union hH.compl) (by
      intro ω hω s hs
      by_cases hup : Function.update ω e s ∈ Gfull ∩ Ω₀
      · left
        refine hIR ω hω.1 s hs hup.1 ?_
        exact hedit ω hω.2 _ hup.2 {e} (fun f hf => by
          rw [Function.update_of_ne (by simpa only [Finset.mem_singleton] using hf)]) 0 0
      · right
        exact hup)
  have hIeq : P[(I ∩ Ω₀).indicator (fun _ => (1 : ℝ)) | otherEdges e] =ᵐ[P]
      P[I.indicator (fun _ => (1 : ℝ)) | otherEdges e] := by
    apply condExp_congr_ae
    filter_upwards [hΩae] with ω hω
    by_cases hI' : ω ∈ I <;> simp [Set.indicator, hI', hω]
  have hReq := PartB.Transfer.condExp_indicator_union_compl_ae_eq P e (R := R) hHae
  filter_upwards [key, hIeq, hReq] with ω h1 h2 h3
  simpa only [h2, h3] using h1

/-- **The competing event is null**, from the divergence of the defect along every noncanonical ray. -/
theorem measure_competingEvent_eq_zero_proof (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {r : Plane →L[ℝ] ℝ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hG : IsCanonicalFamily P G r) {δ : ℝ}
    (v' : ℤ × ℤ) (P' Q : List (ℤ × ℤ)) (hlen : P'.length = Q.length) (hne : P' ≠ Q) :
    P (competingEvent G δ v' P' Q) = 0 := by
  apply measure_mono_null (t := {ω | ¬ ∃ B, IsBusemann ω (G ω 0) B ∧ ∀ v : ℤ × ℤ, ∀ g ∈ rays ω v,
    g ≠ G ω v → Monotone (fun j => (passageTime ω v (g j) : ℝ) - B v (g j)) ∧
        Tendsto (fun j => (passageTime ω v (g j) : ℝ) - B v (g j)) atTop atTop})
  · rintro ω ⟨B, hB, ⟨g, hg, hd⟩, hQ⟩ ⟨B0, hB0, hall⟩
    have hBB : B = B0 := by
      funext x y
      exact tendsto_nhds_unique (hB x y) (hB0 x y)
    subst hBB
    have hgne : g ≠ G ω v' := by
      intro heq
      apply hne
      apply List.ext_getElem hlen
      intro i h1 h2
      have e1 := hg.2 i h1
      have e2 := hQ.2 i h2
      rw [← e1, ← e2, heq]
    obtain ⟨-, htend⟩ := hall v' g hg.1 hgne
    have hbdd : ∀ᶠ j in atTop, (passageTime ω v' (g j) : ℝ) - B v' (g j) ≤ δ / 2 :=
      Eventually.of_forall hd
    have := htend.eventually_gt_atTop (δ / 2)
    obtain ⟨j, hj, hj'⟩ := (this.and hbdd).exists
    linarith
  · exact ae_iff.mp (ae_defect_tendsto_atTop_proof P hP hG)

/-- **Data for the resampling count.** Under the stated hypotheses (no heavy-edge event for the given `t, γ`) the data are produced
from the nullity of the competing event. -/
theorem exists_resampling_data_of_competing_proof (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {r : Plane →L[ℝ] ℝ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hG : IsCanonicalFamily P G r) {t δ : ℝ}
    (v' : ℤ × ℤ) (P' Q : List (ℤ × ℤ)) (hlen : P'.length = Q.length) (hne : P' ≠ Q) :
    ∃ (a b : ℝ) (Gfull : Set Config) (C : ℕ → Set Config) (elig R : ℕ → Edge → Set Config),
      0 < a ∧ 0 < b ∧ MeasurableSet Gfull ∧ (∀ᵐ ω ∂P, ω ∈ Gfull) ∧
      (∀ n, MeasurableSet (C n)) ∧ Tendsto (fun n => P (C n)) atTop (𝓝 1) ∧
      (∀ n e, MeasurableSet (elig n e)) ∧ (∀ n e, MeasurableSet (R n e)) ∧
      (∀ n e, R n e ⊆ (competingEvent G δ v' P' Q)ᶜ) ∧
      (∀ n, ∀ ω ∈ competingEvent G δ v' P' Q ∩ C n, ∃ F : Finset Edge,
        (∀ e ∈ F, ¬ PartB.IsBoxEdge n e ∧ ω ∈ elig n e) ∧ a * n ≤ F.card) ∧
      (∀ n ω, ∀ F : Finset Edge,
        (∀ e ∈ F, ¬ PartB.IsBoxEdge n e ∧ ω ∈ R n e) → (F.card : ℝ) ≤ b * n) ∧
      ∀ n e, ¬ PartB.IsBoxEdge n e → ∀ ω ∈ competingEvent G δ v' P' Q ∩ C n ∩ elig n e,
        ∀ s : ℝ≥0, (s : ℝ) < t - δ → Function.update ω e s ∈ Gfull →
          Coalesce (G ω 0) (G (Function.update ω e s) 0) → Function.update ω e s ∈ R n e := by
  have hnull := measure_competingEvent_eq_zero_proof P hP hG (δ := δ) v' P' Q hlen hne
  set A := competingEvent G δ v' P' Q
  set N := toMeasurable P A with hNdef
  have hNm : MeasurableSet N := measurableSet_toMeasurable P A
  have hN0 : P N = 0 := by rw [hNdef, measure_toMeasurable]; exact hnull
  have hAN : A ⊆ N := subset_toMeasurable P A
  refine ⟨1, 1, Nᶜ, fun _ => Nᶜ, fun _ _ => ∅, fun _ _ => ∅, one_pos, one_pos, hNm.compl,
    ?_, fun _ => hNm.compl, ?_, fun _ _ => MeasurableSet.empty, fun _ _ => MeasurableSet.empty,
    fun _ _ => empty_subset _, ?_, ?_, ?_⟩
  · refine ae_iff.mpr ?_
    have : {a | a ∉ Nᶜ} = N := by ext; simp
    rw [this]
    exact hN0
  · have : P Nᶜ = 1 := (prob_compl_eq_one_iff hNm).mpr hN0
    simp only [this]
    exact tendsto_const_nhds
  · intro n ω hω
    exact absurd (hAN hω.1) hω.2
  · intro n ω F hF
    have : F = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      exact (hF e he).2
    subst this
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  · intro n e _ ω hω
    exact absurd hω.2 (notMem_empty _)

end AhlbergHoffman.A2.PartD
