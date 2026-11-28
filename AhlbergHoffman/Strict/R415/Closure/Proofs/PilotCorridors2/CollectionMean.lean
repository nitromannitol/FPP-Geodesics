/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2.CollectionFields
import Mathlib.Tactic

/-! # The expected maximal chain reward of the template field

Fix the compatible phase assignment `π` of all sparse tests (`compatible_templates`). Then:
* every template reward is the reward at `π` (`rewardTemplate_eq_withPhases`), and almost surely
  the reward is the raw reward;
* almost surely, for every chain of positive raw rewards, the physical comparison bounds
  the chain reward by the endpoint term, the corridor terms of its connectors and
  `∑_w (V_w − a_w)`;
* the rewards and the charges are measurable for the observation of the sparse test cells. The
  attachment envelopes `V_w` have conditional means equal to the charges `a_w`
  (`setIntegral_attach_eq`). The corridor terms are a.e. their kernels on the unobserved
  coordinates, so their conditional means are their means, at most the corridor budget;
* a chain uses at most `corridorCount L x ≤ 10L + 20` corridor terms (the recipe's count).

The probabilistic core `collection_core` then bounds the expected maximal chain reward by the
endpoint mean plus `corridorCount L x` times the corridor budget.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2

open Integrator Recipes Recipes.Access

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-- A chain of the square uses at most `corridorCount L x` corridor terms (the recipe's count). -/
theorem sum_card_connTerms_le {L : ℝ} (hL : 0 ≤ L) {x : P4.Plane} {Γ : Finset Site}
    (hΓ : Γ ∈ P4.collectionFamily siteLattice quadrant 1 L x) :
    ((chainPairs none (chainOrder 1 Γ)).map fun pr => (connTerms L x pr.1 pr.2).card).sum ≤
      corridorCount L x := by
  have hr₀ : (1 : ℝ) ≤ 1 := le_refl 1
  have hmono := chainPairs_monotone hr₀ hL hΓ
  set l := chainOrder 1 Γ with hl
  have hcard : l.length ≤ chainBound L x := by
    rw [← List.toFinset_card_of_nodup (chainOrder_nodup 1 Γ), chainOrder_toFinset]
    exact card_le_chainBound zero_lt_one hΓ
  set d₁ : Option Site × Option Site → ℤ := fun pr => (inIdx L x pr.2).1 - (outIdx L x pr.1).1
    with hd₁
  set d₂ : Option Site × Option Site → ℤ := fun pr => (inIdx L x pr.2).2 - (outIdx L x pr.1).2
    with hd₂
  have hnn : ∀ pr ∈ chainPairs none l, 0 ≤ d₁ pr ∧ 0 ≤ d₂ pr := fun pr hpr => by
    have h := Prod.le_def.1 (hmono pr hpr)
    exact ⟨sub_nonneg.2 h.1, sub_nonneg.2 h.2⟩
  have hpt : ∀ pr ∈ chainPairs none l, (connTerms L x pr.1 pr.2).card ≤
      3 + (d₂ pr).toNat + (d₁ pr).toNat := fun pr _ => card_connTerms_le L x pr.1 pr.2
  have hsum := List.sum_le_sum hpt
  have hcast : ∀ pr ∈ chainPairs none l,
      ((3 + (d₂ pr).toNat + (d₁ pr).toNat : ℕ) : ℤ) = 3 + d₂ pr + d₁ pr := by
    intro pr hpr
    simp only [Nat.cast_add, Nat.cast_ofNat, Int.toNat_of_nonneg (hnn pr hpr).1,
      Int.toNat_of_nonneg (hnn pr hpr).2]
  have hsum1 := sum_chainPairs_diff (fun o => (outIdx L x o).1) (fun o => (inIdx L x o).1) none l
  have hsum2 := sum_chainPairs_diff (fun o => (outIdx L x o).2) (fun o => (inIdx L x o).2) none l
  have hone : ∀ (f g : Option Site → ℤ), (∀ w, f (some w) - g (some w) = 1) →
      (l.map fun w => f (some w) - g (some w)).sum = l.length := by
    intro f g hfg
    rw [List.map_congr_left (fun w _ => hfg w)]
    simp
  have hc1 := hone (fun o => (outIdx L x o).1) (fun o => (inIdx L x o).1)
    (fun w => by simp only [outIdx, inIdx, portalNE, portalSW, Prod.fst_add]; ring)
  have hc2 := hone (fun o => (outIdx L x o).2) (fun o => (inIdx L x o).2)
    (fun w => by simp only [outIdx, inIdx, portalNE, portalSW, Prod.snd_add]; ring)
  have hZ0 : ((((chainPairs none l).map fun pr => 3 + (d₂ pr).toNat + (d₁ pr).toNat).sum : ℕ) :
      ℤ) = ((chainPairs none l).map fun pr => ((3 : ℤ) + d₂ pr) + d₁ pr).sum := by
    rw [Nat.cast_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro pr hpr
    exact hcast pr hpr
  have e1 : ((chainPairs none l).map d₁).sum =
      (squareHigh L x).1 - (squareLow L x).1 - l.length := by
    rw [hd₁, hsum1, hc1]
    rfl
  have e2 : ((chainPairs none l).map d₂).sum =
      (squareHigh L x).2 - (squareLow L x).2 - l.length := by
    rw [hd₂, hsum2, hc2]
    rfl
  have e3 : ((chainPairs none l).map fun _ => (3 : ℤ)).sum = 3 * (l.length + 1) := by
    simp only [List.map_const', List.sum_replicate, length_chainPairs]
    ring
  have hZ : ((((chainPairs none l).map fun pr => 3 + (d₂ pr).toNat + (d₁ pr).toNat).sum : ℕ) :
      ℤ) = 3 * (l.length + 1) + (((squareHigh L x).2 - (squareLow L x).2) - l.length) +
        (((squareHigh L x).1 - (squareLow L x).1) - l.length) := by
    rw [hZ0, List.sum_map_add (f := fun pr => (3 : ℤ) + d₂ pr) (g := d₁),
      List.sum_map_add (f := fun _ => (3 : ℤ)) (g := d₂), e3, e2, e1]
  have hlo := Prod.le_def.1 (squareLow_le_squareHigh hL x)
  have hb : (l.length : ℤ) ≤ chainBound L x := by exact_mod_cast hcard
  have hfin : ((((chainPairs none l).map fun pr => (connTerms L x pr.1 pr.2).card).sum : ℕ) : ℤ) ≤
      (corridorCount L x : ℤ) := by
    have hs' : ((((chainPairs none l).map fun pr => (connTerms L x pr.1 pr.2).card).sum : ℕ) : ℤ) ≤
        ((((chainPairs none l).map fun pr => 3 + (d₂ pr).toNat + (d₁ pr).toNat).sum : ℕ) : ℤ) := by
      exact_mod_cast hsum
    rw [hZ] at hs'
    have hk1 : (((squareHigh L x).1 - (squareLow L x).1).toNat : ℤ) =
        (squareHigh L x).1 - (squareLow L x).1 := Int.toNat_of_nonneg (by linarith [hlo.1])
    have hk2 : (((squareHigh L x).2 - (squareLow L x).2).toNat : ℤ) =
        (squareHigh L x).2 - (squareLow L x).2 := Int.toNat_of_nonneg (by linarith [hlo.2])
    unfold corridorCount
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, hk1, hk2]
    linarith
  exact_mod_cast hfin

section Mean

variable (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The collection bound for the template field**, from the premises above in pointwise form. -/
theorem collection_mean_of (D : AccessDesign) (I : Run P p S) (o : Fin 2)
    (v : Fin 2 → Fin (corridorSpacing D I.plan.H : ℕ))
    (ν : Fin (2 * RealizedAccess.testRadius D I.plan.H + 1) → Fin (I.plan.phaseSize : ℕ))
    (t : Fin D.τ) {L : ℝ} (hL : 0 ≤ L) (x : P4.Plane)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ))
    (hπ : ∀ (w : Site) i, π (RealizedAccess.keys I o (RealizedAccess.testRadius D I.plan.H)
      (siteVec (sparseSite (corridorSpacing D I.plan.H) v w)) i) = ν i)
    (h015 : ∀ z, Measurable (RealizedAccess.reward hPF hp hMoment hμ D I o z t))
    (h007 : ∀ c, Measurable (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c))
    (h011 : ∀ c, ∫⁻ ω, RealizedAccess.localU hPF hp hMoment hμ D I o c (withPhases I π ω) ∂I.Q F ≠ ∞)
    (h014 : ∀ z, (fun ω => RealizedAccess.reward hPF hp hMoment hμ D I o z t (withPhases I π ω))
      =ᵐ[I.Q F] fun ω => RealizedAccess.rawReward hPF hp hMoment hμ D I o z t (withPhases I π ω))
    (h025 : ∀ e, Integrable (RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t)
      (corridorSpacing D I.plan.H) v π e) (I.Q F))
    (h026 : ∀ e, RealizedAccess.term hPF hp hMoment hμ D I o (D.type t)
      (corridorSpacing D I.plan.H) v π e =ᵐ[I.Q F]
        RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) (corridorSpacing D I.plan.H) v π e)
    {Cc : ℝ} (hCc : 0 ≤ Cc)
    (h027 : ∀ e, ∫ ω, RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t)
      (corridorSpacing D I.plan.H) v π e ω ∂I.Q F ≤ Cc)
    (h028 : Integrable (RealizedAccess.endpoint hPF hp hMoment hμ I o (corridorSpacing D I.plan.H)
      v π L x) (I.Q F))
    {CB : ℝ} (h029 : ∫ ω, RealizedAccess.endpoint hPF hp hMoment hμ I o
      (corridorSpacing D I.plan.H) v π L x ω ∂I.Q F ≤ CB)
    (h030 : ∀ᵐ ω ∂I.Q F, ∀ Γ ∈ P4.collectionFamily siteLattice quadrant (1 : ℝ) L x,
      (∀ w ∈ Γ, (0 : ℝ≥0) < RealizedAccess.rawReward hPF hp hMoment hμ D I o
        (sparseSite (corridorSpacing D I.plan.H) v w) t (withPhases I π ω)) →
      ∑ w ∈ Γ, (RealizedAccess.rawReward hPF hp hMoment hμ D I o
        (sparseSite (corridorSpacing D I.plan.H) v w) t (withPhases I π ω) : ℝ) ≤
        RealizedAccess.endpoint hPF hp hMoment hμ I o (corridorSpacing D I.plan.H) v π L x ω +
          (List.map (fun pr : Option Site × Option Site =>
            ∑ e ∈ connTerms L x pr.1 pr.2, RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t)
              (corridorSpacing D I.plan.H) v π e ω)
            (chainPairs Option.none (chainOrder (1 : ℝ) Γ))).sum +
        ∑ w ∈ Γ, (((RealizedAccess.localU hPF hp hMoment hμ D I o
            ((D.type t).inCell + siteVec (sparseSite (corridorSpacing D I.plan.H) v w))
            (withPhases I π ω)).toReal +
          (RealizedAccess.localU hPF hp hMoment hμ D I o
            ((D.type t).outCell + siteVec (sparseSite (corridorSpacing D I.plan.H) v w))
            (withPhases I π ω)).toReal) / I.β -
          RealizedAccess.charge hPF hp hMoment hμ D I o (D.type t)
            (sparseSite (corridorSpacing D I.plan.H) v w) (withPhases I π ω))) :
    ∫⁻ ω, (P4.collectionMaximum siteLattice
        (fun w => rewardTemplate hPF hp hMoment hμ D I o ν
          (sparseSite (corridorSpacing D I.plan.H) v w) t) quadrant 1 L x ω : ℝ≥0∞) ∂I.Q F ≤
      ENNReal.ofReal (CB + corridorCount L x * Cc) := by
  set sites := P4.squareVertices siteLattice L x with hsites_def
  set chains := P4.collectionFamily siteLattice quadrant (1 : ℝ) L x with hchains_def
  have hne : chains.Nonempty := ⟨∅, P4.empty_mem_collectionFamily _ _ _ _ _⟩
  have hsub_sites : ∀ Γ ∈ chains, Γ ⊆ sites := fun Γ hΓ =>
    ((P4.mem_collectionFamily _ _ _ _ _ _).1 hΓ).1
  have hsub : ∀ Γ ∈ chains, ∀ Γ' ⊆ Γ, Γ' ∈ chains := fun Γ hΓ Γ' h =>
    mem_collectionFamily_of_subset zero_le_one hΓ h
  -- the fields at the compatible assignment
  let Y : Site → I.Ω → ℝ := fun w ω => (RealizedAccess.reward hPF hp hMoment hμ D I o
    (sparseSite (corridorSpacing D I.plan.H) v w) t (withPhases I π ω) : ℝ)
  let ach : Site → I.Ω → ℝ := fun w ω => RealizedAccess.charge hPF hp hMoment hμ D I o (D.type t)
    (sparseSite (corridorSpacing D I.plan.H) v w) (withPhases I π ω)
  let u : Site → I.Ω → ℝ := fun w ω => Y w ω + ach w ω
  let V : Site → I.Ω → ℝ := fun w ω => ((RealizedAccess.localU hPF hp hMoment hμ D I o
      ((D.type t).inCell + siteVec (sparseSite (corridorSpacing D I.plan.H) v w))
      (withPhases I π ω)).toReal +
    (RealizedAccess.localU hPF hp hMoment hμ D I o
      ((D.type t).outCell + siteVec (sparseSite (corridorSpacing D I.plan.H) v w))
      (withPhases I π ω)).toReal) / I.β
  -- corridor terms, tagged by their connector
  let K' : ((_ : Option Site × Option Site) × CorridorTerm) → I.Ω → ℝ := fun e =>
    RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) (corridorSpacing D I.plan.H) v π e.2
  let route : Finset Site → Finset ((_ : Option Site × Option Site) × CorridorTerm) := fun Γ =>
    (chainPairs none (chainOrder 1 Γ)).toFinset.sigma fun pr => connTerms L x pr.1 pr.2
  let edges : Finset ((_ : Option Site × Option Site) × CorridorTerm) :=
    (sites.insertNone ×ˢ sites.insertNone).sigma fun pr => connTerms L x pr.1 pr.2
  have hroute_sum : ∀ Γ ω, ∑ e ∈ route Γ, K' e ω =
      (List.map (fun pr : Option Site × Option Site =>
        ∑ e ∈ connTerms L x pr.1 pr.2, RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t)
          (corridorSpacing D I.plan.H) v π e ω) (chainPairs Option.none (chainOrder (1 : ℝ) Γ))).sum := by
    intro Γ ω
    rw [Finset.sum_sigma, List.sum_toFinset _ (nodup_chainPairs none (chainOrder_nodup 1 Γ))]
  have hedges : ∀ Γ ∈ chains, route Γ ⊆ edges := by
    intro Γ hΓ e he
    rw [Finset.mem_sigma] at he ⊢
    refine ⟨?_, he.2⟩
    obtain ⟨h1, h2⟩ := mem_chainPairs (List.mem_toFinset.1 he.1)
    have hmem : ∀ o : Option Site, (o = none ∨ ∃ w ∈ chainOrder 1 Γ, o = some w) →
        o ∈ sites.insertNone := by
      rintro o (rfl | ⟨w, hw, rfl⟩)
      · exact Finset.mem_insertNone.2 fun _ h => by cases h
      · refine Finset.mem_insertNone.2 fun w' hw' => ?_
        cases hw'
        exact hsub_sites Γ hΓ (by rw [← chainOrder_toFinset 1 Γ]; exact List.mem_toFinset.2 hw)
    exact Finset.mem_product.2 ⟨hmem _ h1, hmem _ h2⟩
  have hlen : ∀ Γ ∈ chains, (route Γ).card ≤ corridorCount L x := by
    intro Γ hΓ
    rw [Finset.card_sigma, List.sum_toFinset _ (nodup_chainPairs none (chainOrder_nodup 1 Γ))]
    exact sum_card_connTerms_le hL hΓ
  have hcard : ∀ Γ ∈ chains, Γ.card ≤ sites.card := fun Γ hΓ =>
    Finset.card_le_card (hsub_sites Γ hΓ)
  set O := RealizedAccess.observed D I o (D.type t) (corridorSpacing D I.plan.H) v with hO
  have hum : ∀ w, Measurable[World.observation O] (u w) := fun w =>
    (measurable_reward_observed hPF hp hMoment hμ D I o t _ v π w (h015 _)).add
      (measurable_charge_observed hPF hp hMoment hμ D I o t _ v π w h007)
  have ham : ∀ w, Measurable[World.observation O] (ach w) := fun w =>
    measurable_charge_observed hPF hp hMoment hμ D I o t _ v π w h007
  have hVi : ∀ w, Integrable (V w) (I.Q F) := fun w =>
    ((integrable_localU_withPhases hPF hp hMoment hμ D I o _ π (h007 _) (h011 _)).add
      (integrable_localU_withPhases hPF hp hMoment hμ D I o _ π (h007 _) (h011 _))).div_const _
  have hai : ∀ w, Integrable (ach w) (I.Q F) := fun w =>
    integrable_charge_withPhases hPF hp hMoment hμ D I o _ _ π h007 h011
  have hVa : ∀ w E, MeasurableSet[World.observation O] E →
      ∫ ω in E, V w ω ∂I.Q F ≤ ∫ ω in E, ach w ω ∂I.Q F := fun w E hE =>
    le_of_eq (setIntegral_attach_eq hPF hp hMoment hμ D I o t v w π h007 h011 hE)
  have hKe : ∀ e E, MeasurableSet[World.observation O] E →
      ∫ ω in E, K' e ω ∂I.Q F ≤ Cc * (I.Q F E).toReal := fun e E hE =>
    setIntegral_le_of_ae_eq_kernel I O (h025 e.2) (h026 e.2) (h027 e.2) hE
  have hKt : ∀ (w : Site) (E : Set I.Ω), MeasurableSet[World.observation O] E →
      ∫ ω in E, (fun (_ : Site) (_ : I.Ω) => (0 : ℝ)) w ω ∂I.Q F ≤ 0 * (I.Q F E).toReal := by
    intro w E _
    simp
  have h14 : ∀ᵐ ω ∂I.Q F, ∀ w ∈ sites,
      RealizedAccess.reward hPF hp hMoment hμ D I o (sparseSite (corridorSpacing D I.plan.H) v w) t
        (withPhases I π ω) =
      RealizedAccess.rawReward hPF hp hMoment hμ D I o (sparseSite (corridorSpacing D I.plan.H) v w)
        t (withPhases I π ω) :=
    (Filter.eventually_all_finset sites).2 fun w _ => h014 _
  have hpath : ∀ᵐ ω ∂I.Q F, ∀ Γ ∈ chains, (∀ w ∈ Γ, ach w ω < u w ω) →
      -RealizedAccess.endpoint hPF hp hMoment hμ I o (corridorSpacing D I.plan.H) v π L x ω ≤
        ∑ e ∈ route Γ, K' e ω +
          ∑ w ∈ Γ, (-u w ω + V w ω + (fun (_ : Site) (_ : I.Ω) => (0 : ℝ)) w ω) := by
    filter_upwards [h030, h14] with ω hω h14ω
    intro Γ hΓ hpos
    have hpos' : ∀ w ∈ Γ, (0 : ℝ≥0) < RealizedAccess.rawReward hPF hp hMoment hμ D I o
        (sparseSite (corridorSpacing D I.plan.H) v w) t (withPhases I π ω) := by
      intro w hw
      have h1 : ach w ω < Y w ω + ach w ω := hpos w hw
      have h2 : (0 : ℝ) < Y w ω := by linarith
      rw [← h14ω w (hsub_sites Γ hΓ hw)]
      exact_mod_cast h2
    have hmain := hω Γ hΓ hpos'
    have e1 : ∑ w ∈ Γ, (RealizedAccess.rawReward hPF hp hMoment hμ D I o
        (sparseSite (corridorSpacing D I.plan.H) v w) t (withPhases I π ω) : ℝ) =
        ∑ w ∈ Γ, Y w ω :=
      Finset.sum_congr rfl fun w hw => by
        simp only [Y]
        rw [h14ω w (hsub_sites Γ hΓ hw)]
    have e3 : ∑ w ∈ Γ, (((RealizedAccess.localU hPF hp hMoment hμ D I o
            ((D.type t).inCell + siteVec (sparseSite (corridorSpacing D I.plan.H) v w))
            (withPhases I π ω)).toReal +
          (RealizedAccess.localU hPF hp hMoment hμ D I o
            ((D.type t).outCell + siteVec (sparseSite (corridorSpacing D I.plan.H) v w))
            (withPhases I π ω)).toReal) / I.β -
          RealizedAccess.charge hPF hp hMoment hμ D I o (D.type t)
            (sparseSite (corridorSpacing D I.plan.H) v w) (withPhases I π ω)) =
        ∑ w ∈ Γ, (V w ω - ach w ω) := rfl
    have e4 : ∑ w ∈ Γ, (-u w ω + V w ω + (fun (_ : Site) (_ : I.Ω) => (0 : ℝ)) w ω) =
        ∑ w ∈ Γ, (V w ω - ach w ω) - ∑ w ∈ Γ, Y w ω := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by simp only [u]; ring
    rw [e1, ← hroute_sum, e3] at hmain
    rw [e4]
    linarith
  obtain ⟨hGi, hG⟩ := collection_core (I.Q F) (observation_le I O) sites chains hne hsub_sites hsub
    edges route hedges hlen hcard u ach V (fun _ _ => (0 : ℝ)) K'
    (RealizedAccess.endpoint hPF hp hMoment hμ I o (corridorSpacing D I.plan.H) v π L x)
    hum ham hpath hVi hai hVa (fun e => h025 e.2) hKe (fun _ => integrable_const _) hKt h028 hCc
    le_rfl
  have hG' : ∫ ω, chains.sup' hne (fun Γ => chainValue (fun w ω => max (u w ω - ach w ω) 0) Γ ω)
      ∂I.Q F ≤ CB + corridorCount L x * Cc := by
    linarith
  -- compare with the collection maximum
  have hpt : ∀ ω, (P4.collectionMaximum siteLattice
      (fun w => rewardTemplate hPF hp hMoment hμ D I o ν
        (sparseSite (corridorSpacing D I.plan.H) v w) t) quadrant 1 L x ω : ℝ≥0∞) ≤
      ENNReal.ofReal (chains.sup' hne
        (fun Γ => chainValue (fun w ω => max (u w ω - ach w ω) 0) Γ ω)) := by
    intro ω
    unfold P4.collectionMaximum
    rw [ENNReal.coe_finset_sup]
    refine Finset.sup_le fun T hT => ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans (le_of_eq ?_)
      (Finset.le_sup' (fun Γ => chainValue (fun w ω => max (u w ω - ach w ω) 0) Γ ω) hT)
    push_cast
    unfold chainValue
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [rewardTemplate_eq_withPhases hPF hp hMoment hμ D I o ν _ t π (hπ z) ω]
    simp only [u, Y, add_sub_cancel_right]
    exact (max_eq_left (NNReal.coe_nonneg _)).symm
  have hG0 : ∀ᵐ ω ∂I.Q F, 0 ≤ chains.sup' hne
      (fun Γ => chainValue (fun w ω => max (u w ω - ach w ω) 0) Γ ω) := by
    refine Filter.Eventually.of_forall fun ω => ?_
    obtain ⟨Γ, hΓ⟩ := hne
    exact (Finset.sum_nonneg fun w _ => le_max_right _ _).trans
      (Finset.le_sup' (fun Γ => chainValue (fun w ω => max (u w ω - ach w ω) 0) Γ ω) hΓ)
  calc ∫⁻ ω, (P4.collectionMaximum siteLattice
        (fun w => rewardTemplate hPF hp hMoment hμ D I o ν
          (sparseSite (corridorSpacing D I.plan.H) v w) t) quadrant 1 L x ω : ℝ≥0∞) ∂I.Q F
      ≤ ∫⁻ ω, ENNReal.ofReal (chains.sup' hne
          (fun Γ => chainValue (fun w ω => max (u w ω - ach w ω) 0) Γ ω)) ∂I.Q F :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (∫ ω, chains.sup' hne
          (fun Γ => chainValue (fun w ω => max (u w ω - ach w ω) 0) Γ ω) ∂I.Q F) :=
        (ofReal_integral_eq_lintegral_ofReal hGi hG0).symm
    _ ≤ ENNReal.ofReal (CB + corridorCount L x * Cc) := ENNReal.ofReal_le_ofReal hG'

end Mean

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2
