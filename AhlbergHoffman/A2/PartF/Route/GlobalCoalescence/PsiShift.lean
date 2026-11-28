/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.AnchoredExcessRedraw.TailSharingComparison
public import AhlbergHoffman.A2.PartD.Route.FusionLowering
public import AhlbergHoffman.R418.Rayb.Cocycle

public import AhlbergHoffman.A2.PartF.Stmt.GlobalCoalescence
public import AhlbergHoffman.A2.PartE.Infra.Excess.Lowering

/-!
# Busemann shift after lowering

Split simple minimizing paths at the edited edge
and pass both bounds to the Busemann limits along the unchanged second ray.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace GlobalCoalescenceAux

theorem busemann_shift_bounds {ω : Config} {e : Edge} {s : ℝ≥0}
    (hω : IsMetricConfig ω) (hω' : IsMetricConfig (PartD.lowerEdge ω e s)) (hs : s ≤ ω e)
    {x y : Vertex} {g h : Ray} (hg : g ∈ rays ω x) {j : ℕ}
    (he : s(g j, g (j + 1)) = (e : Sym2 Vertex))
    (hcost : ∀ k, passageTime (PartD.lowerEdge ω e s) y (h k) = passageTime ω y (h k))
    {B B' : Vertex → Vertex → ℝ} (hB : IsBusemann ω h B)
    (hB' : IsBusemann (PartD.lowerEdge ω e s) h B') :
    B x y + min 0 (bDefect ω B x (g (j + 1)) - ((ω e : ℝ) - s)) ≤ B' x y ∧
    B' x y ≤ B x y + (bDefect ω B x (g (j + 1)) - ((ω e : ℝ) - s)) := by
  let p := g j
  let q := g (j + 1)
  have hpq : (passageTime ω p q : ℝ) = ω e := by
    obtain ⟨adj, hgeo⟩ := hg.2
    have hh := hgeo j 1
    have hedge : (⟨s(g j, g (j + 1)), adj j⟩ : Edge) = e := Subtype.ext he
    simpa [IsGeodesic, raySegment, SimpleGraph.Walk.concat, walkCost, hedge, p, q] using congrArg NNReal.toReal hh.symm
  have hadd : (passageTime ω x p : ℝ) + ω e = passageTime ω x q := by
    have hh := R418.passageTime_ray_add hg (Nat.zero_le j) (Nat.le_succ j)
    rw [hg.1, hpq] at hh
    linarith only [hh]
  have hlower : ∀ k, min (passageTime ω x (h k) : ℝ)
      ((passageTime ω x q : ℝ) - ((ω e : ℝ) - s) + passageTime ω q (h k)) ≤
        passageTime (PartD.lowerEdge ω e s) x (h k) := by
    intro k
    obtain ⟨π, hπ, -⟩ := hω'.2.2 x (h k)
    rw [← hπ]
    by_cases hem : (e : Sym2 Vertex) ∈ π.edges
    · obtain ⟨a, b, hab, hcost⟩ := AnchoredExcessRedrawAux.lowered_walk_through_edge (ω := ω) (s := s) (Glue.isPath_of_isGeodesic hω'.1 hπ) hem
      have hor : (a = p ∧ b = q) ∨ (a = q ∧ b = p) := by
        apply Sym2.eq_iff.mp
        exact hab.trans he.symm
      apply (min_le_right _ _).trans
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · linarith only [hcost, hadd]
      · have ht := R418.passageTime_tri ω q p (h k)
        have hsym := R418.passageTime_comm ω q p
        linarith only [hcost, ht, hsym, hpq]
    · have hcost := PartB.Transfer.walkCost_update_eq_of_not_mem_edges (ω := ω) (s := s) π hem
      rw [← PartD.fusLow_lowerEdge_eq] at hcost
      rw [hcost]
      exact (min_le_left _ _).trans (by exact_mod_cast Glue.passageTime_le ω π)
  have hl : min (B x y) ((passageTime ω x q : ℝ) - ((ω e : ℝ) - s) + B q y) ≤ B' x y := by
    apply le_of_tendsto_of_tendsto
      ((hB x y).min (tendsto_const_nhds.add (hB q y))) (hB' x y)
    apply Eventually.of_forall
    intro k
    dsimp only
    rw [hcost k]
    have hh := sub_le_sub_right (hlower k) (passageTime ω y (h k) : ℝ)
    rw [← min_sub_sub_right] at hh
    simpa only [add_sub_assoc] using hh
  have hu : B' x y ≤ (passageTime ω x q : ℝ) - ((ω e : ℝ) - s) + B q y := by
    apply le_of_tendsto_of_tendsto (hB' x y) (tendsto_const_nhds.add (hB q y))
    apply Eventually.of_forall
    intro k
    dsimp only
    rw [hcost k]
    have ht := R418.passageTime_tri (PartD.lowerEdge ω e s) x q (h k)
    have hdrop := PartE.passageTime_update_ray_of_edge hω hs hg he (le_refl (j + 1))
    have hmono := PartD.fusLow_T_le hs q (h k)
    change (passageTime (Function.update ω e s) x q : ℝ) = _ at hdrop
    change (passageTime (Function.update ω e s) x q : ℝ) + _ ≥ _ at ht
    have hm : (passageTime (PartD.lowerEdge ω e s) q (h k) : ℝ) ≤ passageTime ω q (h k) := by exact_mod_cast hmono
    change (passageTime (Function.update ω e s) x (h k) : ℝ) - _ ≤ _
    dsimp [q] at ht hm hdrop ⊢
    rw [PartD.fusLow_lowerEdge_eq] at ht hm
    linarith only [ht, hdrop, hm]
  have hcoc := R418.isBusemann_add hB x q y
  change B x y + min 0 ((passageTime ω x q : ℝ) - B x q - ((ω e : ℝ) - s)) ≤ _ ∧ _
  constructor
  · rw [add_min, min_le_iff]
    rw [min_le_iff] at hl
    rcases hl with hl | hl
    · exact Or.inl (by linarith only [hl])
    · exact Or.inr (by linarith only [hl, hcoc])
  · unfold bDefect
    change B' x y ≤ B x y + ((passageTime ω x q : ℝ) - B x q - _)
    linarith only [hu, hcoc]

end GlobalCoalescenceAux

theorem Route.F647 (hF646 : Stmt.F646) (hF219 : Stmt.F219) : Stmt.F647 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs
  obtain ⟨E, hE, hPE, hstable⟩ := hF646 P hP hμ hQ hC hJ hO hc A₀ Ms hMs
  have hgood : ∀ᵐ ω ∂P, IsMetricConfig ω ∧ ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x, O.Gp ρ ω x ∈ rays ω x := by
    filter_upwards [ae_isMetricConfig P hP, hF219 P hP hμ hQ hC hJ hO] with ω hm hr
    refine ⟨hm, fun ρ hρ x => ?_⟩
    exact (hr ρ hρ (O.Gp ρ ω, O.Bp ρ ω)
      (by simp only [mem_insert_iff, mem_singleton_iff, true_or])).2.2.1 x
  obtain ⟨F, hF, hPF, hgoodF⟩ := AnchoredExcessRedrawAux.exists_borel_full_predicate hgood
  have hfull : P (E ∩ F) = 1 := (mem_ae_iff_prob_eq_one (hE.inter hF)).1 (by
    filter_upwards [(mem_ae_iff_prob_eq_one hE).2 hPE,
      (mem_ae_iff_prob_eq_one hF).2 hPF] with ω he hf
    exact ⟨he, hf⟩)
  refine ⟨E ∩ F, hE.inter hF, hfull, ?_⟩
  intro ω hω ω' hω' x₁ w₀ P₂ ρ n e s hρ hlen hm hp hl hr hj hn heq he hbox hs hd x₂ hcut hseq B B' hB hB' j hedge
  have hst := hstable ω hω.1 ω' hω'.1 x₁ w₀ P₂ ρ n e s hρ hlen hm hp hl hr hj hn heq he hbox hs hd x₂ hcut hseq
  subst ω'
  exact GlobalCoalescenceAux.busemann_shift_bounds (hgoodF ω hω.2).1
    (hgoodF _ hω'.2).1 hs ((hgoodF ω hω.2).2 ρ hρ x₁) hedge hst.2.2.1 hB hB'

end AhlbergHoffman.A2.PartF
