/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.AnchoredExcessRedraw.TailSharing
public import AhlbergHoffman.A2.PartD.Route.FusionLowering
public import AhlbergHoffman.R418.Rayb.Cocycle

/-!
# Cocycle comparison under lowering

Split simple paths at the lowered edge, then pass
to Busemann limits along the common canonical tail.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace AnchoredExcessRedrawAux

private theorem split_walk_at_edge {u z : Vertex} (p : grid.Walk u z) {e : Sym2 Vertex}
    (he : e ∈ p.edges) :
    ∃ (a b : Vertex) (hab : grid.Adj a b) (p₁ : grid.Walk u a) (p₂ : grid.Walk b z),
      s(a, b) = e ∧ p = p₁.append (SimpleGraph.Walk.cons hab p₂) := by
  induction p with
  | nil => simp at he
  | @cons u v w h q ih =>
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with he | he
    · exact ⟨u, v, h, SimpleGraph.Walk.nil, q, he.symm, rfl⟩
    · obtain ⟨a, b, hab, p₁, p₂, hae, hq⟩ := ih he
      exact ⟨a, b, hab, SimpleGraph.Walk.cons h p₁, p₂, hae, by rw [hq]; rfl⟩

/-- Splitting a simple path removes the lowered edge and leaves two old-cost pieces. -/
theorem lowered_walk_through_edge {ω : Config} {e : Edge} {s : ℝ≥0} {u z : Vertex}
    {π : grid.Walk u z} (hπ : π.IsPath) (he : (e : Sym2 Vertex) ∈ π.edges) :
    ∃ a b : Vertex, s(a, b) = (e : Sym2 Vertex) ∧
      (passageTime ω u a : ℝ) + s + passageTime ω b z ≤ walkCost (PartD.lowerEdge ω e s) π := by
  obtain ⟨a, b, hab, p₁, p₂, hae, rfl⟩ := split_walk_at_edge π he
  refine ⟨a, b, hae, ?_⟩
  have hnd := hπ.edges_nodup
  rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons, List.nodup_append] at hnd
  obtain ⟨-, hnd2, hnd3⟩ := hnd
  have h1 : (e : Sym2 Vertex) ∉ p₁.edges := fun h =>
    hnd3 _ h _ List.mem_cons_self hae.symm
  have h2 : (e : Sym2 Vertex) ∉ p₂.edges := by
    rw [← hae]
    exact (List.nodup_cons.1 hnd2).1
  have hedge : (⟨s(a, b), hab⟩ : Edge) = e := Subtype.ext hae
  rw [PartD.fusLow_lowerEdge_eq, Glue.walkCost_append, Glue.walkCost_cons,
    PartB.Transfer.walkCost_update_eq_of_not_mem_edges p₁ h1,
    PartB.Transfer.walkCost_update_eq_of_not_mem_edges p₂ h2, hedge, Function.update_self]
  have h3 : (passageTime ω u a : ℝ) ≤ walkCost ω p₁ := by exact_mod_cast Glue.passageTime_le ω p₁
  have h4 : (passageTime ω b z : ℝ) ≤ walkCost ω p₂ := by exact_mod_cast Glue.passageTime_le ω p₂
  push_cast
  linarith only [h3, h4]

/-- The deterministic comparison of cocycles under lowering. -/
theorem busemann_lowered_min {ω : Config} {e : Edge} {s : ℝ≥0}
    (hω' : IsMetricConfig (PartD.lowerEdge ω e s)) (hs : s ≤ ω e)
    {x : Vertex} {g h : Ray} (hg : g ∈ rays ω x) {j : ℕ}
    (he : s(g j, g (j + 1)) = (e : Sym2 Vertex))
    {B B' : Vertex → Vertex → ℝ} (hB : IsBusemann ω h B)
    (hB' : IsBusemann (PartD.lowerEdge ω e s) h B')
    {z : Vertex} {c : ℝ}
    (hfar : (passageTime ω x (g (j + 1)) : ℝ) + (c + 3) / 2 < passageTime ω x z)
    (hsmall : (passageTime ω x z : ℝ) - B x z < c + 1) :
    min 0 ((passageTime ω x (g (j + 1)) : ℝ) - B x (g (j + 1)) - ((ω e : ℝ) - s)) ≤
      B' x z - B x z := by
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
  have hend : ∀ a ∈ (e : Sym2 Vertex), (passageTime ω x a : ℝ) ≤ passageTime ω x q := by
    intro a ha
    rw [← he, Sym2.mem_iff] at ha
    rcases ha with rfl | rfl
    · have hn : (0 : ℝ) ≤ ω e := (ω e).coe_nonneg
      linarith only [hadd, hn]
    · exact le_rfl
  have hlim : Tendsto (fun k => (passageTime ω x z : ℝ) + passageTime ω z (h k) - passageTime ω x (h k))
      atTop (𝓝 ((passageTime ω x z : ℝ) - B x z)) := by
    have ht := (tendsto_const_nhds (x := (passageTime ω x z : ℝ))).sub (hB x z)
    convert ht using 1
    ext k
    ring
  have hgap : (passageTime ω x z : ℝ) - B x z <
      2 * ((passageTime ω x z : ℝ) - passageTime ω x q) := by
    change (passageTime ω x q : ℝ) + (c + 3) / 2 < _ at hfar
    linarith only [hfar, hsmall]
  have hevent := hlim.eventually (gt_mem_nhds hgap)
  have hsame : ∀ᶠ k in atTop,
      passageTime (PartD.lowerEdge ω e s) z (h k) = passageTime ω z (h k) := by
    filter_upwards [hevent] with k hk
    refine le_antisymm (PartD.fusLow_T_le hs _ _) ?_
    obtain ⟨π, hπ, -⟩ := hω'.2.2 z (h k)
    by_cases hem : (e : Sym2 Vertex) ∈ π.edges
    · obtain ⟨a, b, hab, hcost⟩ := lowered_walk_through_edge (ω := ω) (s := s) (Glue.isPath_of_isGeodesic hω'.1 hπ) hem
      have ha := hend a (hab ▸ Sym2.mem_mk_left a b)
      have hb := hend b (hab ▸ Sym2.mem_mk_right a b)
      have ht₁ := R418.passageTime_tri ω x a z
      have ht₂ := R418.passageTime_tri ω x b (h k)
      have hsym := R418.passageTime_comm ω a z
      have hle : (walkCost (PartD.lowerEdge ω e s) π : ℝ) ≤ passageTime ω z (h k) := by
        rw [hπ]
        exact_mod_cast PartD.fusLow_T_le hs z (h k)
      have hn : (0 : ℝ) ≤ s := s.coe_nonneg
      exfalso
      linarith only [hk, ha, hb, ht₁, ht₂, hsym, hcost, hle, hn]
    · have hcost := PartB.Transfer.walkCost_update_eq_of_not_mem_edges (ω := ω) (s := s) π hem
      rw [← PartD.fusLow_lowerEdge_eq] at hcost
      rw [← hπ, hcost]
      exact Glue.passageTime_le ω π
  have hlower : ∀ k, min (passageTime ω x (h k) : ℝ)
      ((passageTime ω x q : ℝ) - ((ω e : ℝ) - s) + passageTime ω q (h k)) ≤
        passageTime (PartD.lowerEdge ω e s) x (h k) := by
    intro k
    obtain ⟨π, hπ, -⟩ := hω'.2.2 x (h k)
    rw [← hπ]
    by_cases hem : (e : Sym2 Vertex) ∈ π.edges
    · obtain ⟨a, b, hab, hcost⟩ := lowered_walk_through_edge (ω := ω) (s := s) (Glue.isPath_of_isGeodesic hω'.1 hπ) hem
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
  have hl : min (B x z) ((passageTime ω x q : ℝ) - ((ω e : ℝ) - s) + B q z) ≤ B' x z := by
    apply le_of_tendsto_of_tendsto
      ((hB x z).min (tendsto_const_nhds.add (hB q z))) (hB' x z)
    filter_upwards [hsame] with k hk
    have hh := hlower k
    rw [hk]
    have hh' := sub_le_sub_right hh (passageTime ω z (h k) : ℝ)
    rw [← min_sub_sub_right] at hh'
    simpa only [add_sub_assoc] using hh'
  have hcoc := R418.isBusemann_add hB x q z
  change min 0 ((passageTime ω x q : ℝ) - B x q - ((ω e : ℝ) - s)) ≤ _
  rw [min_le_iff] at hl ⊢
  rcases hl with hl | hl
  · exact Or.inl (by linarith only [hl])
  · exact Or.inr (by linarith only [hl, hcoc])

end AnchoredExcessRedrawAux

theorem Route.F661 (hF634 : Stmt.F634) (hF219 : Stmt.F219) : Stmt.F661 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs
  classical
  have : Countable Q := hQ.2.1.to_subtype
  have hBnet : ∀ᵐ ω ∂P, ∀ r ∈ Q, ∀ x, IsBusemann ω (C.G r ω x) (C.B r ω) := by
    have hh : ∀ r : Q, ∀ᵐ ω ∂P, ∀ x, IsBusemann ω (C.G r ω x) (C.B r ω) :=
      fun r => (hC r (hQ.1 r.property)).2
    filter_upwards [ae_all_iff.mpr hh] with ω hω r hr
    exact hω ⟨r, hr⟩
  have hgood : ∀ᵐ ω ∂P, IsMetricConfig ω ∧
      (∀ r ∈ Q, ∀ x, IsBusemann ω (C.G r ω x) (C.B r ω)) ∧
      ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x, O.Gp ρ ω x ∈ rays ω x := by
    filter_upwards [ae_isMetricConfig P hP, hBnet,
      hF219 P hP hμ hQ hC hJ hO] with ω hmet hB hcal
    refine ⟨hmet, hB, fun ρ hρ => ?_⟩
    exact (hcal ρ hρ (O.Gp ρ ω, O.Bp ρ ω)
      (by simp only [mem_insert_iff, mem_singleton_iff, true_or])).2.2.1
  obtain ⟨E, hE, hEP, hgoodE⟩ := AnchoredExcessRedrawAux.exists_borel_full_predicate hgood
  obtain ⟨F, hF, hFP, htail⟩ := hF634 P hP hμ hQ hC hJ hO
  have hfull : P (E ∩ F) = 1 := (mem_ae_iff_prob_eq_one (hE.inter hF)).1 (by
    filter_upwards [(mem_ae_iff_prob_eq_one hE).2 hEP,
      (mem_ae_iff_prob_eq_one hF).2 hFP] with ω hωE hωF
    exact ⟨hωE, hωF⟩)
  refine ⟨E ∩ F, hE.inter hF, hfull, ?_⟩
  intro ω hω ω' hω' x₁ w₀ P₂ ρ n e s hρ _ _ _ _ _ _ _ heq _ _ hs _ j hj c m hfar r hr hsmall
  have hcoal := htail ω hω.2 ω' hω'.2 e s heq hs r hr x₁
  have hB := (hgoodE ω hω.1).2.1 r hr x₁
  have hB' := R418.IsBusemann.of_coalesce ((hgoodE ω' hω'.1).2.1 r hr x₁) hcoal
  subst ω'
  exact AnchoredExcessRedrawAux.busemann_lowered_min (hgoodE _ hω'.1).1 hs
    ((hgoodE ω hω.1).2.2 ρ hρ x₁) hj hB hB' hfar hsmall

end AhlbergHoffman.A2.PartF
