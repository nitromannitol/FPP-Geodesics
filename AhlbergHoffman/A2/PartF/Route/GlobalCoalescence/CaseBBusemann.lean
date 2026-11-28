/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.GlobalCoalescence.CaseBLowered
public import AhlbergHoffman.A2.PartF.Route.AnchoredExcessRedraw.TailSharingComparison

/-!
# Case A: Busemann values at far vertices

Split a lowered geodesic at the edited edge.
The far-vertex bound excludes such paths eventually; equal
rooted passage times then show that the two Busemann limits agree.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace GlobalCoalescenceAux

/-- Far vertices cannot gain a shortcut through the edited edge. -/
theorem busemann_far_eq {ω : Config} {e : Edge} {s : ℝ≥0}
    (hω' : IsMetricConfig (PartD.lowerEdge ω e s)) (hs : s ≤ ω e)
    {x y : Vertex} {g h : Ray} (hg : g ∈ rays ω x) {j : ℕ}
    (he : s(g j, g (j + 1)) = (e : Sym2 Vertex))
    {B B' : Vertex → Vertex → ℝ} (hB : IsBusemann ω h B)
    (hB' : IsBusemann (PartD.lowerEdge ω e s) h B')
    (hcost : ∀ k, passageTime (PartD.lowerEdge ω e s) y (h k) = passageTime ω y (h k))
    {z : Vertex} {c : ℝ}
    (hsmall : (passageTime ω x z : ℝ) - B x z ≤ c)
    (hfar : (passageTime ω x (g (j + 1)) : ℝ) + passageTime ω x y + c / 2 + 1 <
      passageTime ω x z) : B' y z = B y z := by
  let q := g (j + 1)
  have hend : ∀ a ∈ (e : Sym2 Vertex), (passageTime ω x a : ℝ) ≤ passageTime ω x q := by
    intro a ha
    rw [← he, Sym2.mem_iff] at ha
    rcases ha with rfl | rfl
    · have hadd := R418.passageTime_ray_add hg (Nat.zero_le j) (Nat.le_succ j)
      rw [hg.1] at hadd
      have hn : (0 : ℝ) ≤ passageTime ω (g j) (g (j + 1)) := NNReal.coe_nonneg _
      change (passageTime ω x (g j) : ℝ) ≤ passageTime ω x (g (j + 1))
      linarith only [hadd, hn]
    · exact le_rfl
  have hadd := R418.isBusemann_add hB x y z
  have hbound := (le_abs_self (B x y)).trans (R418.isBusemann_abs_le hB x y)
  have hgap : (passageTime ω x z : ℝ) - B y z <
      2 * ((passageTime ω x z : ℝ) - passageTime ω x q) - passageTime ω x y := by
    change (passageTime ω x q : ℝ) + passageTime ω x y + c / 2 + 1 < _ at hfar
    linarith only [hsmall, hfar, hadd, hbound]
  have hlim : Tendsto (fun k => (passageTime ω x z : ℝ) + passageTime ω z (h k) - passageTime ω y (h k))
      atTop (𝓝 ((passageTime ω x z : ℝ) - B y z)) := by
    convert (tendsto_const_nhds (x := (passageTime ω x z : ℝ))).sub (hB y z) using 1
    ext k
    ring
  have hsame : ∀ᶠ k in atTop,
      passageTime (PartD.lowerEdge ω e s) z (h k) = passageTime ω z (h k) := by
    filter_upwards [hlim.eventually (gt_mem_nhds hgap)] with k hk
    refine le_antisymm (PartD.fusLow_T_le hs _ _) ?_
    obtain ⟨π, hπ, -⟩ := hω'.2.2 z (h k)
    by_cases hem : (e : Sym2 Vertex) ∈ π.edges
    · obtain ⟨a, b, hab, hcost⟩ := AnchoredExcessRedrawAux.lowered_walk_through_edge
        (ω := ω) (s := s) (Glue.isPath_of_isGeodesic hω'.1 hπ) hem
      have ha := hend a (hab ▸ Sym2.mem_mk_left a b)
      have hb := hend b (hab ▸ Sym2.mem_mk_right a b)
      have ht₁ := R418.passageTime_tri ω x a z
      have ht₂ := R418.passageTime_tri ω y b (h k)
      have ht₃ := R418.passageTime_tri ω y x b
      have hsym := R418.passageTime_comm ω a z
      have hsym₂ := R418.passageTime_comm ω y x
      have hle : (walkCost (PartD.lowerEdge ω e s) π : ℝ) ≤ passageTime ω z (h k) := by
        rw [hπ]
        exact_mod_cast PartD.fusLow_T_le hs z (h k)
      have hn : (0 : ℝ) ≤ s := s.coe_nonneg
      exfalso
      linarith only [hk, ha, hb, ht₁, ht₂, ht₃, hsym, hsym₂, hcost, hle, hn]
    · have hcost := PartB.Transfer.walkCost_update_eq_of_not_mem_edges (ω := ω) (s := s) π hem
      rw [← PartD.fusLow_lowerEdge_eq] at hcost
      rw [← hπ, hcost]
      exact Glue.passageTime_le ω π
  apply tendsto_nhds_unique (hB' y z)
  apply (hB y z).congr'
  filter_upwards [hsame] with k hk
  rw [hcost k, hk]

end GlobalCoalescenceAux

open GlobalCoalescenceAux in
/-- Equality of the two Case A Busemann functions at far vertices. -/
theorem Route.F666 (hF665 : Stmt.F665) : Stmt.F666 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs
  have hnet : ∀ᵐ ω ∂P, ∀ q ∈ Q, ∀ x, C.G q ω x ∈ rays ω x :=
    (ae_ball_iff hQ.2.1).mpr fun q hq => (hC q (hQ.1 hq)).1.1.2.1
  obtain ⟨E, hE, hPE, hgoodE⟩ := AnchoredExcessRedrawAux.exists_borel_full_predicate
    ((ae_isMetricConfig P hP).and (hnet.and hO))
  obtain ⟨F, hF, hPF, hstable⟩ := hF665 P hP hμ hQ hC hJ hO hc A₀ Ms hMs
  have hfull : P (E ∩ F) = 1 := (mem_ae_iff_prob_eq_one (hE.inter hF)).1 (by
    filter_upwards [(mem_ae_iff_prob_eq_one hE).2 hPE,
      (mem_ae_iff_prob_eq_one hF).2 hPF] with ω he hf
    exact ⟨he, hf⟩)
  refine ⟨E ∩ F, hE.inter hF, hfull, ?_⟩
  intro ω hω ω' hω' x₁ w₀ P₂ ρ n e s hρ hlen hm hp hl hr hgap hn he he₁ hen hs hd
    x₂ hcut hseq B B' hB hB' c j m hsup hj hfar
  have htime := (hstable ω hω.2 ω' hω'.2 x₁ w₀ P₂ ρ n e s hρ hlen hm hp hl hr hgap hn he
    he₁ hen hs hd x₂ hcut hseq).2.2
  obtain ⟨sj, hsj, hlt, ht, -⟩ := hseq
  have ha := accRight_of_sequence hρ hsj hlt ht
  have hsF := tendsto_rightFilter hsj hlt ht
  have hlim := (((hgoodE ω hω.1).2.2 ρ hρ x₁ 0).1.1 ha).1.comp hsF
  have hg : O.Gp ρ ω x₁ ∈ rays ω x₁ :=
    (PartA.isCompact_rays ω x₁).isClosed.mem_of_tendsto hlim
      (Eventually.of_forall fun i => (hgoodE ω hω.1).2.1 _ (hsj i).1 x₁)
  have hsmall : (passageTime ω x₁ (O.Gp ρ ω x₁ m) : ℝ) - B x₁ (O.Gp ρ ω x₁ m) ≤ c := by
    exact_mod_cast (le_iSup_of_le (O.Gp ρ ω x₁ m)
      (le_iSup_of_le (mem_range_self m) le_rfl)).trans hsup
  subst ω'
  exact busemann_far_eq (hgoodE _ hω'.1).1 hs hg hj hB hB' htime hsmall hfar

end AhlbergHoffman.A2.PartF
