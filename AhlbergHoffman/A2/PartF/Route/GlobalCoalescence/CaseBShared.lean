/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.GlobalCoalescence.CaseBLimits
public import AhlbergHoffman.A2.PartF.Stmt.GlobalCoalescence
public import AhlbergHoffman.A2.PartD.Route.FlowMeasurableOrder

/-!
# Case B: a shared edge forces coalescence

Uniqueness bounds the possible indices of a fixed edge in
rays from one root. Thus edge use survives a prefix limit. Compatibility
then gives a common tail, which excludes the strict end order.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace GlobalCoalescenceAux

/-- The index of a specified vertex on a rooted geodesic ray is fixed by uniqueness. -/
theorem exists_vertex_index {ω : Config} (hω : IsMetricConfig ω) (x v : Vertex) :
    ∃ n : ℕ, ∀ g ∈ rays ω x, ∀ i, g i = v → i = n := by
  obtain ⟨p, hp, hu⟩ := hω.2.2 x v
  refine ⟨p.length, ?_⟩
  intro g hg i hi
  subst v
  obtain ⟨q, hq, hlen, -⟩ := R418.Trap.exists_walk_of_ray hg i
  have heq := hu q hq
  exact hlen.symm.trans (congrArg SimpleGraph.Walk.length heq)

/-- Edge use is closed within the rooted geodesic rays of a unique-geodesic metric. -/
theorem uses_edge_of_tendsto {ι : Type*} {F : Filter ι} [F.NeBot]
    {ω : Config} (hω : IsMetricConfig ω) {x : Vertex} {gs : ι → Ray} {g : Ray} {e : Edge}
    (ht : Tendsto gs F (𝓝 g))
    (huses : ∀ᶠ i in F, gs i ∈ rays ω x ∧ PartD.RayUsesEdge (gs i) e) :
    PartD.RayUsesEdge g e := by
  obtain ⟨⟨p, q⟩, hpq⟩ := Sym2.mk_surjective (e : Sym2 Vertex)
  obtain ⟨a, ha⟩ := exists_vertex_index hω x p
  obtain ⟨b, hb⟩ := exists_vertex_index hω x q
  have hcoord (k : ℕ) : ∀ᶠ i in F, gs i k = g k :=
    (((continuous_apply k).tendsto g).comp ht).eventually
      (isOpen_discrete {g k} |>.mem_nhds rfl)
  obtain ⟨i, hi, hai, hai', hbi, hbi'⟩ :=
    (huses.and ((hcoord a).and ((hcoord (a + 1)).and ((hcoord b).and (hcoord (b + 1)))))).exists
  obtain ⟨j, hj⟩ := hi.2
  have hjpq : gs i j = p ∧ gs i (j + 1) = q ∨ gs i j = q ∧ gs i (j + 1) = p :=
    Sym2.eq_iff.mp (hj.trans hpq.symm)
  rcases hjpq with h | h
  · have hja := ha (gs i) hi.1 j h.1
    subst j
    exact ⟨a, by rwa [hai, hai'] at hj⟩
  · have hjb := hb (gs i) hi.1 j h.1
    subst j
    exact ⟨b, by rwa [hbi, hbi'] at hj⟩

/-- Compatible rooted rays that meet have a common tail. -/
theorem coalesce_of_common_vertex {G : Vertex → Ray}
    (hcompat : ∀ x k n, G (G x k) n = G x (k + n))
    {x y : Vertex} {i j : ℕ} (hij : G x i = G y j) : Coalesce (G x) (G y) := by
  refine ⟨i, j, fun n => ?_⟩
  rw [← hcompat x i n, hij, hcompat y j n]

/-- A strict cut comparison excludes coalescence, for arbitrary rays. -/
theorem not_cutLT_of_coalesce {C : Canon} {J : Chart} {ω : Config} {x : Vertex} {g h : Ray}
    (hc : Coalesce g h) : ¬ cutLT C J ω x g h := by
  rintro (⟨hg, hh⟩ | H)
  · exact hh (PartA.coalesce_trans (PartA.coalesce_symmetric hc) hg)
  · exact PartA.not_endsCCW_same (PartD.flowOrd_second hc H).rotate.rotate

end GlobalCoalescenceAux

open GlobalCoalescenceAux in
/-- Case B of global coalescence. -/
theorem Route.F645 (hF219 : Stmt.F219) : Stmt.F645 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  have hnet : ∀ᵐ ω ∂P, ∀ q ∈ Q, ∀ x, C.G q ω x ∈ rays ω x :=
    (ae_ball_iff hQ.2.1).mpr fun q hq => (hC q (hQ.1 hq)).1.1.2.1
  have hgood := (ae_isMetricConfig P hP).and
    (hnet.and (hO.and (hF219 P hP hμ hQ hC hJ hO)))
  obtain ⟨E, hE, hPE, hgoodE⟩ := AnchoredExcessRedrawAux.exists_borel_full_predicate hgood
  refine ⟨E, hE, hPE, ?_⟩
  intro ω hω ρ x₁ x₂ e hρ he₁ hseq
  have hm := hgoodE ω hω
  have hρI := accRight_subset μ (slopeSet P) Q J hρ
  have : (rightFilter μ Q J ρ).NeBot := OneSidedLimitsAux.rightFilter_neBot_of_acc hρ
  have hlim := (((hm.2.2.1 ρ hρI x₂ 0).1).1 hρ).1
  obtain ⟨s₀, hs₀, hlt₀, hseq⟩ := hseq
  have hnetF : ∀ᶠ s in rightFilter μ Q J ρ, s ∈ Q ∩ J.arc μ :=
    mem_inf_of_right (mem_principal_self _)
  have hlo : ∀ᶠ s in rightFilter μ Q J ρ, Chart.r ρ < Chart.r s :=
    (tendsto_comap.mono_left inf_le_left).eventually self_mem_nhdsWithin
  have hhi : ∀ᶠ s in rightFilter μ Q J ρ, Chart.r s < Chart.r s₀ :=
    ((tendsto_comap.mono_left inf_le_left).mono_right nhdsWithin_le_nhds).eventually
      (gt_mem_nhds hlt₀)
  have he₂ : PartD.RayUsesEdge (O.Gp ρ ω x₂) e := uses_edge_of_tendsto hm.1 hlim (by
    filter_upwards [hnetF, hlo, hhi] with s hs hlo hhi
    exact ⟨hm.2.1 s hs.1 x₂, hseq s hs hlo hhi⟩)
  have hcompat := (hm.2.2.2 ρ hρI (O.Gp ρ ω, O.Bp ρ ω)
    (by simp only [mem_insert_iff, mem_singleton_iff, true_or])).2.2.2.2
  obtain ⟨i, hi⟩ := he₂
  obtain ⟨j, hj⟩ := he₁
  have hor := Sym2.eq_iff.mp (hi.trans hj.symm)
  have hcoal : Coalesce (O.Gp ρ ω x₂) (O.Gp ρ ω x₁) := by
    rcases hor with h | h
    · exact coalesce_of_common_vertex hcompat h.1
    · exact coalesce_of_common_vertex hcompat h.1
  exact ⟨hcoal, not_cutLT_of_coalesce hcoal⟩

end AhlbergHoffman.A2.PartF
