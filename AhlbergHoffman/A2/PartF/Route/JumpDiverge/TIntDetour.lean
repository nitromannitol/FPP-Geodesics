/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.JumpDiverge
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartF.Stmt.DetourCost
public import AhlbergHoffman.A2.PartF.Route.NonCoalescence.FinalDetour
public import AhlbergHoffman.A2.PartF.Route.NonCoalescence.BoundAvoid
public import AhlbergHoffman.A2.Shape.GeodesicsAux

/-!
# Zero detour cost from eventual calibration

Unique geodesics separate different prefixes. A far
calibrated vertex supplies competitors avoiding each fixed forbidden segment.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace JumpDivergeAux

/-- Equality in the triangle inequality puts the intermediate vertex on the unique prefix. -/
theorem mem_prefix_of_triangle_eq {ω : Config} (hω : IsMetricConfig ω) {g : Ray}
    (hg : g ∈ rays ω 0) (j : ℕ) (z : Vertex)
    (heq : (passageTime ω 0 z : ℝ) + passageTime ω z (g j) = passageTime ω 0 (g j)) :
    ∃ i ≤ j, g i = z := by
  obtain ⟨p, hp, -⟩ := hω.2.2 0 z
  obtain ⟨r, hr, -⟩ := hω.2.2 z (g j)
  have hpr : IsGeodesic ω (p.append r) := by
    unfold IsGeodesic
    rw [Glue.walkCost_append, hp, hr]
    exact_mod_cast heq
  obtain ⟨hg0, hadj, hgeo⟩ := hg
  have hpref : (p.append r).copy hg0.symm rfl = Glue.rayPrefix g hadj j :=
    Glue.eq_rayPrefix_of_isGeodesic hω.2.2 hadj hgeo j _ (by simpa [IsGeodesic, Glue.walkCost_copy, hg0] using hpr)
  have hz : z ∈ (Glue.rayPrefix g hadj j).support := by
    rw [← hpref, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_append]
    exact List.mem_append.mpr (Or.inl p.end_mem_support)
  rw [Glue.support_rayPrefix] at hz
  obtain ⟨i, hi, hiz⟩ := List.mem_map.mp hz
  exact ⟨i, by simpa using List.mem_range.mp hi, hiz⟩

/-- Different finite prefixes force the later vertices of one ray off the other ray. -/
theorem ray_avoids_after_different_prefix {ω : Config} (hω : IsMetricConfig ω) {g h : Ray}
    (hg : g ∈ rays ω 0) (hh : h ∈ rays ω 0) {k₀ : ℕ}
    (hne : PartD.pathPrefix h k₀ ≠ PartD.pathPrefix g k₀) :
    ∀ j, k₀ ≤ j → ∀ i, h j ≠ g i := by
  intro j hj i he
  obtain ⟨hji, hagree⟩ := Glue.treeLike_of_mem_rays hω.2.2 hh hg j i he
  apply hne
  unfold PartD.pathPrefix
  apply List.map_congr_left
  intro a ha
  exact hagree (a + 1) (by have := List.mem_range.mp ha; omega)

/-- Geodesics to remote vertices of a ray avoid a finite prefix if the Busemann excess vanishes. -/
theorem eventually_avoid_prefix_of_tight {ω : Config} (hω : IsMetricConfig ω) {g : Ray}
    (hg : g ∈ rays ω 0) {B : Vertex → Vertex → ℝ} (hB : IsBusemann ω g B)
    {z : Vertex} (hz : B 0 z = (passageTime ω 0 z : ℝ)) (m : ℕ)
    (havoid : ∀ j ≤ m, g j ≠ z) :
    ∀ᶠ k in atTop, ∀ p : grid.Walk z (g k), IsGeodesic ω p →
      ∀ j ≤ m, g j ∉ p.support := by
  have hall : ∀ j ∈ Finset.range (m + 1), ∀ᶠ k in atTop,
      ∀ p : grid.Walk z (g k), IsGeodesic ω p → g j ∉ p.support := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_contra hno
    have hf : ∃ᶠ k in atTop, ∃ p : grid.Walk z (g k), IsGeodesic ω p ∧ g j ∈ p.support := by
      simpa only [not_eventually, not_forall, not_imp, not_not, exists_prop] using hno
    have hlim := (hB z 0).const_add (passageTime ω 0 z : ℝ)
    have hanti := NonCoalescenceAux.busemann_antisymm hB 0 z
    have hlim0 : Tendsto (fun k : ℕ => (passageTime ω 0 z : ℝ) +
        ((passageTime ω z (g k) : ℝ) - passageTime ω 0 (g k))) atTop (𝓝 0) := by
      simpa only [hanti, hz, add_neg_cancel] using hlim
    have hfreq : ∃ᶠ k in atTop, (passageTime ω 0 z : ℝ) +
        ((passageTime ω z (g k) : ℝ) - passageTime ω 0 (g k)) =
          passageTime ω 0 z + passageTime ω z (g j) - passageTime ω 0 (g j) := by
      refine (hf.and_eventually (eventually_ge_atTop j)).mono ?_
      rintro k ⟨⟨p, hp, hmem⟩, hjk⟩
      have h1 := NonCoalescenceAux.passageTime_add_of_isGeodesic_of_mem_support hp hmem
      have h2 := R418.passageTime_ray_add hg (Nat.zero_le j) hjk
      rw [hg.1] at h2
      linarith
    have heq := NonCoalescenceAux.eq_of_tendsto_of_frequently_eq hlim0 hfreq
    obtain ⟨i, hij, hiz⟩ := mem_prefix_of_triangle_eq hω hg j z (by linarith)
    exact havoid i (hij.trans hjm) hiz
  filter_upwards [(Filter.eventually_all_finset _).mpr hall] with k hk p hp j hj
  exact hk j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) p hp

end JumpDivergeAux

theorem Route.F554 (hF401 : Stmt.F401) (hF219 : Stmt.F219) : Stmt.F554 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  filter_upwards [ae_isMetricConfig P hP, hF219 P hP hμ hQ hC hJ hO] with ω hω h219
  intro ρ hρ I Pstar g hg _ hne q hq htight
  have hgr : g ∈ rays ω 0 := by
    rcases hg with rfl | rfl
    · exact (h219 ρ hρ (O.Gp ρ ω, O.Bp ρ ω) (Set.mem_insert _ _)).2.2.1 0
    · exact (h219 ρ hρ (O.Gm ρ ω, O.Bm ρ ω)
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _))).2.2.1 0
  have hqr : (fun n : ℕ => q n) ∈ rays ω 0 := by
    refine ⟨hq.1, ?_⟩
    simpa only [zero_add] using (Qbi.isBigeodesic hq) 0
  have hpref : PartD.pathPrefix (fun n : ℕ => q n) Pstar.length ≠
      PartD.pathPrefix g Pstar.length := by
    rw [hq.2.2.2.2]
    exact hne
  have hdisj := JumpDivergeAux.ray_avoids_after_different_prefix hω hgr hqr hpref
  obtain ⟨R₀, hR₀⟩ := htight
  obtain ⟨B, hB⟩ := R418.exists_isBusemann ω hqr.2
  apply le_antisymm ?_ ((hF401 ω).1 q (Qbi.isBigeodesic hq) Pstar.length)
  refine iSup₂_le fun m hm => ?_
  apply NonCoalescenceAux.ereal_le_coe_of_forall_pos
  intro ε hε
  let R := max R₀ (m + 1)
  have hRm : m < R := (Nat.lt_succ_self m).trans_le (le_max_right _ _)
  have hzT := hR₀ R (le_max_left _ _) B hB
  have havoid : ∀ j ≤ m, q (j : ℤ) ≠ g R := by
    intro j hj heq
    have := (Glue.treeLike_of_mem_rays hω.2.2 hqr hgr j R heq).1
    omega
  have hev := JumpDivergeAux.eventually_avoid_prefix_of_tight hω hqr hB hzT m havoid
  have hlim := (hB (g R) 0).const_add (passageTime ω 0 (g R) : ℝ)
  have hanti := NonCoalescenceAux.busemann_antisymm hB 0 (g R)
  have hlim0 : Tendsto (fun k : ℕ => (passageTime ω 0 (g R) : ℝ) +
      ((passageTime ω (g R) (q (k : ℤ)) : ℝ) - passageTime ω 0 (q (k : ℤ))))
      atTop (𝓝 0) := by
    simpa only [hanti, hzT, add_neg_cancel] using hlim
  obtain ⟨k, hkavoid, hkε, hmk⟩ :=
    (hev.and ((hlim0.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop m))).exists
  obtain ⟨p, hp, -⟩ := hω.2.2 (g R) (q (k : ℤ))
  obtain ⟨hg0, hadj, hgeo⟩ := hgr
  let pg : grid.Walk 0 (g R) := (Glue.rayPrefix g hadj R).copy hg0 rfl
  have hpg : IsGeodesic ω pg := by
    simpa only [pg, IsGeodesic, Glue.walkCost_copy, hg0] using
      Glue.isGeodesic_rayPrefix hadj hgeo R
  let π := (pg.append p).bypass
  have hπp : π.IsPath := SimpleGraph.Walk.bypass_isPath _
  have hπd : Disjoint {e | e ∈ π.edges} (segEdges (fun n : ℕ => q n) Pstar.length m) := by
    rw [Set.disjoint_left]
    intro e he hseg
    obtain ⟨j, hj, hjm, rfl⟩ := hseg
    have he' := SimpleGraph.Walk.edges_bypass_subset_edges _ he
    simp only [SimpleGraph.Walk.edges_append, List.mem_append] at he'
    rcases he' with he' | he'
    · have hv := SimpleGraph.Walk.fst_mem_support_of_mem_edges _ he'
      simp only [pg, SimpleGraph.Walk.support_copy, Glue.support_rayPrefix] at hv
      obtain ⟨i, -, hi⟩ := List.mem_map.mp hv
      exact hdisj j hj i hi.symm
    · exact hkavoid p hp j hjm.le (SimpleGraph.Walk.fst_mem_support_of_mem_edges _ he')
  have hπcost : (walkCost ω π : ℝ) ≤ passageTime ω 0 (g R) + passageTime ω (g R) (q (k : ℤ)) := by
    have hh := A2.walkCost_bypass_le ω (pg.append p)
    rw [Glue.walkCost_append, hpg, hp] at hh
    exact_mod_cast hh
  refine (NonCoalescenceAux.detourCost_le_of_competitor (Qbi.isBigeodesic hq) hm hmk
    hq.1.symm rfl π hπp hπd).trans (EReal.coe_le_coe_iff.mpr ?_)
  linarith

end AhlbergHoffman.A2.PartF
