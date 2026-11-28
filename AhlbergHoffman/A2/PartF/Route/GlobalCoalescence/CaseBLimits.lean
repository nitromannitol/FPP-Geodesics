/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.AnchoredExcessRedraw.TailSharing
public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.LimitsExistCalibration
public import AhlbergHoffman.A2.PartD.Route.FusionLowering

/-! # Sequence limits and costs for the global coalescence argument -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace GlobalCoalescenceAux

/-- A sequence approaching the coordinate from above approaches in the right filter. -/
theorem tendsto_rightFilter {μ : PlaneNorm} {Q : Set Slope} {J : Chart} {ρ : Slope}
    {sj : ℕ → Slope} (hq : ∀ i, sj i ∈ Q ∩ J.arc μ)
    (hlt : ∀ i, Chart.r ρ < Chart.r (sj i))
    (ht : Tendsto (fun i => Chart.r (sj i)) atTop (𝓝 (Chart.r ρ))) :
    Tendsto sj atTop (rightFilter μ Q J ρ) := by
  apply tendsto_inf.mpr
  constructor
  · exact tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr
      ⟨ht, Eventually.of_forall hlt⟩)
  · exact tendsto_principal.mpr (Eventually.of_forall hq)

/-- Such a sequence certifies right accumulation. -/
theorem accRight_of_sequence {μ : PlaneNorm} {D Q : Set Slope} {J : Chart} {ρ : Slope}
    (hρ : ρ ∈ D ∩ J.int μ) {sj : ℕ → Slope} (hq : ∀ i, sj i ∈ Q ∩ J.arc μ)
    (hlt : ∀ i, Chart.r ρ < Chart.r (sj i))
    (ht : Tendsto (fun i => Chart.r (sj i)) atTop (𝓝 (Chart.r ρ))) :
    ρ ∈ accRight μ D Q J := by
  refine ⟨hρ.1, hρ.2, fun ε hε => ?_⟩
  obtain ⟨i, hi⟩ := (ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).exists
  exact ⟨sj i, hq i, hlt i, hi⟩

/-- Prefix limits preserve the assertion that an edge is avoided. -/
theorem avoids_edge_of_tendsto {ι : Type*} {F : Filter ι} [F.NeBot]
    {gs : ι → Ray} {g : Ray} {e : Edge} (ht : Tendsto gs F (𝓝 g))
    (ha : ∀ᶠ i in F, ¬ PartD.RayUsesEdge (gs i) e) : ¬ PartD.RayUsesEdge g e := by
  rintro ⟨j, hj⟩
  have hcoord (k : ℕ) : ∀ᶠ i in F, gs i k = g k :=
    (((continuous_apply k).tendsto g).comp ht).eventually
      (isOpen_discrete {g k} |>.mem_nhds rfl)
  obtain ⟨i, hi, hi₀, hi₁⟩ := (ha.and ((hcoord j).and (hcoord (j + 1)))).exists
  exact hi ⟨j, by rw [hi₀, hi₁]; exact hj⟩

/-- A lowered geodesic ray avoiding the edited edge has the same rooted passage times. -/
theorem passageTime_eq_of_avoids {ω : Config} {e : Edge} {s : ℝ≥0}
    (hs : s ≤ ω e) {x : Vertex} {g : Ray}
    (hg : g ∈ rays (PartD.lowerEdge ω e s) x) (ha : ¬ PartD.RayUsesEdge g e) (k : ℕ) :
    passageTime (PartD.lowerEdge ω e s) x (g k) = passageTime ω x (g k) := by
  obtain ⟨p, hp, hlen, hag⟩ := R418.Trap.exists_walk_of_ray hg k
  have hnot := PartD.fusLow_not_mem_edges p (fun i hi => hag i (hlen ▸ hi)) ha
  have hcost := PartB.Transfer.walkCost_update_eq_of_not_mem_edges (ω := ω) (s := s) p hnot
  rw [← PartD.fusLow_lowerEdge_eq] at hcost
  have hgeo := PartB.Transfer.isGeodesic_of_update_of_not_mem_edges hs
    (by rwa [← PartD.fusLow_lowerEdge_eq]) hnot
  rw [← hp, hcost, hgeo]

end GlobalCoalescenceAux
end AhlbergHoffman.A2.PartF
