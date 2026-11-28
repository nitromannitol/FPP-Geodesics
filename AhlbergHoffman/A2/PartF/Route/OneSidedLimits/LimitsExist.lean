/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.LimitsExistOrder

/-!
# Existence of the one-sided ray limits

The cut-order chain places the canonical rays
in compact rooted intervals away from the reference end. The coordinate
approach makes them eventually monotone inside these intervals.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace OneSidedLimitsAux

 theorem chart_r_interior_bounds (hF230 : Stmt.F230) {μ : PlaneNorm} {Q : Set Slope} {J : Chart}
    (hJ : IsChartArc μ Q J) {ρ : Slope} (hρ : ρ ∈ J.int μ) :
    Chart.r J.ρl < Chart.r ρ ∧ Chart.r ρ < Chart.r J.ρr := by
  have hl : J.ρl ∈ J.arc μ := ⟨hJ.2.2.2.1, Or.inl rfl⟩
  have hr : J.ρr ∈ J.arc μ := ⟨hJ.2.2.2.2.1, Or.inr (Or.inl rfl)⟩
  exact ⟨hF230 hJ.2.2.2.2.2 _ hl _ (J.int_subset_arc μ hρ)
    (Or.inl ⟨rfl, (PartA.slopeCCW_pairwise_ne hρ.2).2.1⟩),
    hF230 hJ.2.2.2.2.2 _ (J.int_subset_arc μ hρ) _ hr (Or.inr hρ.2)⟩

 theorem ae_canon_rays_net_for_limits {P : Measure Config} {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) :
    ∀ᵐ ω ∂P, ∀ q ∈ Q, ∀ x : Vertex, C.G q ω x ∈ rays ω x :=
  (ae_ball_iff hQ.2.1).mpr fun q hq => (hC q (hQ.1 hq)).1.1.2.1

 theorem chart_rStar_mem_for_limits {D Q : Set Slope} (hQ : IsSlopeNet D Q) {J : Chart}
    (hl : J.ρl ∈ Q) : J.rStar ∈ Q := by
  obtain ⟨q, hq, he⟩ := (hQ.2.2.2.2 J.ρl hl).1
  convert hq using 1
  ext x
  exact (he x).symm

 theorem tendsto_chart_r_right {μ : PlaneNorm} {Q : Set Slope} {J : Chart} {ρ : Slope} :
    Tendsto Chart.r (rightFilter μ Q J ρ) (𝓝 (Chart.r ρ)) :=
  (tendsto_comap.mono_left inf_le_left).mono_right nhdsWithin_le_nhds

 theorem tendsto_chart_r_left {μ : PlaneNorm} {Q : Set Slope} {J : Chart} {ρ : Slope} :
    Tendsto Chart.r (leftFilter μ Q J ρ) (𝓝 (Chart.r ρ)) :=
  (tendsto_comap.mono_left inf_le_left).mono_right nhdsWithin_le_nhds

end OneSidedLimitsAux

open OneSidedLimitsAux in
 theorem Route.F215 (hF210 : Stmt.F210) (hF230 : Stmt.F230) : Stmt.F215 := by
  intro P _ hP μ hμ Q hQ C hC J hJ
  filter_upwards [ae_isMetricConfig P hP, ae_canon_rays_net_for_limits hQ hC,
    hF210 P hP hμ hQ hC hJ.isChartArc] with ω hω hg hchain
  intro ρ hρ x
  have hl : J.ρl ∈ Q ∩ J.arc μ := ⟨hJ.1, hJ.2.2.2.1, Or.inl rfl⟩
  have hr : J.ρr ∈ Q ∩ J.arc μ := ⟨hJ.2.1, hJ.2.2.2.2.1, Or.inr (Or.inl rfl)⟩
  have hbounds := chart_r_interior_bounds hF230 hJ.isChartArc hρ.2
  have hends := hchain x J.ρl hl J.ρr hr (hbounds.1.trans hbounds.2)
  let E := C.G J.rStar ω x
  have hE : E ∈ rays ω x := hg _ (chart_rStar_mem_for_limits hQ hJ.1) x
  have heq (g : Ray) : Coalesce g g := ⟨0, 0, fun _ => rfl⟩
  have hne (g : Ray) (h : PartD.EndsLT E E g) : g ≠ E := by
    rintro rfl
    exact h.not_endsLE (Or.inl (heq E))
  have hGr : C.G J.ρr ω x ≠ E := hne _ hends.1
  have hGn : C.G (-J.ρr) ω x ≠ E := by
    apply hne
    exact (hends.1.endsLE.trans (hends.2.1.trans hends.2.2.1.endsLE)).trans_endsLT hends.2.2.2.2.1
  let V : Set Slope := {q | q ∈ Q ∩ J.arc μ ∧ Chart.r J.ρl < Chart.r q ∧ Chart.r q < Chart.r J.ρr}
  have hK (q : Slope) (hq : q ∈ V) :
      (C.G q ω x ∈ rays ω x ∧ PartD.EndsLE E (C.G J.ρr ω x) (C.G q ω x) ∧
        PartD.EndsLE E (C.G q ω x) (C.G J.ρl ω x)) ∧
      (C.G (-q) ω x ∈ rays ω x ∧ PartD.EndsLE E (C.G (-J.ρr) ω x) (C.G (-q) ω x) ∧
        PartD.EndsLE E (C.G (-q) ω x) (C.G (-J.ρl) ω x)) := by
    have ha := hchain x J.ρl hl q hq.1 hq.2.1
    have hb := hchain x q hq.1 J.ρr hr hq.2.2
    exact ⟨⟨hg q hq.1.1 x, hb.2.2.1.endsLE, ha.2.2.1.endsLE⟩,
      ⟨hg (-q) (net_neg_closed_for_limits hQ hq.1.1) x,
        hb.2.2.2.2.2.2.1.endsLE, ha.2.2.2.2.2.2.1.endsLE⟩⟩
  have hlimit (W : Set Slope) (F : Filter Slope) (hF : F.NeBot) (hV : ∀ᶠ q in F, q ∈ W)
      (hs : (∀ a ∈ W, ∀ᶠ q in F, Chart.r q < Chart.r a) ∨
        ∀ a ∈ W, ∀ᶠ q in F, Chart.r a < Chart.r q)
      (f : Slope → Ray) (L U : Ray) (hL : L ∈ rays ω x) (hU : U ∈ rays ω x)
      (hLU : PartD.EndsLE E L U) (hLE : L ≠ E)
      (hf : ∀ q ∈ W, f q ∈ rays ω x ∧ PartD.EndsLE E L (f q) ∧ PartD.EndsLE E (f q) U)
      (hm : ∀ a ∈ W, ∀ b ∈ W, Chart.r a < Chart.r b → PartD.EndsLE E (f b) (f a)) :
      ∃ g : Ray, Tendsto f F (𝓝 g) := by
    have := hF
    have hne (q : Slope) (hq : q ∈ W) : f q ≠ E := by
      intro he
      exact PartD.cutCylinder_not_endsLE_cut hω hE hL hLE (he ▸ (hf q hq).2.1)
    apply exists_ray_limit_of_eventually_ordered hω hE hL hU hLU hLE hV hf
    rcases hs with hs | hs
    · right
      intro a ha
      filter_upwards [hV, hs a ha] with q hq hqa
      exact (PartD.cutCylinder_endsLE_iff_cutRayCode_le hω hE
        (hf a ha).1 (hf q hq).1 (hne a ha) (hne q hq)).mp (hm q hq a ha hqa)
    · left
      intro a ha
      filter_upwards [hV, hs a ha] with q hq haq
      exact (PartD.cutCylinder_endsLE_iff_cutRayCode_le hω hE
        (hf q hq).1 (hf a ha).1 (hne q hq) (hne a ha)).mp (hm a ha q hq haq)
  have hboth (W : Set Slope) (hWV : W ⊆ V) (F : Filter Slope) (hF : F.NeBot) (hv : ∀ᶠ q in F, q ∈ W)
      (hs : (∀ a ∈ W, ∀ᶠ q in F, Chart.r q < Chart.r a) ∨
        ∀ a ∈ W, ∀ᶠ q in F, Chart.r a < Chart.r q) :
      (∃ g : Ray, Tendsto (fun q => C.G q ω x) F (𝓝 g)) ∧
        ∃ g : Ray, Tendsto (fun q => C.G (-q) ω x) F (𝓝 g) := by
    constructor
    · exact hlimit W F hF hv hs _ _ _ (hg _ hr.1 x) (hg _ hl.1 x)
        (hends.2.2.1.endsLE) hGr (fun q hq => (hK q (hWV hq)).1)
        (fun a ha b hb hab => (hchain x a (hWV ha).1 b (hWV hb).1 hab).2.2.1.endsLE)
    · exact hlimit W F hF hv hs _ _ _
        (hg _ (net_neg_closed_for_limits hQ hr.1) x)
        (hg _ (net_neg_closed_for_limits hQ hl.1) x)
        hends.2.2.2.2.2.2.1.endsLE hGn (fun q hq => (hK q (hWV hq)).2)
        (fun a ha b hb hab => (hchain x a (hWV ha).1 b (hWV hb).1 hab).2.2.2.2.2.2.1.endsLE)
  constructor
  · intro ha
    have hrv := tendsto_chart_r_right (μ := μ) (Q := Q) (J := J) (ρ := ρ)
    have hside : ∀ᶠ q in rightFilter μ Q J ρ, Chart.r ρ < Chart.r q :=
      (tendsto_comap.mono_left inf_le_left).eventually self_mem_nhdsWithin
    have hV : ∀ᶠ q in rightFilter μ Q J ρ, q ∈ V ∩ {q | Chart.r ρ < Chart.r q} := by
      filter_upwards [hrv.eventually (Ioo_mem_nhds hbounds.1 hbounds.2), hside,
        (show ∀ᶠ q in rightFilter μ Q J ρ, q ∈ Q ∩ J.arc μ from
          (eventually_principal.mpr (fun _ h => h)).filter_mono inf_le_right)] with q hq hs hq'
      exact ⟨⟨hq', hq⟩, hs⟩
    apply hboth _ inter_subset_left _ (rightFilter_neBot_of_acc ha) hV
    left
    intro a haV
    exact hrv.eventually (gt_mem_nhds haV.2)
  · intro ha
    have hrv := tendsto_chart_r_left (μ := μ) (Q := Q) (J := J) (ρ := ρ)
    have hside : ∀ᶠ q in leftFilter μ Q J ρ, Chart.r q < Chart.r ρ :=
      (tendsto_comap.mono_left inf_le_left).eventually self_mem_nhdsWithin
    have hV : ∀ᶠ q in leftFilter μ Q J ρ, q ∈ V ∩ {q | Chart.r q < Chart.r ρ} := by
      filter_upwards [hrv.eventually (Ioo_mem_nhds hbounds.1 hbounds.2), hside,
        (show ∀ᶠ q in leftFilter μ Q J ρ, q ∈ Q ∩ J.arc μ from
          (eventually_principal.mpr (fun _ h => h)).filter_mono inf_le_right)] with q hq hs hq'
      exact ⟨⟨hq', hq⟩, hs⟩
    apply hboth _ inter_subset_left _ (leftFilter_neBot_of_acc ha) hV
    right
    intro a haV
    exact hrv.eventually (lt_mem_nhds haV.2)

end AhlbergHoffman.A2.PartF
