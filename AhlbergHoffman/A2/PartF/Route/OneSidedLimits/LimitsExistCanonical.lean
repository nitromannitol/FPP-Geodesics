/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.LimitsExist
public import AhlbergHoffman.A2.PartF.Route.ConeConfinement.BasicHomeomorph
public import AhlbergHoffman.A2.PartF.Stmt.SmoothReduction
public import AhlbergHoffman.A2.PartA.Obligations.TheoremA
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# The canonical value at each bad slope

A countably based approach has a sequence converging
to the slope in the chart. A monotone subsequence and the existence of the canonical limit identify its
canonical limit. Uniqueness then identifies the specified side limit.
Countability of the bad slopes makes these identities simultaneous.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace OneSidedLimitsAux

 theorem tendsto_slope_of_chart_r {ι : Type*} {F : Filter ι}
    {μ : PlaneNorm} {Q : Set Slope} {J : Chart} (hJ : IsChartArc μ Q J)
    {s : ι → Slope} {r : Slope} (hr : r ∈ J.arc μ)
    (hs : ∀ᶠ i in F, s i ∈ J.arc μ) (ht : Tendsto (fun i => Chart.r (s i)) F (𝓝 (Chart.r r))) :
    Tendsto s F (𝓝 r) := by
  have hK := (ConeConfinementAux.chart_arc_compact_preconnected hJ.2.2.2.1 hJ.2.2.2.2.1).1
  apply hK.tendsto_nhds_of_unique_mapClusterPt hs
  intro a ha hc
  have hcr := hc.continuousAt_comp ConeConfinementAux.continuous_chart_r.continuousAt
  have he : Chart.r a = Chart.r r := eq_of_nhds_neBot (hcr.clusterPt.mono ht)
  exact ConeConfinementAux.eq_of_chart_r_eq ha.1 hr.1
    (fun u hu => ConeConfinementAux.contact_vertical_pos hJ.2.2.2.2.2 ha hu)
    (fun u hu => ConeConfinementAux.contact_vertical_pos hJ.2.2.2.2.2 hr hu) he

 theorem exists_seq_in_event {α : Type*} (F : Filter α) [F.NeBot] [IsCountablyGenerated F]
    {V : Set α} (hV : ∀ᶠ i in F, i ∈ V) :
    ∃ s : ℕ → α, (∀ n, s n ∈ V) ∧ Tendsto s atTop F := by
  obtain ⟨s, hs⟩ := F.exists_seq_tendsto
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hs.eventually hV)
  exact ⟨fun n => s (n + N), fun n => hN _ (Nat.le_add_left _ _),
    hs.comp (tendsto_add_atTop_nat N)⟩

 theorem neg_slope_mem_for_limits (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {r : Slope} (hr : r ∈ slopeSet P) : -r ∈ slopeSet P := by
  obtain ⟨a, ha, hea⟩ := PartA.exists_mem_slopeSet_planeRot P hP hr
  obtain ⟨b, hb, heb⟩ := PartA.exists_mem_slopeSet_planeRot P hP ha
  convert hb using 1
  ext x
  rw [heb x, hea (planeRot x)]
  have hrot : planeRot (planeRot x) = -x := by
    ext i
    fin_cases i <;> simp [planeRot]
  simp only [hrot, map_neg, neg_apply]

 theorem ae_side_limit_eq_canonical (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ)
    {C : Canon} (hC : IsCanon P C) {r : Slope} (hr : r ∈ slopeSet P)
    {F : Filter Slope} {s : ℕ → Slope} (hsF : Tendsto s atTop F)
    (hs : ∀ n, s n ∈ slopeSet P) (hne : ∀ n, s n ≠ r) (hlim : Tendsto s atTop (𝓝 r))
    {κ : Slope → Slope} (hκ : Continuous κ) (hκinj : Function.Injective κ)
    (hκD : ∀ q ∈ slopeSet P, κ q ∈ slopeSet P)
    {G : Config → Vertex → Ray} {B : Config → Cocycle}
    (hside : ∀ᵐ ω ∂P, ∀ x y,
      Tendsto (fun q => C.G (κ q) ω x) F (𝓝 (G ω x)) ∧
      Tendsto (fun q => C.B (κ q) ω x y) F (𝓝 (B ω x y))) :
    ∀ᵐ ω ∂P, ∀ x y, G ω x = C.G (κ r) ω x ∧ B ω x y = C.B (κ r) ω x y := by
  have hsupp (q : Slope) (hq : q ∈ slopeSet P) : IsSupporting μ q :=
    PartA.isSupporting_of_isCanonicalFamily P hP μ hμ (hC q hq).1
  obtain ⟨φ, hφ, hmono⟩ := PartA.exists_monotone_subseq_of_supporting
    (fun n => hsupp _ (hκD _ (hs n))) (hsupp _ (hκD r hr))
    (fun n he => hne n (hκinj he)) (hκ.tendsto r |>.comp hlim)
  have hA := PartA.ae_tendsto_of_monotone P hP
    (fun n => κ (s (φ n))) (κ r) (fun n => hκD _ (hs _)) hmono
    ((hκ.tendsto r |>.comp hlim).comp hφ.tendsto_atTop)
    (fun n => C.G (κ (s (φ n)))) (C.G (κ r))
    (fun n => (hC _ (hκD _ (hs _))).1) (hC _ (hκD r hr)).1
  have hBs : ∀ᵐ ω ∂P, ∀ n, IsBusemann ω (C.G (κ (s (φ n))) ω 0) (C.B (κ (s (φ n))) ω) :=
    ae_all_iff.mpr fun n => ((hC _ (hκD _ (hs _))).2).mono fun ω hω => hω 0
  filter_upwards [hA, hBs, (hC _ (hκD r hr)).2, hside] with ω hA hBs hBr hside
  intro x y
  obtain ⟨hG, Bs, Br, hBs', hBr', hstab⟩ := hA
  have hSeq := hsF.comp hφ.tendsto_atTop
  refine ⟨tendsto_nhds_unique (((hside x y).1).comp hSeq) (hG x), ?_⟩
  have he (n : ℕ) : Bs n = C.B (κ (s (φ n))) ω := R418.isBusemann_unique (hBs' n) (hBs n)
  have her : Br = C.B (κ r) ω := R418.isBusemann_unique hBr' (hBr 0)
  have hval : ∀ᶠ n in atTop, C.B (κ (s (φ n))) ω x y = C.B (κ r) ω x y := by
    simpa only [he, her] using hstab x y
  exact tendsto_nhds_unique (((hside x y).2).comp hSeq)
    (tendsto_const_nhds.congr' (hval.mono fun n hn => hn.symm))

 theorem ae_oneSide_eq_canonical (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ)
    {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChartArc μ Q J)
    {r : Slope} (hr : r ∈ slopeSet P ∩ J.int μ)
    {acc : Prop} {F : Filter Slope} [IsCountablyGenerated F]
    (hF : acc → F.NeBot)
    (hV : ∀ᶠ q in F, q ∈ Q ∩ J.arc μ ∧ q ≠ r)
    (hcoord : Tendsto Chart.r F (𝓝 (Chart.r r)))
    {G Gn : Config → Vertex → Ray} {B Bn : Config → Cocycle}
    (hside : ∀ᵐ ω ∂P, ∀ x y, OneSideSpec C acc F r ω x y
      (G ω x) (Gn ω x) (B ω x y) (Bn ω x y)) :
    ∀ᵐ ω ∂P, ∀ x y,
      G ω x = C.G r ω x ∧ B ω x y = C.B r ω x y ∧
      Gn ω x = C.G (-r) ω x ∧ Bn ω x y = C.B (-r) ω x y := by
  classical
  by_cases ha : acc
  · have := hF ha
    obtain ⟨s, hs, hsF⟩ := exists_seq_in_event F hV
    have hlim : Tendsto s atTop (𝓝 r) := tendsto_slope_of_chart_r hJ
      (J.int_subset_arc μ hr.2) (Eventually.of_forall fun n => (hs n).1.2) (hcoord.comp hsF)
    have hp := ae_side_limit_eq_canonical P hP hμ hC hr.1 hsF
      (fun n => hQ.1 (hs n).1.1) (fun n => (hs n).2) hlim continuous_id Function.injective_id
      (fun _ h => h) (hside.mono fun ω hω x y => ⟨((hω x y).1 ha).1, ((hω x y).1 ha).2.1⟩)
    have hn := ae_side_limit_eq_canonical P hP hμ hC hr.1 hsF
      (fun n => hQ.1 (hs n).1.1) (fun n => (hs n).2) hlim continuous_neg neg_injective
      (fun _ h => neg_slope_mem_for_limits P hP h)
      (hside.mono fun ω hω x y => ⟨((hω x y).1 ha).2.2.1, ((hω x y).1 ha).2.2.2⟩)
    filter_upwards [hp, hn] with ω hp hn x y
    exact ⟨(hp x y).1, (hp x y).2, (hn x y).1, (hn x y).2⟩
  · exact hside.mono fun ω hω x y => (hω x y).2 ha

end OneSidedLimitsAux

open OneSidedLimitsAux in
 theorem Route.F218 (hF134 : Stmt.F134) : Stmt.F218 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  have hbad := (hF134 P hP hμ hQ).2.2.2
  apply (ae_ball_iff (hbad.mono inter_subset_left)).mpr
  intro r hr
  have hrD : r ∈ slopeSet P := by
    rcases hr.1 with (h | h) | h
    · exact h.1
    · exact h.1
    · exact hQ.1 h
  have hr' : r ∈ slopeSet P ∩ J.int μ := ⟨hrD, hr.2⟩
  have : IsCountablyGenerated (rightFilter μ Q J r) := by
    unfold rightFilter
    infer_instance
  have : IsCountablyGenerated (leftFilter μ Q J r) := by
    unfold leftFilter
    infer_instance
  have hVR : ∀ᶠ q in rightFilter μ Q J r, q ∈ Q ∩ J.arc μ ∧ q ≠ r := by
    have hh : ∀ᶠ q in rightFilter μ Q J r, Chart.r r < Chart.r q :=
      (tendsto_comap.mono_left inf_le_left).eventually self_mem_nhdsWithin
    filter_upwards [hh,
      (show ∀ᶠ q in rightFilter μ Q J r, q ∈ Q ∩ J.arc μ from
        (eventually_principal.mpr (fun _ h => h)).filter_mono inf_le_right)] with q hq hq'
    exact ⟨hq', fun he => (ne_of_lt hq) (congrArg Chart.r he).symm⟩
  have hVL : ∀ᶠ q in leftFilter μ Q J r, q ∈ Q ∩ J.arc μ ∧ q ≠ r := by
    have hh : ∀ᶠ q in leftFilter μ Q J r, Chart.r q < Chart.r r :=
      (tendsto_comap.mono_left inf_le_left).eventually self_mem_nhdsWithin
    filter_upwards [hh,
      (show ∀ᶠ q in leftFilter μ Q J r, q ∈ Q ∩ J.arc μ from
        (eventually_principal.mpr (fun _ h => h)).filter_mono inf_le_right)] with q hq hq'
    exact ⟨hq', fun he => (ne_of_lt hq) (congrArg Chart.r he)⟩
  have hp := ae_oneSide_eq_canonical P hP hμ hQ hC hJ.isChartArc hr'
    rightFilter_neBot_of_acc hVR tendsto_chart_r_right
    (hO.mono fun ω hω x y => (hω r hr' x y).1)
  have hm := ae_oneSide_eq_canonical P hP hμ hQ hC hJ.isChartArc hr'
    leftFilter_neBot_of_acc hVL tendsto_chart_r_left
    (hO.mono fun ω hω x y => (hω r hr' x y).2)
  filter_upwards [hp, hm] with ω hp hm x y
  exact ⟨(hp x y).1, (hm x y).1, (hp x y).2.1, (hm x y).2.1,
    (hp x y).2.2.1, (hm x y).2.2.1, (hp x y).2.2.2, (hm x y).2.2.2⟩

end AhlbergHoffman.A2.PartF
