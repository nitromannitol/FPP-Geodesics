/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.GlobalCoalescence.CaseBMeasurable
public import AhlbergHoffman.A2.PartF.Route.GlobalCoalescence.CaseBLimits
public import AhlbergHoffman.A2.PartF.Stmt.GlobalCoalescence
public import AhlbergHoffman.A2.PartF.Stmt.NonCoalescence

/-!
# The noncoalescence event and its observables

Select the unique slope on its Borel cylinder domain,
then substitute it into the jointly Borel prefix, order and limit clauses.
A bound on the supremum is also used. The existence of the slope selector and its Borel slope domain are
additional inputs, as in the Borel anchored event.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace GlobalCoalescenceAux

/-- The specified plus limit is a ray, including isolated slopes. -/
theorem ae_gp_mem_rays (hF213 : Stmt.F213)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x, O.Gp ρ ω x ∈ rays ω x := by
  have hnet := OneSidedLimitsAux.ae_canon_rays_net_for_limits hQ hC
  have hiso := (hF213 P hP hμ hQ hJ.isChartArc).2.2
  filter_upwards [hnet, hO] with ω hn ho ρ hρ x
  by_cases ha : ρ ∈ accRight μ (slopeSet P) Q J
  · have : (rightFilter μ Q J ρ).NeBot := OneSidedLimitsAux.rightFilter_neBot_of_acc ha
    apply (PartA.isCompact_rays ω x).isClosed.mem_of_tendsto (((ho ρ hρ x 0).1.1 ha).1)
    have hnetF : ∀ᶠ q in rightFilter μ Q J ρ, q ∈ Q ∩ J.arc μ :=
      mem_inf_of_right (mem_principal_self _)
    exact hnetF.mono fun q hq => hn q hq.1 x
  · rw [((ho ρ hρ x 0).1.2 ha).1]
    exact hn ρ (hiso ⟨hρ, ha⟩).1 x

end GlobalCoalescenceAux

open GlobalCoalescenceAux in
/-- The Borel noncoalescence event and bounded Busemann excess. -/
theorem Route.F644 (hF605 : Stmt.F605) (hF452 : Stmt.F452) (hF214 : Stmt.F214)
    (hF222 : Stmt.F222) (hF604 : Stmt.F604) (hF213 : Stmt.F213) : Stmt.F644 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs x₁ x₂ w p Encl hEncl
  have hI := AnchoredExcessRedrawAux.measurableSet_slope_domain hF213 hF214 P hP hμ hQ hJ
  obtain ⟨E, hE, hPE, D, hD, _, hdom, r, hr, hmr⟩ :=
    AnchoredExcessRedrawAux.exists_measurable_selection_on_domain hF604 hF605 P hP hμ hQ hC hJ hO w p
  obtain ⟨M₀, hM₀, hPM₀, hjoint⟩ := hF222 P hP hμ hQ hC hJ hO
  obtain ⟨G, hG, hPG, hgood⟩ := AnchoredExcessRedrawAux.exists_borel_full_predicate
    ((ae_gp_mem_rays hF213 P hP hμ hQ hC hJ hO).and (hF452 P hP hμ hQ hC hJ hO))
  let M := M₀ ∩ G
  have hM : MeasurableSet M := hM₀.inter hG
  let inc : M × ↥(slopeSet P ∩ J.int μ) → M₀ × ↥(slopeSet P ∩ J.int μ) :=
    fun v => (⟨v.1, v.1.property.1⟩, v.2)
  have hinc : Measurable inc :=
    ((measurable_subtype_coe.comp measurable_fst).subtype_mk).prodMk measurable_snd
  have hGp (x : Vertex) : Measurable (fun v : M × ↥(slopeSet P ∩ J.int μ) => O.Gp v.2 v.1 x) :=
    ((hjoint x x).1.comp hinc :)
  have hGm (x : Vertex) : Measurable (fun v : M × ↥(slopeSet P ∩ J.int μ) => O.Gm v.2 v.1 x) :=
    ((hjoint x x).2.1.comp hinc :)
  have hBp (x y : Vertex) : Measurable (fun v : M × ↥(slopeSet P ∩ J.int μ) => O.Bp v.2 v.1 x y) :=
    ((hjoint x y).2.2.1.comp hinc :)
  have hBm (x y : Vertex) : Measurable (fun v : M × ↥(slopeSet P ∩ J.int μ) => O.Bm v.2 v.1 x y) :=
    ((hjoint x y).2.2.2.1.comp hinc :)
  have hcoords := measurableSet_enclCoordinates hGp hGm hBp hBm
    (hC J.ρl (hQ.1 hJ.1)).1.1.1
    (hC J.rStar (hQ.1 (OneSidedLimitsAux.chart_rStar_mem_for_limits hQ hJ.1))).1.1.1 Ms x₁ x₂ w p
  have hw : Measurable (fun v : M × ↥(slopeSet P ∩ J.int μ) => (v.1 : Config)) :=
    measurable_subtype_coe.comp measurable_fst
  have hPhi := measurable_pathExcess hw (hGp x₁) (hGp x₂) x₁
  have hPsi := measurable_pathBusemann hw (hGp x₂) x₁ x₂
  have hfull : P (E ∩ M) = 1 := (mem_ae_iff_prob_eq_one (hE.inter hM)).1 (by
    filter_upwards [(mem_ae_iff_prob_eq_one hE).2 hPE, ae_iff.2 hPM₀,
      (mem_ae_iff_prob_eq_one hG).2 hPG] with ω he hm hg
    exact ⟨he, hm, hg⟩)
  have hEnc (ω : Config) (ρ : Slope) : Encl ω ρ ↔ IsRhoStar C J ω w p ρ ∧
      ρ ∈ slopeSet P ∩ J.int μ ∧ enclCoordinates C J O Ms x₁ x₂ w p ω ρ := hEncl ω ρ
  have hBex (ω : Config) (hω : ω ∈ M) (ρ : Slope) (hρ : ρ ∈ slopeSet P ∩ J.int μ) :
      ∃ B, IsBusemann ω (O.Gp ρ ω x₂) B :=
    R418.exists_isBusemann ω ((hgood ω hω.2).1 ρ hρ x₂).2
  have hPhiEq (ω : Config) (ρ : Slope) (B : Vertex → Vertex → ℝ)
      (hB : IsBusemann ω (O.Gp ρ ω x₂) B) :
      pathExcess ω (O.Gp ρ ω x₁) (O.Gp ρ ω x₂) x₁ =
        ⨆ z ∈ Set.range (O.Gp ρ ω x₁), (((passageTime ω x₁ z : ℝ) - B x₁ z : ℝ) : EReal) := by
    simp only [pathExcess, pathBusemann_eq hB, iSup_range]
  refine ⟨E ∩ M, hE.inter hM, hfull, ?_, ?_, ?_, ?_⟩
  · have hm := AnchoredExcessRedrawAux.measurableSet_selected_event hD hM hI hdom hr hmr hcoords
    convert hm using 1
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact and_congr_right fun _ => exists_congr fun ρ => hEnc ω ρ
  · intro T hT
    have hm := AnchoredExcessRedrawAux.measurableSet_selected_event hD hM hI hdom hr hmr
      (f := fun ω ρ => enclCoordinates C J O Ms x₁ x₂ w p ω ρ ∧
        pathExcess ω (O.Gp ρ ω x₁) (O.Gp ρ ω x₂) x₁ ∈ T)
      (hcoords.inter (hT.preimage hPhi))
    convert hm using 1
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hω, ρ, B, hρ, hB, hmem⟩
      exact ⟨hω, ρ, (hEnc ω ρ).1 hρ |>.1, (hEnc ω ρ).1 hρ |>.2.1,
        (hEnc ω ρ).1 hρ |>.2.2, by rwa [hPhiEq ω ρ B hB]⟩
    · rintro ⟨hω, ρ, hstar, hρ, hcoord, hmem⟩
      obtain ⟨B, hB⟩ := hBex ω hω.2 ρ hρ
      exact ⟨hω, ρ, B, (hEnc ω ρ).2 ⟨hstar, hρ, hcoord⟩, hB,
        by rwa [← hPhiEq ω ρ B hB]⟩
  · intro T hT
    have hm := AnchoredExcessRedrawAux.measurableSet_selected_event hD hM hI hdom hr hmr
      (f := fun ω ρ => enclCoordinates C J O Ms x₁ x₂ w p ω ρ ∧
        pathBusemann ω (O.Gp ρ ω x₂) x₁ x₂ ∈ T)
      (hcoords.inter (hT.preimage hPsi))
    convert hm using 1
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hω, ρ, B, hρ, hB, hmem⟩
      exact ⟨hω, ρ, (hEnc ω ρ).1 hρ |>.1, (hEnc ω ρ).1 hρ |>.2.1,
        (hEnc ω ρ).1 hρ |>.2.2, by rwa [pathBusemann_eq hB]⟩
    · rintro ⟨hω, ρ, hstar, hρ, hcoord, hmem⟩
      obtain ⟨B, hB⟩ := hBex ω hω.2 ρ hρ
      exact ⟨hω, ρ, B, (hEnc ω ρ).2 ⟨hstar, hρ, hcoord⟩, hB,
        by rwa [pathBusemann_eq hB] at hmem⟩
  · intro ω hω ρ B hρ hB
    have hc := (hEnc ω ρ).1 hρ
    constructor
    · have hn : 0 ≤ (((passageTime ω x₁ (O.Gp ρ ω x₁ 0) : ℝ) - B x₁ (O.Gp ρ ω x₁ 0) : ℝ) : EReal) := by
        exact_mod_cast sub_nonneg.mpr ((le_abs_self _).trans (R418.isBusemann_abs_le hB _ _))
      exact hn.trans (le_iSup_of_le (O.Gp ρ ω x₁ 0) (le_iSup_of_le (mem_range_self 0) le_rfl))
    · refine iSup₂_le fun z hz => ?_
      have hb := (hgood ω hω.2.2).2 ρ hc.2.1 x₁ x₂ hc.2.2.2.2.2.2 B hB z hz
      exact_mod_cast hb.1.trans hb.2

end AhlbergHoffman.A2.PartF
