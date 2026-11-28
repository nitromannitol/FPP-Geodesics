/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.AnchoredExcessRedraw.TailSharing
public import AhlbergHoffman.A2.PartF.Stmt.Selector
public import AhlbergHoffman.A2.PartD.Route.Psi.CutOrder
public import AhlbergHoffman.A2.PartA.CyclicOrderAux

/-!
# Measurable selection on the cylinder domain

Helpers for the Borel output segment and the Borel anchored event. Uniqueness of the selected slope is deterministic:
two minimal ends coalesce and hence have the same Busemann slope.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace AnchoredExcessRedrawAux

/-- Minimal rays have the same slope, including outside the probability-one event. -/
theorem rhoStar_unique {C : Canon} {J : Chart} {ω : Config} {w : Vertex}
    {p : List Vertex} {r t : Slope} (hr : IsRhoStar C J ω w p r)
    (ht : IsRhoStar C J ω w p t) : r = t := by
  obtain ⟨g, hg, hgr⟩ := hr.2.2.2
  obtain ⟨h, hh, hht⟩ := ht.2.2.2
  exact PartA.slope_eq_of_busemannLinearTo_coalesce hgr hht
    (PartD.coalesce_of_endsLE_of_endsLE (hg.2 h hh.1) (hh.2 g hg.1))

/-- The admissible slope domain is Borel, by accumulation and countability. -/
theorem measurableSet_slope_domain (hF213 : Stmt.F213) (hF214 : Stmt.F214)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {J : Chart} (hJ : IsChart P μ Q J) : MeasurableSet (slopeSet P ∩ J.int μ) := by
  have hleft := (hF214 P hP hμ hQ hJ).1
  have hdiff : ((slopeSet P ∩ J.int μ) \ accLeft μ (slopeSet P) Q J).Countable :=
    hQ.2.1.mono fun _ h => (hF213 P hP hμ hQ hJ.isChartArc).2.1 h |>.1
  have heq : slopeSet P ∩ J.int μ = accLeft μ (slopeSet P) Q J ∪
      ((slopeSet P ∩ J.int μ) \ accLeft μ (slopeSet P) Q J) := by
    ext r
    have hsub := accLeft_subset μ (slopeSet P) Q J
    constructor
    · intro hr
      by_cases hl : r ∈ accLeft μ (slopeSet P) Q J
      · exact Or.inl hl
      · exact Or.inr ⟨hr, hl⟩
    · rintro (hl | hr)
      · exact hsub hl
      · exact hr.1
  rw [heq]
  exact hleft.union hdiff.measurableSet

/-- Any finite prefix can be extended to a sequence (no geodesicity asserted). -/
theorem exists_sequence_prefix (p : List Vertex) : ∃ g : Ray, PartD.pathPrefix g p.length = p := by
  refine ⟨fun k => p[k - 1]?.getD 0, ?_⟩
  apply List.ext_getElem
  · simp only [PartD.pathPrefix, List.length_map, List.length_range]
  · intro i hi hj
    simp only [PartD.pathPrefix, List.getElem_map, List.getElem_range, Nat.add_sub_cancel]
    simp only [List.getElem?_eq_getElem hj, Option.getD_some]

/-- Change the canonical ray version only outside a specified event. -/
noncomputable def canonOn (E : Set Config) (C : Canon) (g : Ray) : Canon := by
  classical
  exact ⟨fun r ω x => if ω ∈ E then C.G r ω x else g, C.B⟩

/-- Null-set modifications of a canonical version preserve its specification. -/
theorem isCanon_piecewise (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {C : Canon} (hC : IsCanon P C) {E : Set Config} (hE : MeasurableSet E)
    (hfull : ∀ᵐ ω ∂P, ω ∈ E) (g : Ray) :
    IsCanon P (canonOn E C g) := by
  classical
  change IsCanon P ⟨fun r ω x => if ω ∈ E then C.G r ω x else g, C.B⟩
  intro r hr
  obtain ⟨hcan, hbus⟩ := hC r hr
  have hshift : ∀ᵐ ω ∂P, ∀ z : Vertex, latticeShift z ω ∈ E :=
    ae_all_iff.mpr fun z => (hP.ergodic.1 z).quasiMeasurePreserving.ae hfull
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · exact Measurable.of_eval fun x =>
      Measurable.ite hE ((measurable_pi_apply x).comp hcan.1.1) measurable_const
  · filter_upwards [hfull, hcan.1.2.1] with ω hω h
    simpa only [ite_eq_left hω] using h
  · filter_upwards [hfull, hshift, hcan.1.2.2.1] with ω hω hs h x z
    simpa only [ite_eq_left hω, ite_eq_left (hs z)] using h x z
  · filter_upwards [hfull, hcan.1.2.2.2] with ω hω h
    simpa only [ite_eq_left hω] using h
  · filter_upwards [hfull, hcan.2] with ω hω h
    simpa only [ite_eq_left hω] using h
  · filter_upwards [hfull, hbus] with ω hω h
    simpa only [ite_eq_left hω] using h

/-- The selector existence result can be applied to a version whose given cylinder domain avoids all exceptional points. -/
theorem exists_measurable_selection_on_domain (hF604 : Stmt.F604) (hF605 : Stmt.F605)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (w : Vertex) (p : List Vertex) :
    ∃ E : Set Config, MeasurableSet E ∧ P E = 1 ∧
      ∃ D : Set Config, MeasurableSet D ∧ D ⊆ E ∧
        (∀ ω, ω ∈ D ↔ ω ∈ E ∧ ∃ r, IsRhoStar C J ω w p r) ∧
        ∃ r : Config → Slope, (∀ ω ∈ D, IsRhoStar C J ω w p (r ω)) ∧
          Measurable (fun ω : D => r ω) := by
  classical
  obtain ⟨E₁, hE₁, hPE₁, hsel⟩ := exists_borel_full_predicate (hF604 P hP hμ hQ hC hJ hO)
  have hfull₁ := (mem_ae_iff_prob_eq_one hE₁).2 hPE₁
  obtain ⟨g, hg⟩ := exists_sequence_prefix p
  let C' : Canon := canonOn E₁ C g
  have hC' : IsCanon P C' := isCanon_piecewise P hP hC hE₁ hfull₁ g
  have hO' : IsOneSided P μ Q J C' O := by
    filter_upwards [hO, hfull₁] with ω ho hω
    simpa only [OneSideSpec, C', canonOn, canonOn, ite_eq_left hω] using ho
  have hsame : ∀ ω ∈ E₁, ∀ r, IsRhoStar C' J ω w p r ↔ IsRhoStar C J ω w p r := by
    intro ω hω r
    simp only [IsRhoStar, IsGammaMin, IsCutMin, cutLE, C', canonOn, canonOn, ite_eq_left hω]
  let Dom := fun v q => {ω | 1 ≤ q.length ∧
    q ≠ PartD.pathPrefix (C'.G J.rStar ω v) q.length ∧ (PartD.cyl ω v q).Nonempty}
  have hsub : Dom w p ⊆ E₁ := by
    intro ω hω
    by_contra hn
    exact hω.2.1 (by simpa only [C', canonOn, ite_eq_right hn] using hg.symm)
  obtain ⟨E₀, hE₀, hPE₀, hmeas⟩ := hF605 P hP hμ hQ hC' hJ hO' Dom (fun _ _ => rfl)
  let D := E₀ ∩ Dom w p
  have hD : MeasurableSet D := (hmeas w p).1
  have hex : ∀ ω ∈ D, ∃ r, IsRhoStar C' J ω w p r := by
    intro ω hω
    have he := hsub hω.2
    have hd : 1 ≤ p.length ∧ p ≠ PartD.pathPrefix (C.G J.rStar ω w) p.length ∧
        (PartD.cyl ω w p).Nonempty := by
      have hd' := hω.2
      change 1 ≤ p.length ∧ p ≠ PartD.pathPrefix (if ω ∈ E₁ then C.G J.rStar ω w else g) p.length ∧
        (PartD.cyl ω w p).Nonempty at hd'
      rwa [ite_eq_left he] at hd' 
    obtain ⟨r, _, hr, _⟩ := hsel ω he w p hd.1 hd.2.1 hd.2.2
    exact ⟨r, (hsame ω he r).2 hr⟩
  let r : Config → Slope := fun ω => Classical.epsilon (IsRhoStar C' J ω w p)
  have hr : ∀ ω ∈ D, IsRhoStar C' J ω w p (r ω) := fun ω hω => Classical.epsilon_spec (hex ω hω)
  let γ : Config → Ray := fun ω => Classical.epsilon (IsGammaMin C' J ω w p)
  have hγ : ∀ ω ∈ D, IsGammaMin C' J ω w p (γ ω) := by
    intro ω hω
    obtain ⟨γ₀, hγ₀, _⟩ := (hr ω hω).2.2.2
    exact Classical.epsilon_spec ⟨γ₀, hγ₀⟩
  have hmr : Measurable (fun ω : D => r ω) :=
    ((hmeas w p).2 γ r (fun ω hω => ⟨hγ ω hω, hr ω hω⟩)).2
  let E := E₀ ∩ E₁
  have hE : MeasurableSet E := hE₀.inter hE₁
  have hPE : P E = 1 := (mem_ae_iff_prob_eq_one hE).1 (by
    filter_upwards [(mem_ae_iff_prob_eq_one hE₀).2 hPE₀, hfull₁] with ω h₀ h₁
    exact ⟨h₀, h₁⟩)
  refine ⟨E, hE, hPE, D, hD, fun ω hω => ⟨hω.1, hsub hω.2⟩, ?_, r, ?_, hmr⟩
  · intro ω
    constructor
    · intro hω
      exact ⟨⟨hω.1, hsub hω.2⟩, r ω, (hsame ω (hsub hω.2) _).1 (hr ω hω)⟩
    · rintro ⟨hω, t, ht⟩
      refine ⟨hω.1, ht.1, ?_, ht.2.2.1⟩
      simpa only [C', canonOn, ite_eq_left hω.2] using ht.2.1
  · intro ω hω
    exact (hsame ω (hsub hω.2) _).1 (hr ω hω)

end AnchoredExcessRedrawAux
end AhlbergHoffman.A2.PartF
