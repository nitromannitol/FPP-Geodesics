/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpDiverge.TInt2Sites
public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.BasicMeasurable
public import AhlbergHoffman.A2.PartF.Stmt.Chart
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits

/-!
# Measurability of the interior Palm observables

The interior sites have measurable fibers:
their membership is a countable union over the original Palm site indices.
The joint Borel one-sided cocycles are then evaluated at those sites.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace JumpDivergeAux

/-- The two neighboring interior sites are a.e. measurable under the recurrent restriction. -/
theorem aemeasurable_interior_neighbors (hF500 : Stmt.F500) (hF503 : Stmt.F503)
    (hF506 : Stmt.F506) (hF508 : Stmt.F508) (hF509 : Stmt.F509)
    (hF511 : Stmt.F511) (hF512 : Stmt.F512) (hF513 : Stmt.F513)
    (hF544 : Stmt.F544) (hF546 : Stmt.F546) :
∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ)
    (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    {Y : Config → Slope → ℤ → Vertex}
    (_ : IsIntSiteData μ C J t₀ (H₀ : ℝ) (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) Y),
    ∀ n : ℤ, n = 1 ∨ n = -1 →
      AEMeasurable (fun z : Config × Slope => Y z.1 z.2 n)
        (Q₀.restrict (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R)) := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀ hA X hX R hR Q₀ hQ₀ Y hY
  classical
  obtain ⟨_, hsupp, _, _, _, _, hac⟩ := hF506 P hP hμ hQ hC hJ hc H₀ hH₀ hA hQ₀
  have lift_ae {p : Config → Prop} (h : ∀ᵐ ω ∂P, p ω) : ∀ᵐ z ∂Q₀, p z.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hac.ae_le h)
  have hs : ∀ᵐ z ∂Q₀, z ∈ palmSpace μ C J t₀ (H₀ : ℝ) := ae_iff.2 hsupp
  have hsites := aemeasurable_palm_sites hF500 hF503 hF506 hF508 hF509 hF511 hF512 hF513
    P hP hμ hQ hC hJ hc H₀ hH₀ hA hX hR hQ₀
  obtain ⟨hT, hRm⟩ := hF512 P hP hμ hQ hC hJ hc H₀ hH₀ hA hX hR hQ₀
  obtain ⟨hTm, hRmap⟩ := hF513 P hP hμ hQ hC hJ hc H₀ hH₀ hA hX hR hQ₀
  let U := palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R
  have hU : NullMeasurableSet U Q₀ :=
    (hF544 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀).2.1
  have hpre (m : ℤ) : NullMeasurableSet {z | zIter (siteShift X) R m z ∈ U} Q₀ := by
    cases m with
    | ofNat n => exact nullMeasurable_iterate_preimage hT hTm hU n
    | negSucc n => exact nullMeasurable_iterate_preimage hRm hRmap hU (n + 1)
  let E (y : Vertex) : Set (Config × Slope) :=
    ⋃ m : ℤ, {z | X z.1 z.2 m = y} ∩ {z | zIter (siteShift X) R m z ∈ U}
  have hEm (y : Vertex) : NullMeasurableSet (E y) Q₀ :=
    NullMeasurableSet.iUnion fun m =>
      ((hsites m).nullMeasurable (measurableSet_singleton y)).inter (hpre m)
  have he : ∀ᵐ z ∂Q₀, ∀ y : Vertex,
      z ∈ E y ↔ y ∈ intHorizontalSet μ C J t₀ (H₀ : ℝ) U z.1 z.2 := by
    filter_upwards [hs, lift_ae (hF508 P hP hμ hQ hC hJ hc H₀ hH₀ hX),
      lift_ae (hF511 P hP hμ hQ hC hJ hc H₀ hH₀ hX hR)] with z hs henum hi y
    simp only [E, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨m, rfl, hm⟩
      refine ⟨(henum z.2 hs).2.2 ▸ mem_range_self m, ?_⟩
      rwa [hi z.2 hs m] at hm
    · rintro ⟨hy, hmem⟩
      obtain ⟨m, hm⟩ := (henum z.2 hs).2.2.symm ▸ hy
      refine ⟨m, hm, ?_⟩
      rwa [hi z.2 hs m, hm]
  have hmembership (y : Vertex) :
      NullMeasurableSet {z : Config × Slope |
        y ∈ intHorizontalSet μ C J t₀ (H₀ : ℝ) U z.1 z.2} (Q₀.restrict U) := by
    apply ((hEm y).congr (he.mono fun z hz => propext (hz y))).mono
    exact Measure.restrict_le_self
  have henum : ∀ᵐ z ∂(Q₀.restrict U),
      IsOrderedEnumeration (intHorizontalSet μ C J t₀ (H₀ : ℝ) U z.1 z.2) (Y z.1 z.2) := by
    filter_upwards [ae_restrict_of_ae (lift_ae
      (hF546 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hY)), ae_restrict_mem₀ hU] with z hz hmem
    exact (hz z.2 hmem).1
  exact aemeasurable_neighbors_of_membership hmembership henum

/-- A countable choice of a.e. measurable scalar functions is a.e. measurable. -/
theorem aemeasurable_vertex_evaluation {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f : Vertex → α → ℝ} (hf : ∀ v, AEMeasurable (f v) ν)
    {v : α → Vertex} (hv : AEMeasurable v ν) :
    AEMeasurable (fun z => f (v z) z) ν := by
  have hm : Measurable (fun p : Vertex × α => (hf p.1).mk (f p.1) p.2) :=
    measurable_from_prod_countable_right fun w => (hf w).measurable_mk
  apply (hm.comp_aemeasurable (hv.prodMk aemeasurable_id)).congr
  filter_upwards [ae_all_iff.2 (fun w => (hf w).ae_eq_mk)] with z hz
  exact (hz (v z)).symm

end JumpDivergeAux

/-- Both cocycle increments at the neighboring interior sites are a.e. measurable. -/
theorem Route.F875 (hF222 : Stmt.F222) (hF203 : Stmt.F203) (hF506 : Stmt.F506)
    (hF500 : Stmt.F500) (hF503 : Stmt.F503) (hF508 : Stmt.F508) (hF509 : Stmt.F509)
    (hF511 : Stmt.F511) (hF512 : Stmt.F512) (hF513 : Stmt.F513)
    (hF544 : Stmt.F544) (hF546 : Stmt.F546) : Stmt.F875 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀ hA X hX R hR Q₀ hQ₀ Y hY φ ψ hφ hψ
  classical
  obtain ⟨_, _, _, _, _, _, hac⟩ := hF506 P hP hμ hQ hC hJ hc H₀ hH₀ hA hQ₀
  have lift_ae {p : Config → Prop} (h : ∀ᵐ ω ∂P, p ω) : ∀ᵐ z ∂Q₀, p z.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hac.ae_le h)
  let U := palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R
  have hU : NullMeasurableSet U Q₀ :=
    (hF544 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀).2.1
  have hYmeas := JumpDivergeAux.aemeasurable_interior_neighbors
    hF500 hF503 hF506 hF508 hF509 hF511 hF512 hF513 hF544 hF546
    P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hY
  obtain ⟨E, hEm, hEfull, hjoint⟩ := hF222 P hP hμ hQ hC hJ hO
  let D := slopeSet P ∩ J.int μ
  have hDm : MeasurableSet D :=
    (PartA.isCompact_slopeSet P hP).isClosed.measurableSet.inter
      (OneSidedLimitsAux.measurableSet_chart_int μ J)
  let inc : E × D → Config × Slope := fun z => (z.1.1, z.2.1)
  have hi : MeasurableEmbedding inc :=
    (MeasurableEmbedding.subtype_coe hEm).prodMap (MeasurableEmbedding.subtype_coe hDm)
  have hgood : ∀ᵐ z ∂(Q₀.restrict U), z.1 ∈ E ∧ z.2 ∈ D := by
    filter_upwards [ae_restrict_mem₀ hU,
      ae_restrict_of_ae (lift_ae (show ∀ᵐ ω ∂P, ω ∈ E from ae_iff.2 hEfull)),
      ae_restrict_of_ae (lift_ae (hF203 P hP hμ hQ))] with z hz hE hslopes
    have hsp := (palmIntPlusRec_subset hz).1
    obtain ⟨q, hq, hlin, _⟩ := (palmIntPlusRec_subset hz).2
    have hb : z.2 ∈ bigeoSlopes z.1 0 :=
      ⟨q, Qbi.injective hq, Qbi.isBigeodesic hq, Qbi.zero hq, hlin⟩
    exact ⟨hE, smoothSlopes_subset μ (slopeSet P) Q (hslopes 0 hb), hsp.1⟩
  have hscalar (x y : Vertex) :
      AEMeasurable (fun z : Config × Slope => O.Bp z.2 z.1 x y) (Q₀.restrict U) ∧
      AEMeasurable (fun z : Config × Slope => O.Bm z.2 z.1 x y) (Q₀.restrict U) := by
    obtain ⟨Bp, hBpm, hBp⟩ := hi.exists_measurable_extend (hjoint x y).2.2.1 (fun _ => inferInstance)
    obtain ⟨Bm, hBmm, hBm⟩ := hi.exists_measurable_extend (hjoint x y).2.2.2.1 (fun _ => inferInstance)
    constructor
    · apply hBpm.aemeasurable.congr
      filter_upwards [hgood] with z hz
      exact congrFun hBp (⟨z.1, hz.1⟩, ⟨z.2, hz.2⟩)
    · apply hBmm.aemeasurable.congr
      filter_upwards [hgood] with z hz
      exact congrFun hBm (⟨z.1, hz.1⟩, ⟨z.2, hz.2⟩)
  constructor
  · apply ((JumpDivergeAux.aemeasurable_vertex_evaluation (fun v => (hscalar 0 v).1)
        (hYmeas 1 (Or.inl rfl))).sub
      (JumpDivergeAux.aemeasurable_vertex_evaluation (fun v => (hscalar 0 v).2)
        (hYmeas 1 (Or.inl rfl)))).congr
    exact Filter.Eventually.of_forall fun z => (hφ z).symm
  · apply ((JumpDivergeAux.aemeasurable_vertex_evaluation (fun v => (hscalar v 0).1)
        (hYmeas (-1) (Or.inr rfl))).sub
      (JumpDivergeAux.aemeasurable_vertex_evaluation (fun v => (hscalar v 0).2)
        (hYmeas (-1) (Or.inr rfl)))).congr
    exact Filter.Eventually.of_forall fun z => (hψ z).symm

end AhlbergHoffman.A2.PartF
