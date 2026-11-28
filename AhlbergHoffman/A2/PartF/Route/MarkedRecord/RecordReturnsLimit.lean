/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.RecordReturnsAsymptotic
public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.RecordReturnsBlocks
public import AhlbergHoffman.A2.PartF.Route.SmoothReduction.Basic
public import AhlbergHoffman.A2.PartF.Stmt.VarParamGraph
public import AhlbergHoffman.A2.PartF.Stmt.JumpFlux
/-!
# The asymptotic marked record defect

The return vertices are a bounded perturbation of
the crossing vertices. Their velocity is parallel to the unique contact
direction. The shape expansion and the linear reference cocycle therefore
have identical limits.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Classical
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace MarkedRecordAux

theorem marked_record_defect_tendsto (hF862 : Stmt.F862) (hF859 : Stmt.F859)
    (hF856 : Stmt.F856) (hF811 : Stmt.F811) (hF530 : Stmt.F530)
    (hF744 : Stmt.F744) (hF712 : Stmt.F712)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ Ms : ℝ)
    (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1) (hA₀ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (H₀ : ℕ) (hH₀ : 1 ≤ H₀) (hA : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (hQ₀ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (Xb : Set (Config × Slope))
    (hXb : MeasurableSet Xb ∧ Xb ⊆ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R ∧
      Q₀ (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R \ Xb) = 0 ∧
      (∀ᵐ ω ∂P, jumpSetIntPlus P μ J O Ms Xb ω =
        jumpSetIntPlus P μ J O Ms (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) ω) ∧
      ∃ Ω' : Set Config, MeasurableSet Ω' ∧ P Ω' = 1 ∧
        (∀ (z : Vertex) (ω : Config), latticeShift z ω ∈ Ω' ↔ ω ∈ Ω') ∧
        IsJumpSubfamily P μ J O (fun ω => {ρ | ω ∈ Ω' ∧ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω}))
    {D : MarkedVarData} (hD : IsMarkedVarParam P μ C J O Ms Xb D)
    {G : MarkedArrows} (hG : IsMarkedGraph P μ C J O Ms Xb D G)
    {M : Measure (MarkedState D)} (hM : IsMarkedCurrent P μ J O Ms Xb D M)
    (ι σ : Bool)
    (hσ : 0 < markedSplitMeasure P μ C J O Ms Xb D G M ι (markedSigmaSide P μ C J O Ms Xb D G ι σ))
    (R₀ : ℕ)
    (hR₀ : 0 < markedSideMeasure P μ C J O Ms Xb D G M ι σ (markedBase P μ C J O Ms Xb D G ι σ R₀)) :
    ∀ᵐ (ξ : MarkedState D) ∂(markedSideMeasure P μ C J O Ms Xb D G M ι σ),
      ξ ∈ markedRecordSet P μ C J O Ms Xb D G ι σ R₀ →
    Tendsto (fun q : ℕ => ((PartE.returnIndex (markedStep D) (markedBack D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀) ξ (q : ℤ) : ℤ) : ℝ)⁻¹ * ((passageTime ξ.ω (markedW C J O D G σ ξ 0) (markedW C J O D G σ ξ (PartE.returnIndex (markedStep D) (markedBack D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀) ξ (q : ℤ))) : ℝ) - refCocycle O ι ξ.ρ ξ.ω (markedW C J O D G σ ξ 0) (markedW C J O D G σ ξ (PartE.returnIndex (markedStep D) (markedBack D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀) ξ (q : ℤ))))) atTop (𝓝 0) := by
  let ν := markedSideMeasure P μ C J O Ms Xb D G M ι σ
  let U := markedRecordSet P μ C J O Ms Xb D G ι σ R₀
  let I := PartE.inducedMap (markedStep D) U
  have hside := hF856 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hσ
  let := hside.1
  have hret := hF862 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hσ R₀ hR₀
  have hUm := (hF859 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hσ R₀ hR₀).2.2.1
  have hpoints : ∀ᵐ ξ ∂ν, ξ ∈ U → 1 ≤ PartE.returnTime (markedStep D) U ξ :=
    hret.2.1.mono fun ξ hx hξ => (hx hξ).1.1
  have hall := ae_cond_iterates hUm hret.1.1 hret.1.2 hpoints
  have hac := markedSideMeasure_absolutelyContinuous P μ C J O Ms Xb D G M ι σ
  have hpar := hac.ae_le (hF811 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM)
  have hsm := hF530 P hP hμ hQ hC hJ hO
  have hlin := hF744 P hP hμ hQ hC hJ hO Ms Xb D hD
  have hep := hF712 P hP hμ hQ hC hJ hO Ms Xb D hD
  have henv := (PartE.recBirk_ae_shape_base P hP hμ).and (hsm.and (hlin.and hep))
  have henvν := ae_of_ae_map (MarkedCrossingAux.measurable_marked_env D).aemeasurable
    (hside.2.2.2.2.ae_le henv)
  filter_upwards [hall, hpar, henvν] with ξ hallξ hp henvξ hξ
  let N := fun q : ℕ => PartE.returnIndex (markedStep D) (markedBack D) U ξ (q : ℤ)
  have hsig : ξ ∈ markedSigmaSide P μ C J O Ms Xb D G ι σ := hξ.1.1.1
  have hplus := markedGood_subset_markedSigmaPlus P μ C J O Ms Xb D G
    (markedSplit_subset_markedGood P μ C J O Ms Xb D G ι hsig.1)
  have hq : ξ.q = 0 := hplus.1.1
  have hρ := hplus.1.2.1
  obtain ⟨v, hv, hvpos⟩ := hplus.2
  have hv0 : v ≠ 0 := by intro he; rw [he, inner_zero_left] at hvpos; exact lt_irrefl _ hvpos
  have hall' := hallξ hξ
  have hn (q : ℕ) : (q : ℤ) ≤ N q := by
    have hb : (∑ i ∈ Finset.range q, (1 : ℤ)) ≤
        ∑ i ∈ Finset.range q, (PartE.returnTime (markedStep D) U (I^[i] ξ) : ℤ) :=
      Finset.sum_le_sum fun i _ => by exact_mod_cast (hall' i).2
    change (q : ℤ) ≤ ∑ i ∈ Finset.range q, (PartE.returnTime (markedStep D) U (I^[i] ξ) : ℤ)
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using hb
  have hN : Tendsto (fun q : ℕ => |((N q : ℤ) : ℝ)|) atTop atTop :=
    PartE.stepAsym_abs_tendsto_pos (n := PartE.returnIndex (markedStep D) (markedBack D) U ξ) hn
  have hNt : Tendsto N atTop atTop := tendsto_atTop_mono hn tendsto_natCast_atTop_atTop
  have hNpos : ∀ᶠ q : ℕ in atTop, 0 < N q := by
    filter_upwards [eventually_ge_atTop 1] with q hq
    exact lt_of_lt_of_le (by omega : (0 : ℤ) < q) (hn q)
  have hit (q : ℕ) : I^[q] ξ = markedIter D (N q) ξ := marked_induced_iterate D U ξ q
  obtain ⟨hZp, _⟩ := PartE.stepAsym_tendsto_int_of_nat (Z := fun n : ℤ => toPlane (markedXMinus D ξ n))
    hv.1 (by simpa only [neg_neg] using hv.2)
  have hpert (q : ℕ) : ‖toPlane (markedW C J O D G σ ξ (N q)) - toPlane (markedXMinus D ξ (N q))‖ ≤ R₀ + 2 := by
    have hy := (hall' q).1.1.1.2
    rw [hit q] at hy
    exact markedW_sub_markedXMinus_le hq (N q) hy
  have hW := PartE.stepAsym_tendsto_of_bounded hN (hZp.comp hNt) hpert
  obtain ⟨hshape, hsmξ, hl, he⟩ := henvξ
  have hsupp := (slopeSet_subset_isCompact_symmetric P hP μ hμ).1 hρ.1.1
  obtain ⟨u, hu⟩ := SmoothReductionAux.singleton_contact_of_smooth hsupp (hsmξ hρ.1).1.1.1
  have humem : u ∈ contactArc μ ξ.ρ := by rw [hu]; exact mem_singleton u
  let c := inner ℝ v u
  have hvpar : v = c • u := hp v hv u hu
  obtain ⟨center, _, width, _, hang, hcone⟩ := hJ.2.2.2.2.2.1
  have hu2 : 0 < inner ℝ u (toPlane (0, 1)) := by
    have hc := hcone u humem.1 (hang ξ.ρ (Chart.int_subset_arc μ J hρ.1.2.1) u humem)
    have hu1 : 0 < u 1 := lt_of_le_of_lt (by unfold sJ; positivity) hc
    simpa [toPlane, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail] using hu1
  have hcpos : 0 < c := by
    have hcp : 0 < c * inner ℝ u (toPlane (0, 1)) := by
      simpa only [hvpar, real_inner_smul_left] using hvpos
    exact pos_of_mul_pos_left hcp hu2.le
  have hcu : c • u ≠ 0 := hvpar ▸ hv0
  rw [hvpar] at hW
  have hL : 0 ≤ D.L ξ.ω ξ.ρ := ξ.time_window.1.le.trans ξ.time_window.2.le
  have hlinear (x : Vertex) : ∀ ε > 0, ∃ R : ℝ, ∀ z : Vertex, R ≤ ‖toPlane z‖ →
      |refCocycle O ι ξ.ρ ξ.ω x (x + z) - ξ.ρ (toPlane z)| ≤ ε * ‖toPlane z‖ := by
    have hp := (hl ξ.ρ hρ 0 ⟨le_rfl, hL⟩ x).1
    have hm := (hl ξ.ρ hρ _ ⟨hL, le_rfl⟩ x).1
    cases ι
    · simpa only [refCocycle, Bool.false_eq_true, ite_false, ← (he ξ.ρ hρ).2] using hm
    · simpa only [refCocycle, ite_true, ← (he ξ.ρ hρ).1] using hp
  have hB := tendsto_sublinear_cocycle (ρ := ξ.ρ)
    (T := fun z => refCocycle O ι ξ.ρ ξ.ω (markedW C J O D G σ ξ 0) z)
    (sublinear_ratio_of_bound (hlinear (markedW C J O D G σ ξ 0))) hcu hN hNpos hW
  have hT := PartE.recBirk_tendsto_passage (μ := μ)
    (T := fun z => (passageTime ξ.ω (markedW C J O D G σ ξ 0) z : ℝ))
    (hshape (markedW C J O D G σ ξ 0)) hcpos.le hcu hN hNpos hW
  have hlim := hT.sub hB
  rw [humem.2, sub_self] at hlim
  exact hlim.congr fun q => by ring

end MarkedRecordAux
end AhlbergHoffman.A2.PartF
