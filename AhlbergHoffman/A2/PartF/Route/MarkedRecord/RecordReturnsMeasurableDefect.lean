/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.RecordReturnsIntegrableAux
/-!
# Measurability of the marked record defect

Box weights dominate the endpoint and excursion
costs. The environment bound, weighted Kac inequality and invariance give
the displayed constants 96 and 48.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Classical
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

namespace MarkedRecordAux

theorem recordDefect_aestronglyMeasurable (hF863 : Stmt.F863) (hF856 : Stmt.F856)
    (hF855 : Stmt.F855) (hF222 : Stmt.F222) (hF859 : Stmt.F859)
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
    AEStronglyMeasurable (fun ξ : MarkedState D => if h : markedSideDomain C J O D σ ξ then
      markedRecordDefect P μ C J O Ms Xb D G ι σ R₀ ξ h else 0)
      ((markedSideMeasure P μ C J O Ms Xb D G M ι σ).restrict
        (markedRecordSet P μ C J O Ms Xb D G ι σ R₀)) := by
  let ν := markedSideMeasure P μ C J O Ms Xb D G M ι σ
  let U := markedRecordSet P μ C J O Ms Xb D G ι σ R₀
  let T := markedStep D
  let r := PartE.returnTime T U
  let F := fun ξ : MarkedState D => if h : markedSideDomain C J O D σ ξ then
    markedRecordDefect P μ C J O Ms Xb D G ι σ R₀ ξ h else 0
  have hside := hF856 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀
    Xb hXb hD hG hM ι σ hσ
  let := hside.1
  have hU := (hF859 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀
    Xb hXb hD hG hM ι σ hσ R₀ hR₀).2.2.1
  have hbd := hF863 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀
    Xb hXb hD hG hM ι σ hσ R₀ hR₀
  have hspec := MarkedRecordAux.firstReturn_ae_spec hside.2.2.1.1 hside.2.2.1.2.1
    hside.2.2.1.2.2.1 hside.2.2.1.2.2.2 hside.2.2.2.1 hU
  have hac := MarkedRecordAux.markedSideMeasure_absolutelyContinuous P μ C J O Ms Xb D G M ι σ
  have hws := hF855 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ
  have hw (n : ℤ) : AEMeasurable (fun ξ : MarkedState D => markedW C J O D G σ ξ n) ν :=
    (hws.2.1 n).mono_ac hac
  have hwr : AEMeasurable (fun ξ : MarkedState D => markedW C J O D G σ ξ (r ξ : ℤ)) ν := by
    have hev : Measurable (fun p : (ℤ → Vertex) × ℤ => p.1 p.2) :=
      measurable_from_prod_countable_left (fun n => measurable_pi_apply n)
    exact hev.comp_aemeasurable ((AEMeasurable.of_eval hw).prodMk
      ((measurable_of_countable (fun n : ℕ => (n : ℤ))).comp_aemeasurable hspec.1))
  obtain ⟨E, fr, hEz, hfrm, hfr⟩ := MarkedDriftAux.exists_measurable_ref_cocycle hF222 hP hμ hQ hC hJ hO ι
  have hbase : Measurable (fun ξ : MarkedState D => (ξ.ω, ξ.ρ)) :=
    (MarkedCrossingAux.measurable_marked_coord D).fst.prodMk
      (MarkedCrossingAux.measurable_marked_coord D).snd.fst
  have hxy := (hw 0).prodMk hwr
  have hTm : AEMeasurable (fun ξ : MarkedState D =>
      (passageTime ξ.ω (markedW C J O D G σ ξ 0) (markedW C J O D G σ ξ (r ξ : ℤ)) : ℝ)) ν := by
    have hm : Measurable (fun p : (MarkedState D) × (Vertex × Vertex) => (passageTime p.1.ω p.2.1 p.2.2 : ℝ)) :=
      measurable_from_prod_countable_left fun xy => (Shape.measurable_passageTime_real xy.1 xy.2).comp
        (MarkedCrossingAux.measurable_marked_env D)
    exact hm.comp_aemeasurable (aemeasurable_id.prodMk hxy)
  have hraw := hTm.sub (hfrm.comp_aemeasurable (hbase.aemeasurable.prodMk hxy))
  have hEae : ∀ᵐ ξ ∂ν, ξ.ω ∈ E := ae_of_ae_map
    (MarkedCrossingAux.measurable_marked_env D).aemeasurable (hside.2.2.2.2.ae_le (mem_ae_iff.2 hEz))
  have hFm : AEStronglyMeasurable F (ν.restrict U) := by
    apply (hraw.mono_measure Measure.restrict_le_self).aestronglyMeasurable.congr
    filter_upwards [ae_restrict_of_ae hbd, ae_restrict_of_ae hEae, ae_restrict_mem₀ hU] with ξ hb hξE hξ
    obtain ⟨h, _⟩ := hξ.2
    have hsig : ξ ∈ markedSigma P μ J O Ms Xb D :=
      MarkedRecordAux.markedGood_subset_markedSigma P μ C J O Ms Xb D G
        (MarkedRecordAux.markedSplit_subset_markedGood P μ C J O Ms Xb D G ι hξ.1.1.1.1)
    change (passageTime ξ.ω (markedW C J O D G σ ξ 0) (markedW C J O D G σ ξ (r ξ : ℤ)) : ℝ) -
      fr ((ξ.ω, ξ.ρ), (markedW C J O D G σ ξ 0, markedW C J O D G σ ξ (r ξ : ℤ))) = F ξ
    rw [hfr ξ.ω hξE ξ.ρ ⟨hsig.2.1.1.1, hsig.2.1.1.2.1⟩,
      show F ξ = markedRecordDefect P μ C J O Ms Xb D G ι σ R₀ ξ h from dite_eq_left h]
    exact (hb hξ h).2.1.symm
  exact hFm

end MarkedRecordAux
end AhlbergHoffman.A2.PartF
