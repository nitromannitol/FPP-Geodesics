/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.RecordReturnsMeasurableDefect
/-!
# Integrability of the marked record defect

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

theorem recordDefect_finiteIntegral_estimate (hF863 : Stmt.F863) (hF802 : Stmt.F802)
    (hF862 : Stmt.F862) (hF856 : Stmt.F856) (hF861 : Stmt.F861) (hF859 : Stmt.F859)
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
    HasFiniteIntegral (fun ξ : MarkedState D => if h : markedSideDomain C J O D σ ξ then
      markedRecordDefect P μ C J O Ms Xb D G ι σ R₀ ξ h else 0)
      ((markedSideMeasure P μ C J O Ms Xb D G M ι σ).restrict
        (markedRecordSet P μ C J O Ms Xb D G ι σ R₀)) ∧
    ∫⁻ ξ in markedRecordSet P μ C J O Ms Xb D G ι σ R₀,
      ENNReal.ofReal (if h : markedSideDomain C J O D σ ξ then
        markedRecordDefect P μ C J O Ms Xb D G ι σ R₀ ξ h else 0)
      ∂markedSideMeasure P μ C J O Ms Xb D G M ι σ ≤
      (96 * ∫⁻ ω, ENNReal.ofReal (PartE.boxWeight ω R₀ * PartE.boxWeight ω 2) ∂P +
        48 * ∫⁻ ω, ENNReal.ofReal (PartE.boxWeight ω 2) ^ 2 ∂P) /
        markedMeasure P μ J O Ms Xb D M (markedSigmaSide P μ C J O Ms Xb D G ι σ) := by
  let ν := markedSideMeasure P μ C J O Ms Xb D G M ι σ
  let U := markedRecordSet P μ C J O Ms Xb D G ι σ R₀
  let T := markedStep D
  let I := PartE.inducedMap T U
  let r := PartE.returnTime T U
  let F := fun ξ : MarkedState D => if h : markedSideDomain C J O D σ ξ then
    markedRecordDefect P μ C J O Ms Xb D G ι σ R₀ ξ h else 0
  let W := fun R : ℕ => fun ξ : MarkedState D => PartE.boxWeight ξ.ω R
  let m := markedMeasure P μ J O Ms Xb D M (markedSigmaSide P μ C J O Ms Xb D G ι σ)
  let Jw := fun R : ℕ => ∫⁻ ω, ENNReal.ofReal (PartE.boxWeight ω R * PartE.boxWeight ω 2) ∂P
  have hside := hF856 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀
    Xb hXb hD hG hM ι σ hσ
  let := hside.1
  have hU := (hF859 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀
    Xb hXb hD hG hM ι σ hσ R₀ hR₀).2.2.1
  have hret := hF862 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀
    Xb hXb hD hG hM ι σ hσ R₀ hR₀
  have hbd := hF863 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀
    Xb hXb hD hG hM ι σ hσ R₀ hR₀
  have hUp : 0 < ν U := (hF861 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀
    Xb hXb hD hG hM ι σ hσ R₀ hR₀).2
  have hI := MarkedRecordAux.restrict_map_of_cond hret.1.1 hret.1.2
  have hν : ν = (markedMeasure P μ J O Ms Xb D M)[|markedSigmaSide P μ C J O Ms Xb D G ι σ] :=
    MarkedRecordAux.cond_cond_of_subset (fun ξ hξ => hξ.1) hσ
  have henv := (hF802 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀
    Xb hXb hD hM).1
  have hWmeas (R : ℕ) : Measurable (W R) :=
    (MarkedDriftAux.measurable_boxWeight R).comp (MarkedCrossingAux.measurable_marked_env D)
  have hWnn (R : ℕ) (ξ : MarkedState D) : 0 ≤ W R ξ := MarkedDriftAux.boxWeight_nonneg ξ.ω R
  have hWbound (R : ℕ) : ∫⁻ ξ, ENNReal.ofReal (W R ξ) ∂ν ≤ (24 * Jw R) / m := by
    rw [hν, ProbabilityTheory.cond, lintegral_smul_measure]
    change m⁻¹ * (∫⁻ ξ in markedSigmaSide P μ C J O Ms Xb D G ι σ,
      ENNReal.ofReal (W R ξ) ∂markedMeasure P μ J O Ms Xb D M) ≤ _
    calc
      _ ≤ m⁻¹ * (24 * Jw R) := mul_le_mul_right
        ((lintegral_mono' Measure.restrict_le_self le_rfl).trans
          (MarkedRecordAux.lintegral_boxWeight_env_le henv R)) _
      _ = _ := by rw [div_eq_mul_inv, mul_comm]
  have hsum := MarkedRecordAux.firstReturn_weighted_le hside.2.2.1.1 hside.2.2.1.2.1
    hside.2.2.1.2.2.1 hside.2.2.1.2.2.2 hside.2.2.2.1 hU (hWmeas 2).ennreal_ofReal
  have hnonneg : ∀ᵐ ξ ∂(ν.restrict U), 0 ≤ F ξ := by
    filter_upwards [ae_restrict_of_ae hbd, ae_restrict_mem₀ hU] with ξ hb hξ
    obtain ⟨h, _⟩ := hξ.2
    simpa only [F, dite_eq_left h] using (hb hξ h).1
  have hbound : ∀ᵐ ξ ∂(ν.restrict U), ENNReal.ofReal (F ξ) ≤
      2 * (ENNReal.ofReal (W R₀ ξ) + ∑ j ∈ Finset.range (r ξ), ENNReal.ofReal (W 2 (T^[j] ξ)) +
        ENNReal.ofReal (W R₀ (I ξ))) := by
    filter_upwards [ae_restrict_of_ae hbd, ae_restrict_of_ae hret.2.1, ae_restrict_mem₀ hU]
      with ξ hb hr hξ
    obtain ⟨h, _⟩ := hξ.2
    have hξ' := (hr hξ).1.2.1
    have ha : (passageTime ξ.ω 0 (markedY0 C J O D G σ ξ) : ℝ) ≤ W R₀ ξ :=
      MarkedRecordAux.passageTime_zero_le_boxWeight ξ.ω hξ.1.1.2
    have hb' : (∑ j ∈ Finset.range (r ξ),
        (passageTime (T^[j] ξ).ω 0 (markedZ D (T^[j] ξ) 1) : ℝ)) ≤
        ∑ j ∈ Finset.range (r ξ), W 2 (T^[j] ξ) :=
      Finset.sum_le_sum fun j _ => MarkedRecordAux.markedZ_one_le_boxWeight _
    have hc' : (passageTime (I ξ).ω 0 (markedY0 C J O D G σ (I ξ)) : ℝ) ≤ W R₀ (I ξ) :=
      MarkedRecordAux.passageTime_zero_le_boxWeight (I ξ).ω hξ'.1.1.2
    have hbξ := hb hξ h
    have hbF : F ξ ≤ 2 * (W R₀ ξ + ∑ j ∈ Finset.range (r ξ), W 2 (T^[j] ξ) + W R₀ (I ξ)) := by
      rw [show F ξ = markedRecordDefect P μ C J O Ms Xb D G ι σ R₀ ξ h from dite_eq_left h]
      exact hbξ.2.2.1.trans (mul_le_mul_of_nonneg_left
        (hbξ.2.2.2.trans (add_le_add (add_le_add ha hb') hc')) (by norm_num))
    have hnns : 0 ≤ ∑ j ∈ Finset.range (r ξ), W 2 (T^[j] ξ) := Finset.sum_nonneg fun j _ => hWnn 2 _
    calc
      _ ≤ ENNReal.ofReal (2 * (W R₀ ξ + ∑ j ∈ Finset.range (r ξ), W 2 (T^[j] ξ) + W R₀ (I ξ))) :=
        ENNReal.ofReal_le_ofReal hbF
      _ = _ := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
          ENNReal.ofReal_add (add_nonneg (hWnn R₀ ξ) hnns), ENNReal.ofReal_add (hWnn R₀ ξ),
          ENNReal.ofReal_sum_of_nonneg (fun j _ => hWnn 2 (T^[j] ξ))]
        · exact hnns
        · exact hWnn R₀ (I ξ)
  have hestimate := MarkedRecordAux.record_lintegral_bound (ν := ν) (U := U) (I := I) (r := r) (T := T)
    (a := fun ξ => ENNReal.ofReal (W R₀ ξ)) (b := fun ξ => ENNReal.ofReal (W 2 ξ)) (F := F)
    hI.1 hI.2 (hWmeas R₀).ennreal_ofReal hsum hbound
  have hfinal : ∫⁻ ξ in U, ENNReal.ofReal (F ξ) ∂ν ≤ (96 * Jw R₀ + 48 * Jw 2) / m := by
    calc
      _ ≤ 4 * (24 * Jw R₀ / m) + 2 * (24 * Jw 2 / m) :=
        hestimate.trans (add_le_add (mul_le_mul_right (hWbound R₀) 4) (mul_le_mul_right (hWbound 2) 2))
      _ = _ := MarkedRecordAux.record_integral_constants _ _ _
  have hJfin (R : ℕ) : Jw R < ⊤ :=
    (lintegral_ofReal_le_lintegral_enorm _).trans_lt
      ((PartE.memLp_two_boxWeight_route P hP R).integrable_mul (PartE.memLp_two_boxWeight_route P hP 2)).2
  have hm0 : m ≠ 0 := by
    intro hz
    have hzero : ν = 0 := by rw [hν, cond_eq_zero_of_meas_eq_zero hz]
    rw [hzero] at hUp
    exact lt_irrefl _ hUp
  have hfinite : ∫⁻ ξ in U, ENNReal.ofReal (F ξ) ∂ν < ⊤ :=
    hfinal.trans_lt (ENNReal.div_lt_top (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top (by norm_num) (hJfin R₀).ne,
       ENNReal.mul_ne_top (by norm_num) (hJfin 2).ne⟩) hm0)
  have heq : Jw 2 = ∫⁻ ω, ENNReal.ofReal (PartE.boxWeight ω 2) ^ 2 ∂P := by
    apply lintegral_congr
    intro ω
    rw [ENNReal.ofReal_mul (MarkedDriftAux.boxWeight_nonneg ω 2), pow_two]
  exact ⟨(hasFiniteIntegral_iff_ofReal hnonneg).2 hfinite, by simpa only [heq] using hfinal⟩

end MarkedRecordAux
end AhlbergHoffman.A2.PartF
