/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.SPreservesMVarBase
public import AhlbergHoffman.A2.PartF.Stmt.VarParamCovariance

/-! # Change of variables for marked level coordinates -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour
namespace MarkedCrossingAux

/-- A fibrewise full measurable set is full for the marked level measure. -/
theorem ae_markedLevel_of_fibre {P : Measure Config} {μ : PlaneNorm} {J : Chart} {O : OneSided}
    {Ms : ℝ} {Xb : Set (Config × Slope)} {D : MarkedVarData} {ν : Measure MarkedLevel}
    (hν : ∀ f : MarkedLevel → ℝ≥0∞, AEMeasurable f ν →
      (∫⁻ p, f p ∂ν) = ∫⁻ ω, (∑' ρ : jumpSetIntPlus P μ J O Ms Xb ω,
        ∫⁻ p in Ioo 0 (D.L ω ρ) ×ˢ (univ : Set ℝ), f (ω, (ρ : Slope), p.1, p.2)) ∂P)
    {U : Set MarkedLevel} (hU : MeasurableSet U)
    (hfull : ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω,
      ∀ᵐ p ∂(volume.prod volume).restrict (Ioo 0 (D.L ω ρ) ×ˢ (univ : Set ℝ)),
        (ω, ρ, p.1, p.2) ∈ U) : ∀ᵐ p ∂ν, p ∈ U := by
  apply mem_ae_iff.mpr
  change ν Uᶜ = 0
  rw [← lintegral_indicator_one hU.compl]
  change (∫⁻ p, Uᶜ.indicator (fun _ => (1 : ℝ≥0∞)) p ∂ν) = 0
  rw [hν _ ((measurable_const.indicator hU.compl).aemeasurable)]
  rw [← lintegral_zero (μ := P)]
  apply lintegral_congr_ae
  filter_upwards [hfull] with ω hω
  apply ENNReal.tsum_eq_zero.mpr
  intro ρ
  rw [← lintegral_zero (μ := (volume.prod volume).restrict (Ioo 0 (D.L ω ρ) ×ˢ (univ : Set ℝ)))]
  apply lintegral_congr_ae
  filter_upwards [hω ρ ρ.2] with p hp
  exact indicator_of_notMem (f := fun _ : MarkedLevel => (1 : ℝ≥0∞)) (show (ω, (ρ : Slope), p.1, p.2) ∉ Uᶜ from fun h => h hp)

/-- The marked translation of time and level, retaining the slope. -/
noncomputable def markedLevelShift (D : MarkedVarData) (z : Vertex) (p : MarkedLevel) : MarkedLevel :=
  (latticeShift z p.1, p.2.1, rParam (D.lAt p.2.1) (D.bAt p.2.1) p.1 z p.2.2.1,
    (p.2.2.2 - Profile (D.bAt p.2.1) p.1 p.2.2.1 z) / mShift (D.bAt p.2.1) p.1 z p.2.2.1)

/-- Invariance of the slice measure gives invariance of the marked level measure; joint Borel versions give a.e. measurability. -/
theorem markedLevelShift_preserving (hF742 : Stmt.F742) (hF743 : Stmt.F743) (hF726 : Stmt.F726)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xb : Set (Config × Slope)) (hXb : MeasurableSet Xb)
    (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xb D)
    (ν : Measure MarkedLevel)
    (hν : ∀ f : MarkedLevel → ℝ≥0∞, AEMeasurable f ν →
      (∫⁻ p, f p ∂ν) = ∫⁻ ω, (∑' ρ : jumpSetIntPlus P μ J O Ms Xb ω,
        ∫⁻ p in Ioo 0 (D.L ω ρ) ×ˢ (univ : Set ℝ), f (ω, (ρ : Slope), p.1, p.2)) ∂P)
    (z : Vertex) : AEMeasurable (markedLevelShift D z) ν ∧
      ν.map (markedLevelShift D z) = ν := by
  obtain ⟨E₁, hm₁, hz₁, hW₁, _, hprof, hm⟩ := hF742 P hP hμ hQ hC hJ hO Ms Xb hXb D hD
  obtain ⟨E₂, hm₂, hz₂, _, _, hr, _⟩ := hF743 P hP hμ hQ hC hJ hO Ms Xb hXb D hD
  let W : Set MarkedLevel := {p | p.1 ∈ E₁ ∧ p.1 ∈ E₂ ∧
    p.2.1 ∈ jumpSetIntPlus P μ J O Ms Xb p.1 ∧ 0 < p.2.2.1 ∧ p.2.2.1 < D.L p.1 p.2.1}
  have hW : MeasurableSet W := by
    convert (hW₁.preimage (show Measurable (fun p : MarkedLevel => (p.1, p.2.1, p.2.2.1)) by fun_prop)).inter
      (hm₂.preimage measurable_fst) using 1
    ext p
    simp only [W, mem_ofPred_eq, mem_inter_iff, mem_preimage]
    tauto
  have hfull : ∀ᵐ p ∂ν, p ∈ W := by
    apply ae_markedLevel_of_fibre hν hW
    filter_upwards [mem_ae_iff.mpr hz₁, mem_ae_iff.mpr hz₂] with ω h₁ h₂
    intro ρ hρ
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with p hp
    exact ⟨h₁, h₂, hρ, hp.1⟩
  have ha : Measurable (fun p : W => (p.1.1, p.1.2.1, p.1.2.2.1)) := by fun_prop
  let a : W → {q : Config × Slope × ℝ // q.1 ∈ E₁ ∧
      q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xb q.1 ∧ 0 < q.2.2 ∧ q.2.2 < D.L q.1 q.2.1} :=
    fun p => ⟨(p.1.1, p.1.2.1, p.1.2.2.1), p.2.1, p.2.2.2⟩
  let b : W → {q : Config × Slope × ℝ // q.1 ∈ E₂ ∧
      q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xb q.1 ∧ q.2.2 ∈ Icc 0 (D.L q.1 q.2.1)} :=
    fun p => ⟨(p.1.1, p.1.2.1, p.1.2.2.1), p.2.2.1, p.2.2.2.1,
      p.2.2.2.2.1.le, p.2.2.2.2.2.le⟩
  have ham : Measurable a := ha.subtype_mk
  have hbm : Measurable b := ha.subtype_mk
  have hshift : AEMeasurable (markedLevelShift D z) ν := by
    apply aemeasurable_of_full_subtype hW hfull
    exact ((measurable_latticeShift z).comp (measurable_fst.comp measurable_subtype_coe)).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_subtype_coe)).prodMk
        (((hr z).comp hbm).prodMk
          (((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_subtype_coe))).sub
            ((hprof z).comp ham)).div ((hm z).comp ham))))
  refine ⟨hshift, ?_⟩
  have hint (f : MarkedLevel → ℝ≥0∞) (hf : Measurable f) :
      ∫⁻ p, f p ∂ν.map (markedLevelShift D z) = ∫⁻ p, f p ∂ν := by
    rw [lintegral_map' hf.aemeasurable hshift]
    have hcomp : AEMeasurable (fun p => f (markedLevelShift D z p)) ν := hf.comp_aemeasurable hshift
    rw [hν _ hcomp, hν f hf.aemeasurable]
    exact hF726 P hP hμ hQ hC hJ hO Ms Xb D hD z f hf
  apply Measure.ext
  intro A hA
  have hh := hint (A.indicator (fun _ => 1)) (measurable_const.indicator hA)
  simpa only [lintegral_indicator hA, setLIntegral_const, one_mul] using hh

end MarkedCrossingAux
end AhlbergHoffman.A2.PartF
