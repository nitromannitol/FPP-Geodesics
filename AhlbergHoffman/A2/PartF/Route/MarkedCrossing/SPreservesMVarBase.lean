/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.SigmaVarConstructionExists
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# The measure on marked level coordinates

The Borel slope enumeration and the joint parameter window construct the
measure `P(dω) ∑ρ dt ds` used in the change of variables for the preservation of the marked current.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour
namespace MarkedCrossingAux

/-- Level coordinates with a slope mark. -/
abbrev MarkedLevel := Config × Slope × ℝ × ℝ

/-- The level measure at a fixed environment, with its slope mark retained. -/
noncomputable def markedLevelKernel (P : Measure Config) (μ : PlaneNorm) (J : Chart) (O : OneSided)
    (Ms : ℝ) (Xb : Set (Config × Slope)) (D : MarkedVarData) (ω : Config) : Measure MarkedLevel :=
  Measure.sum fun ρ : jumpSetIntPlus P μ J O Ms Xb ω =>
    ((volume.prod volume).restrict (Ioo 0 (D.L ω ρ) ×ˢ univ)).map
      (fun p : ℝ × ℝ => (ω, (ρ : Slope), p.1, p.2))

/-- The integral formula for a fixed marked level fibre. -/
theorem lintegral_markedLevelKernel (P : Measure Config) (μ : PlaneNorm) (J : Chart) (O : OneSided)
    (Ms : ℝ) (Xb : Set (Config × Slope)) (D : MarkedVarData) (ω : Config)
    (f : MarkedLevel → ℝ≥0∞) (hf : AEMeasurable f (markedLevelKernel P μ J O Ms Xb D ω)) :
    ∫⁻ p, f p ∂markedLevelKernel P μ J O Ms Xb D ω =
      ∑' ρ : jumpSetIntPlus P μ J O Ms Xb ω,
        ∫⁻ p in Ioo 0 (D.L ω ρ) ×ˢ (univ : Set ℝ), f (ω, (ρ : Slope), p.1, p.2) := by
  rw [markedLevelKernel, lintegral_sum_measure]
  apply tsum_congr
  intro ρ
  have hle : ((volume.prod volume).restrict (Ioo 0 (D.L ω ρ) ×ˢ univ)).map
      (fun p : ℝ × ℝ => (ω, (ρ : Slope), p.1, p.2)) ≤ markedLevelKernel P μ J O Ms Xb D ω :=
    Measure.le_sum (fun ρ : jumpSetIntPlus P μ J O Ms Xb ω =>
      ((volume.prod volume).restrict (Ioo 0 (D.L ω ρ) ×ˢ univ)).map
        (fun p : ℝ × ℝ => (ω, (ρ : Slope), p.1, p.2))) ρ
  exact lintegral_map' (hf.mono_measure hle) (by fun_prop)

/-- Joint Borel time windows and a Borel enumeration suffice to construct the marked level measure. -/
theorem exists_markedLevelMeasure (hF534 : Stmt.F534) (hF742 : Stmt.F742)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xb : Set (Config × Slope)) (hXb : MeasurableSet Xb)
    (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xb D) :
    ∃ ν : Measure MarkedLevel, ∀ f : MarkedLevel → ℝ≥0∞, AEMeasurable f ν →
      (∫⁻ p, f p ∂ν) = ∫⁻ ω, (∑' ρ : jumpSetIntPlus P μ J O Ms Xb ω,
        ∫⁻ p in Ioo 0 (D.L ω ρ) ×ˢ (univ : Set ℝ), f (ω, (ρ : Slope), p.1, p.2)) ∂P := by
  classical
  obtain ⟨E₀, hm₀, hz₀, hW, _, _, _⟩ := hF742 P hP hμ hQ hC hJ hO Ms Xb hXb D hD
  obtain ⟨Ω, dom, r, _, hΩ, hdom, hr, henum⟩ := hF534 P hP hμ hQ hC hJ hO
  let W := {q : Config × Slope × ℝ | q.1 ∈ E₀ ∧ q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xb q.1 ∧
    0 < q.2.2 ∧ q.2.2 < D.L q.1 q.2.1}
  have hE₀full : ∀ᵐ ω ∂P, ω ∈ E₀ := mem_ae_iff.mpr hz₀
  obtain ⟨E, hEfull, hEm, hEsub⟩ := (hE₀full.and hΩ).exists_measurable_mem
  let κ := markedLevelKernel P μ J O Ms Xb D
  have hmκ : Measurable (fun ω : E => κ ω) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    let V : Set ((Config × Slope) × (ℝ × ℝ)) :=
      {p | (p.1.1, p.1.2, p.2.1) ∈ W ∧ (p.1.1, p.1.2, p.2.1, p.2.2) ∈ A}
    have hV : MeasurableSet V := by
      exact (hW.preimage (by fun_prop)).inter (hA.preimage (by fun_prop))
    let j : Config × Slope → ℝ≥0∞ := fun q => (volume.prod volume) (Prod.mk q ⁻¹' V)
    have hj : Measurable j := measurable_measure_prodMk_left hV
    have hm : Measurable (fun ω => ∑' m : ℕ, (dom m).indicator (fun ω => j (ω, r m ω)) ω) :=
      Measurable.tsum fun m => (hj.comp (measurable_id.prodMk (hr m))).indicator (hdom m)
    convert hm.comp measurable_subtype_coe using 1
    funext ω
    have hω := hEsub ω ω.2
    have hjump (ρ : Slope) (hρ : ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω) :
        ((volume.prod volume).restrict (Ioo 0 (D.L ω ρ) ×ˢ univ)).map
          (fun p : ℝ × ℝ => ((ω : Config), ρ, p.1, p.2)) A = j (ω, ρ) := by
      rw [Measure.map_apply (by fun_prop) hA,
        Measure.restrict_apply' (measurableSet_Ioo.prod MeasurableSet.univ)]
      congr 1
      ext p
      simp only [V, W, mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_prod, mem_Ioo, mem_univ,
        and_true, hω.1, hρ, true_and]
      tauto
    dsimp only [Function.comp_def, κ]
    rw [markedLevelKernel, Measure.sum_apply _ hA]
    have hh := fun (ρ : jumpSetIntPlus P μ J O Ms Xb ω) => hjump ρ ρ.2
    rw [show (∑' ρ : jumpSetIntPlus P μ J O Ms Xb ω, ((volume.prod volume).restrict (Ioo 0 (D.L ω ρ) ×ˢ univ)).map (fun p : ℝ × ℝ => ((ω : Config), (ρ : Slope), p.1, p.2)) A) = ∑' ρ : jumpSetIntPlus P μ J O Ms Xb ω, j (ω, ρ) from tsum_congr hh]
    rw [tsum_enumeration_subfamily (jumpSetIntPlus_subset_jumpSet P μ J O Ms Xb ω)
      (fun m => (ω : Config) ∈ dom m) (fun m => r m ω)
      (fun a => by rw [(henum ω hω.2).1]; rfl) (henum ω hω.2).2 (fun ρ => j (ω, ρ))]
    apply tsum_congr
    intro m
    by_cases hd : (ω : Config) ∈ dom m
    · rw [indicator_of_mem hd]
      by_cases hρ : r m ω ∈ jumpSetIntPlus P μ J O Ms Xb ω
      · rw [indicator_of_mem (show m ∈ {n : ℕ | (ω : Config) ∈ dom n ∧ r n ω ∈ jumpSetIntPlus P μ J O Ms Xb ω} from ⟨hd, hρ⟩)]
      · rw [indicator_of_notMem (show m ∉ {n : ℕ | (ω : Config) ∈ dom n ∧ r n ω ∈ jumpSetIntPlus P μ J O Ms Xb ω} from fun h => hρ h.2)]
        have he : Prod.mk ((ω : Config), r m ω) ⁻¹' V = ∅ := by
          ext p
          simp only [V, W, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          exact fun h => hρ h.1.2.1
        simp only [j, he, measure_empty]
    · rw [indicator_of_notMem hd,
        indicator_of_notMem (show m ∉ {n : ℕ | (ω : Config) ∈ dom n ∧ r n ω ∈ jumpSetIntPlus P μ J O Ms Xb ω} from fun h => hd h.1)]
  obtain ⟨κ', hκ'm, hκ'eq⟩ := (MeasurableEmbedding.subtype_coe hEm).exists_measurable_extend hmκ
    (fun _ => (inferInstance : Nonempty (Measure MarkedLevel)))
  have heq : κ' =ᵐ[P] κ := by
    filter_upwards [hEfull] with ω hω
    exact congrFun hκ'eq ⟨ω, hω⟩
  refine ⟨P.bind κ', fun f hf => ?_⟩
  rw [Measure.lintegral_bind hκ'm.aemeasurable hf]
  apply lintegral_congr_ae
  filter_upwards [heq, hκ'm.aemeasurable.ae_of_bind hf] with ω hω hfw
  rw [hω] at hfw ⊢
  exact lintegral_markedLevelKernel P μ J O Ms Xb D ω f hfw

end MarkedCrossingAux
end AhlbergHoffman.A2.PartF
