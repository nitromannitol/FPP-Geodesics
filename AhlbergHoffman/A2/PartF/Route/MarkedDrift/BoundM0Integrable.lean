/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedDrift.BoundM0IntegrableMeasurable
public import AhlbergHoffman.A2.PartF.Route.MarkedDrift.BoundM0
public import AhlbergHoffman.A2.PartF.Stmt.MarkedCrossing
public import AhlbergHoffman.A2.PartE.Route.DriftBox

/-!
# Integrability of the marked drift

Domination and cell geometry bound the drift by twice
the box weight. The environment density bound then gives the factor 48 and
finite first moment from the square moment of the box weight.
-/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace MarkedDriftAux

theorem measurable_boxWeight (R : ℕ) : Measurable (fun ω => PartE.boxWeight ω R) := by
  classical
  unfold PartE.boxWeight
  apply Finset.measurable_sum
  intro x hx
  apply Measurable.add
  · split_ifs <;> fun_prop
  · split_ifs <;> fun_prop

theorem boxWeight_nonneg (ω : Config) (R : ℕ) : 0 ≤ PartE.boxWeight ω R := by
  unfold PartE.boxWeight
  positivity

theorem marked_passage_zero_neg_one_le {D : MarkedVarData} (ξ : MarkedState D) (hq : ξ.q = 0) :
    (passageTime ξ.ω (markedXMinus D ξ 0) (markedXMinus D ξ (-1)) : ℝ) ≤ PartE.boxWeight ξ.ω 2 := by
  have h₀ : markedXMinus D ξ 0 = corner ξ.q ξ.i := by rw [markedXMinus, markedAt_zero]
  have h₁ : markedXMinus D ξ (-1) =
      corner (ξ.q + step ξ.i) (succEdge (Profile (D.bAt ξ.ρ) ξ.ω ξ.t) ξ.s ξ.q ξ.i) := by
    simp only [markedXMinus, markedAt_neg_one, markedPerm_symm_apply, crossingSuccessor, succData]
    rfl
  have hcorner (i : Fin 4) : max |(corner (0 : Vertex) i).1| |(corner (0 : Vertex) i).2| ≤ (2 : ℤ) := by
    fin_cases i <;> norm_num [corner]
  have hstep (i j : Fin 4) : max |(corner (step i) j).1| |(corner (step i) j).2| ≤ (2 : ℤ) := by
    fin_cases i <;> fin_cases j <;> norm_num [corner, step]
  rw [PartE.driftBox_boxWeight_eq_edgeBoxWeight]
  apply PartE.passageTime_le_edgeBoxWeight
  · rw [h₀, hq]
    exact hcorner _
  · rw [h₁, hq, zero_add]
    exact hstep _ _

end MarkedDriftAux
open MarkedDriftAux

theorem Route.F839 (hF802 : Stmt.F802) (hF801 : Stmt.F801) (hF806 : Stmt.F806)
    (hF711 : Stmt.F711) (hF712 : Stmt.F712) (hF738 : Stmt.F738) (hF739 : Stmt.F739)
    (hF222 : Stmt.F222) : Stmt.F839 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA
    X hX R hR Q₀ hQ₀ Xb hXb D hD G _ M hM ι
  classical
  let ν := markedMeasure P μ J O Ms Xb D M
  have hac : ν ≪ M := Measure.restrict_le_self.absolutelyContinuous
  obtain ⟨hSigma, hcoords⟩ := hF801 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM
  have hσ : ∀ᵐ ξ ∂ν, ξ ∈ markedSigma P μ J O Ms Xb D := ae_restrict_mem₀ hSigma
  have hdom := hF806 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD
  have hdom' : ∀ᵐ ξ : MarkedState D ∂ν, markedSideDomain C J O D false ξ := by
    filter_upwards [hσ, hac.ae_le (markedCurrent_ae_env hM hdom)] with ξ hξ hd
    exact (hd ξ rfl hξ.2.1).2
  obtain ⟨_, hupp, _⟩ := aemeasurable_marked_nearest hF738 P hP hμ hQ hC hJ hO Ms Xb hXb.1 hD hM
  obtain ⟨E, fb, hz, hfb, heqb⟩ := exists_measurable_marked_cocycle hF739 hP hμ hQ hC hJ hO Ms Xb hXb.1 hD
  obtain ⟨E', fr, hz', hfr, heqr⟩ := exists_measurable_ref_cocycle hF222 hP hμ hQ hC hJ hO ι
  have hcD := MarkedCrossingAux.measurable_marked_coord D
  have hbase : Measurable (fun ξ : MarkedState D => (ξ.ω, ξ.ρ)) := hcD.fst.prodMk hcD.snd.fst
  have hxy : AEMeasurable (fun ξ : MarkedState D => (markedXMinus D ξ 0, markedXMinus D ξ (-1))) ν :=
    (hcoords 0).2.1.prodMk (hcoords (-1)).2.1
  have hraw : AEMeasurable (fun ξ : MarkedState D =>
      fb ((ξ.ω, ξ.ρ, sInf (varNodes C J O ξ.ω ξ.ρ ∩ Icc ξ.t (D.L ξ.ω ξ.ρ))),
        (markedXMinus D ξ 0, markedXMinus D ξ (-1))) -
      fr ((ξ.ω, ξ.ρ), (markedXMinus D ξ 0, markedXMinus D ξ (-1)))) ν :=
    (hfb.comp_aemeasurable ((hcD.fst.aemeasurable.prodMk
      (hcD.snd.fst.aemeasurable.prodMk (hupp.mono_ac hac))).prodMk hxy)).sub
        (hfr.comp_aemeasurable (hbase.aemeasurable.prodMk hxy))
  have hmeas : AEMeasurable (fun ξ : MarkedState D =>
      if h : markedSideDomain C J O D false ξ then markedDrift C J O D ι ξ h else 0) ν := by
    apply hraw.congr
    filter_upwards [hσ, hdom', hac.ae_le (markedCurrent_ae_env hM (mem_ae_iff.mpr hz)),
      hac.ae_le (markedCurrent_ae_env hM (mem_ae_iff.mpr hz'))] with ξ hξ hd hE hE'
    rw [dite_eq_left hd]
    have huI := (tPlus_mem D C J O ξ.ω ξ.ρ ξ.t hd).2
    have huI' : tPlus D C J O ξ.ω ξ.ρ ξ.t hd ∈ Icc 0 (D.L ξ.ω ξ.ρ) :=
      ⟨ξ.time_window.1.le.trans huI.1, huI.2⟩
    exact congrArg₂ (· - ·) (heqb ξ.ω hE ξ.ρ hξ.2.1 _ huI' _ _)
      (heqr ξ.ω hE' ξ.ρ ⟨hξ.2.1.1.1, hξ.2.1.1.2.1⟩ _ _)
  have hpoint : ∀ᵐ ξ : MarkedState D ∂ν, ∀ h : markedSideDomain C J O D false ξ,
      |markedDrift C J O D ι ξ h| ≤ 2 * PartE.boxWeight ξ.ω 2 := by
    filter_upwards [hσ, hac.ae_le (markedCurrent_ae_env hM (hF711 P hP hμ hQ hC hJ hO Ms Xb D hD)),
      hac.ae_le (markedCurrent_ae_env hM (hF712 P hP hμ hQ hC hJ hO Ms Xb D hD))] with ξ hξ hb he
    intro h
    have hu := (tPlus_mem D C J O ξ.ω ξ.ρ ξ.t h).2
    have hI : tPlus D C J O ξ.ω ξ.ρ ξ.t h ∈ Icc 0 (D.L ξ.ω ξ.ρ) :=
      ⟨ξ.time_window.1.le.trans hu.1, hu.2⟩
    have d₁ := (hb ξ.ρ hξ.2.1 _ hI).2.1 (markedXMinus D ξ 0) (markedXMinus D ξ (-1))
    have d₂ : |refCocycle O ι ξ.ρ ξ.ω (markedXMinus D ξ 0) (markedXMinus D ξ (-1))| ≤
        (passageTime ξ.ω (markedXMinus D ξ 0) (markedXMinus D ξ (-1)) : ℝ) := by
      cases ι
      · simpa only [refCocycle, Bool.false_eq_true, ite_false, ← (he ξ.ρ hξ.2.1).2] using
          (hb ξ.ρ hξ.2.1 _ ⟨ξ.time_window.1.le.trans ξ.time_window.2.le, le_rfl⟩).2.1 (markedXMinus D ξ 0) (markedXMinus D ξ (-1))
      · simpa only [refCocycle, ite_true, ← (he ξ.ρ hξ.2.1).1] using
          (hb ξ.ρ hξ.2.1 0 ⟨le_rfl, ξ.time_window.1.le.trans ξ.time_window.2.le⟩).2.1 (markedXMinus D ξ 0) (markedXMinus D ξ (-1))
    exact (abs_sub _ _).trans ((add_le_add d₁ d₂).trans (by
      have := marked_passage_zero_neg_one_le ξ hξ.1
      linarith only [this]))
  have hbound : ∀ᵐ ξ : MarkedState D ∂ν,
      |(if h : markedSideDomain C J O D false ξ then markedDrift C J O D ι ξ h else 0)| ≤
        2 * PartE.boxWeight ξ.ω 2 := by
    filter_upwards [hpoint] with ξ hξ
    split_ifs with h
    · exact hξ h
    · simpa only [abs_zero] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (boxWeight_nonneg ξ.ω 2)
  obtain ⟨henv, _, _⟩ := hF802 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM
  have hW := PartE.memLp_two_boxWeight_route P hP 2
  have hWν : Integrable (fun ξ : MarkedState D => PartE.boxWeight ξ.ω 2) ν := by
    apply PartE.integrable_comp_of_fibre_bound (MarkedCrossingAux.measurable_marked_env D) ENNReal.one_ne_top
      (hW.const_mul 24) hW (fun ω => mul_nonneg (by norm_num) (boxWeight_nonneg ω 2))
    simpa only [one_smul, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 24), ENNReal.ofReal_ofNat] using henv
  have hint := (hWν.const_mul 2).mono' hmeas.aestronglyMeasurable (by
    simpa only [Real.norm_eq_abs] using hbound)
  have hsquare : ∫⁻ ω, ENNReal.ofReal (PartE.boxWeight ω 2) ^ 2 ∂P < ⊤ := by
    have hi := hW.integrable_mul hW
    have heq : (∫⁻ ω, ENNReal.ofReal (PartE.boxWeight ω 2) ^ 2 ∂P) =
        ∫⁻ ω, ENNReal.ofReal (PartE.boxWeight ω 2 * PartE.boxWeight ω 2) ∂P := by
      apply lintegral_congr
      intro ω
      rw [← ENNReal.ofReal_pow (boxWeight_nonneg ω 2) 2, pow_two]
    rw [heq]
    exact (lintegral_ofReal_le_lintegral_enorm _).trans_lt hi.2
  refine ⟨hpoint, hint, ?_, hsquare⟩
  calc
    _ ≤ ∫⁻ ξ : MarkedState D, ENNReal.ofReal (2 * PartE.boxWeight ξ.ω 2) ∂ν :=
      lintegral_mono_ae (hbound.mono (fun _ h => ENNReal.ofReal_le_ofReal h))
    _ = ∫⁻ ω, ENNReal.ofReal (2 * PartE.boxWeight ω 2) ∂(Measure.map (fun ξ : MarkedState D => ξ.ω) ν) :=
      (lintegral_map' ((measurable_const.mul (measurable_boxWeight 2)).ennreal_ofReal.aemeasurable)
        (MarkedCrossingAux.measurable_marked_env D).aemeasurable).symm
    _ ≤ ∫⁻ ω, ENNReal.ofReal (2 * PartE.boxWeight ω 2) ∂(P.withDensity (fun ω => 24 * ENNReal.ofReal (PartE.boxWeight ω 2))) :=
      lintegral_mono' henv le_rfl
    _ = 48 * ∫⁻ ω, ENNReal.ofReal (PartE.boxWeight ω 2) ^ 2 ∂P := by
      have hden : Measurable (fun ω => (24 : ℝ≥0∞) * ENNReal.ofReal (PartE.boxWeight ω 2)) :=
        measurable_const.mul (measurable_boxWeight 2).ennreal_ofReal
      have hfun : Measurable (fun ω => ENNReal.ofReal (2 * PartE.boxWeight ω 2)) :=
        (measurable_const.mul (measurable_boxWeight 2)).ennreal_ofReal
      rw [lintegral_withDensity_eq_lintegral_mul P hden hfun]
      change (∫⁻ ω, (24 * ENNReal.ofReal (PartE.boxWeight ω 2)) *
        ENNReal.ofReal (2 * PartE.boxWeight ω 2) ∂P) = _
      simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      rw [← lintegral_const_mul' _ _ (by norm_num : (48 : ℝ≥0∞) ≠ ⊤)]
      apply lintegral_congr
      intro ω
      ring

end AhlbergHoffman.A2.PartF
