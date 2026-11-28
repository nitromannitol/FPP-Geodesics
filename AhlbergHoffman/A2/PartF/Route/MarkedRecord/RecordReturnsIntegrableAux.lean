/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.RecordReturnsBounds
public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.RecordReturnsKac
public import AhlbergHoffman.A2.PartF.Route.MarkedDrift.BoundM0Integrable
public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.ClassesBorelCovariantVelocity
/-!
# Integrability tools for the marked record defect

Normalize the side measure, bound passage times
by box weights, and estimate their integrals with the environment marginal.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Classical
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace MarkedRecordAux

theorem cond_cond_of_subset {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {A S : Set α} (hAS : A ⊆ S) (hpos : 0 < ν[|S] A) : ν[|S][|A] = ν[|A] := by
  have hn : ν[|S] ≠ 0 := by
    intro hz
    rw [hz] at hpos
    change (0 : ℝ≥0∞) < 0 at hpos
    exact lt_irrefl _ hpos
  have hs := not_or.1 (mt cond_eq_zero.2 hn)
  unfold ProbabilityTheory.cond
  rw [Measure.smul_apply, Measure.restrict_eq_self ν hAS,
    Measure.restrict_smul, Measure.restrict_restrict_of_subset hAS, smul_smul]
  congr 1
  rw [smul_eq_mul, ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.2 hs.1))
    (Or.inl (ENNReal.inv_ne_top.2 hs.2)), inv_inv]
  calc
    (ν S * (ν A)⁻¹) * (ν S)⁻¹ = (ν S * (ν S)⁻¹) * (ν A)⁻¹ := by ring
    _ = (ν A)⁻¹ := by rw [ENNReal.mul_inv_cancel hs.2 hs.1, one_mul]

theorem passageTime_zero_le_boxWeight (ω : Config) {R : ℕ} {x : Vertex}
    (hx : x.1.natAbs + x.2.natAbs ≤ R) :
    (passageTime ω 0 x : ℝ) ≤ PartE.boxWeight ω R := by
  rw [PartE.driftBox_boxWeight_eq_edgeBoxWeight]
  apply PartE.passageTime_le_edgeBoxWeight (by simp)
  apply max_le
  · have hh : (x.1.natAbs : ℤ) ≤ R := by exact_mod_cast (show x.1.natAbs ≤ R by omega)
    simpa only [Int.natCast_natAbs] using hh
  · have hh : (x.2.natAbs : ℤ) ≤ R := by exact_mod_cast (show x.2.natAbs ≤ R by omega)
    simpa only [Int.natCast_natAbs] using hh

theorem markedZ_one_le_boxWeight {D : MarkedVarData} (ξ : MarkedState D) :
    (passageTime ξ.ω 0 (markedZ D ξ 1) : ℝ) ≤ PartE.boxWeight ξ.ω 2 := by
  have h := MarkedCrossingAux.markedZ_one_bound ξ
  have h2 : ‖toPlane (markedZ D ξ 1)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (toPlane (markedZ D ξ 1))]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
  simp only [toPlane] at h2
  simp at h2
  have h1 : |((markedZ D ξ 1).1 : ℝ)| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg ((markedZ D ξ 1).2 : ℝ)])
  have h3 : |((markedZ D ξ 1).2 : ℝ)| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg ((markedZ D ξ 1).1 : ℝ)])
  have h4 : |(markedZ D ξ 1).1| ≤ 1 := by exact_mod_cast h1
  have h5 : |(markedZ D ξ 1).2| ≤ 1 := by exact_mod_cast h3
  apply passageTime_zero_le_boxWeight ξ.ω
  have hh : ((markedZ D ξ 1).1.natAbs : ℤ) + (markedZ D ξ 1).2.natAbs ≤ 2 := by
    simpa only [Int.natCast_natAbs, show (1 : ℤ) + 1 = 2 by rfl] using add_le_add h4 h5
  exact_mod_cast hh

theorem lintegral_boxWeight_env_le {P : Measure Config} {D : MarkedVarData}
    {ν : Measure (MarkedState D)}
    (henv : Measure.map (fun ξ : MarkedState D => ξ.ω) ν ≤
      P.withDensity (fun ω => 24 * ENNReal.ofReal (PartE.boxWeight ω 2))) (R : ℕ) :
    ∫⁻ ξ, ENNReal.ofReal (PartE.boxWeight ξ.ω R) ∂ν ≤
      24 * ∫⁻ ω, ENNReal.ofReal (PartE.boxWeight ω R * PartE.boxWeight ω 2) ∂P := by
  calc
    _ = ∫⁻ ω, ENNReal.ofReal (PartE.boxWeight ω R) ∂(Measure.map (fun ξ : MarkedState D => ξ.ω) ν) :=
      (lintegral_map' (MarkedDriftAux.measurable_boxWeight R).ennreal_ofReal.aemeasurable
        (MarkedCrossingAux.measurable_marked_env D).aemeasurable).symm
    _ ≤ ∫⁻ ω, ENNReal.ofReal (PartE.boxWeight ω R)
        ∂(P.withDensity (fun ω => 24 * ENNReal.ofReal (PartE.boxWeight ω 2))) := lintegral_mono' henv le_rfl
    _ = _ := by
      have hden : Measurable (fun ω : Config => (24 : ℝ≥0∞) * ENNReal.ofReal (PartE.boxWeight ω 2)) :=
        measurable_const.mul (MarkedDriftAux.measurable_boxWeight 2).ennreal_ofReal
      rw [lintegral_withDensity_eq_lintegral_mul P hden
        (MarkedDriftAux.measurable_boxWeight R).ennreal_ofReal,
        ← lintegral_const_mul' _ _ (by norm_num : (24 : ℝ≥0∞) ≠ ⊤)]
      apply lintegral_congr
      intro ω
      rw [ENNReal.ofReal_mul (MarkedDriftAux.boxWeight_nonneg ω R)]
      simp only [Pi.mul_apply]
      ring

theorem restrict_map_of_cond {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {T : α → α} {U : Set α}
    (hT : AEMeasurable T (ν[|U])) (hmap : Measure.map T (ν[|U]) = ν[|U]) :
    AEMeasurable T (ν.restrict U) ∧ Measure.map T (ν.restrict U) = ν.restrict U := by
  have hac : ν.restrict U ≪ ν[|U] :=
    Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 (measure_ne_top ν U))
  have hscale : ν U • ν[|U] = ν.restrict U := by
    by_cases hz : ν U = 0
    · rw [hz, zero_smul, Measure.restrict_eq_zero.2 hz]
    · rw [ProbabilityTheory.cond, smul_smul,
        ENNReal.mul_inv_cancel hz (measure_ne_top ν U), one_smul]
  refine ⟨hT.mono_ac hac, ?_⟩
  rw [← hscale, Measure.map_smul, hmap]
  exact hT

theorem record_lintegral_bound {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {U : Set α} {I : α → α} {r : α → ℕ} {T : α → α}
    (hIm : AEMeasurable I (ν.restrict U)) (hImap : Measure.map I (ν.restrict U) = ν.restrict U)
    {a b : α → ℝ≥0∞} (ha : Measurable a)
    (hsum : ∫⁻ x in U, ∑ j ∈ Finset.range (r x), b (T^[j] x) ∂ν ≤ ∫⁻ x, b x ∂ν)
    {F : α → ℝ} (hbound : ∀ᵐ x ∂(ν.restrict U), ENNReal.ofReal (F x) ≤
      2 * (a x + ∑ j ∈ Finset.range (r x), b (T^[j] x) + a (I x))) :
    ∫⁻ x in U, ENNReal.ofReal (F x) ∂ν ≤
      4 * ∫⁻ x, a x ∂ν + 2 * ∫⁻ x, b x ∂ν := by
  have hlast : ∫⁻ x in U, a (I x) ∂ν = ∫⁻ x in U, a x ∂ν := by
    calc
      _ = ∫⁻ x, a x ∂Measure.map I (ν.restrict U) := (lintegral_map' ha.aemeasurable hIm).symm
      _ = _ := by rw [hImap]
  have hIa : AEMeasurable (fun x => a (I x)) (ν.restrict U) := ha.comp_aemeasurable hIm
  calc
    _ ≤ ∫⁻ x in U, 2 * (a x + ∑ j ∈ Finset.range (r x), b (T^[j] x) + a (I x)) ∂ν :=
      lintegral_mono_ae hbound
    _ = 2 * ((∫⁻ x in U, a x ∂ν) +
        (∫⁻ x in U, ∑ j ∈ Finset.range (r x), b (T^[j] x) ∂ν) + ∫⁻ x in U, a x ∂ν) := by
      rw [lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤),
        lintegral_add_right' _ hIa, lintegral_add_left ha, hlast]
    _ ≤ 2 * ((∫⁻ x, a x ∂ν) + (∫⁻ x, b x ∂ν) + ∫⁻ x, a x ∂ν) := by
      exact mul_le_mul_right (add_le_add (add_le_add
        (lintegral_mono' Measure.restrict_le_self le_rfl) hsum)
        (lintegral_mono' Measure.restrict_le_self le_rfl)) 2
    _ = _ := by ring

theorem record_integral_constants (a b m : ℝ≥0∞) :
    4 * (24 * a / m) + 2 * (24 * b / m) = (96 * a + 48 * b) / m := by
  simp only [div_eq_mul_inv]
  ring

end MarkedRecordAux
end AhlbergHoffman.A2.PartF
