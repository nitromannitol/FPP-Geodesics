/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.SigmaVarConstructionFibre

/-!
# Finite mass of the marked current

Sum the absolute profile increments using the variation bound, then
integrate the fibre bound over the environment. Restriction to good times only
decreases the measure.
-/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
open MarkedCrossingAux

theorem Route.F802 (hF717 : Stmt.F717) : Stmt.F802 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms _ _ H₀ _ _ X _ R _ Q₀ _ Xb _ D hD M hM
  have hm := measurable_marked_env D
  have hbound : Measure.map (fun ξ : MarkedState D => ξ.ω) M ≤
      P.withDensity (fun ω => 24 * ENNReal.ofReal (PartE.boxWeight ω 2)) := by
    apply Measure.le_iff.mpr
    intro E hE
    rw [Measure.map_apply hm hE, hM _ (hm hE), withDensity_apply _ hE,
      ← lintegral_indicator hE]
    apply lintegral_mono_ae
    filter_upwards [hF717 P hP hμ hQ hC hJ hO Ms Xb D hD] with ω hω
    by_cases hωE : ω ∈ E
    · rw [indicator_of_mem hωE]
      exact (measure_mono (subset_univ _)).trans (markedKernel_univ_le hω)
    · rw [indicator_of_notMem hωE, markedKernel_env_zero P μ J O Ms Xb D ω hE hωE]
  have hrestricted : Measure.map (fun ξ : MarkedState D => ξ.ω)
      (markedMeasure P μ J O Ms Xb D M) ≤
      P.withDensity (fun ω => 24 * ENNReal.ofReal (PartE.boxWeight ω 2)) :=
    (Measure.map_mono Measure.restrict_le_self hm).trans hbound
  have hI : Integrable (fun ω => PartE.boxWeight ω 2) P :=
    (PartE.memLp_two_boxWeight_route P hP 2).integrable (by norm_num)
  refine ⟨hrestricted, (lintegral_ofReal_le_lintegral_enorm _).trans_lt hI.2, ?_⟩
  have htotal := hrestricted univ
  rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, lintegral_const_mul' _ _ (by norm_num)] at htotal
  simpa only [Measure.restrict_univ] using htotal

end AhlbergHoffman.A2.PartF
