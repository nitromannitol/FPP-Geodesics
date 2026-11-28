/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.MarkedCrossing
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Positive marked crossing measure

Positivity from the flux identity, normalization,
and invariance from uniqueness of the velocity.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace MarkedCrossingAux

theorem markedVelocity_unique_of_tendsto {D : MarkedVarData} {ξ : MarkedState D} {v w : Plane}
    (hv : HasMarkedVelocity D ξ v) (hw : HasMarkedVelocity D ξ w) : v = w :=
  tendsto_nhds_unique hv.1 hw.1

end MarkedCrossingAux

theorem Route.F813 (hF812 : Stmt.F812) (hF810 : Stmt.F810)
    (hF802 : Stmt.F802) (hF805 : Stmt.F805) (hF801 : Stmt.F801)
    (hF804 : Stmt.F804) : Stmt.F813 := by
  intro P inst hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀
    H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb hpos D hD M hM
  let ν := markedMeasure P μ J O Ms Xb D M
  let A := markedSigmaPlus P μ J O Ms Xb D
  have hσ := (hF801 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA
    hX hR hQ₀ Xb hXb hD hM).1
  obtain ⟨V, hVm, _, hV, hVS, _⟩ := hF810 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀
    H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM
  obtain ⟨hSm, hBm, hSmap, hBmap⟩ := hF805 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀
    H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM
  have hinv := hF804 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀
    H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM
  have hmem : ∀ᵐ ξ ∂ν, (ξ ∈ A ↔ 0 < inner ℝ (V ξ) (toPlane (0, 1))) := by
    filter_upwards [ae_restrict_mem₀ hσ, hV] with ξ hξ hv
    constructor
    · rintro ⟨_, w, hw, hp⟩
      rwa [MarkedCrossingAux.markedVelocity_unique_of_tendsto hv hw]
    · exact fun hp => ⟨hξ, V ξ, hv, hp⟩
  have hAmν : NullMeasurableSet A ν := by
    have hm := (hVm.inner_const (c := toPlane (0, 1))).nullMeasurable (measurableSet_Ioi (a := (0 : ℝ)))
    exact hm.congr (Filter.eventuallyEqSet_iff.mpr hmem).symm
  have hAm : NullMeasurableSet A M :=
    (nullMeasurableSet_restrict_of_subset
      (markedSigmaPlus_subset_markedSigma P μ J O Ms Xb D)).mp hAmν
  obtain ⟨_, hflux, hfluxpos⟩ := hF812 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀
    H₀ hH₀ hA hX hR hQ₀ Xb hXb hpos hD hM V hVm hV
  have hApos : 0 < ν A := by
    by_contra hn
    have hz : ν A = 0 := le_antisymm (le_of_not_gt hn) (zero_le)
    have hnot : ∀ᵐ ξ ∂ν, ξ ∉ A := by
      apply ae_iff.mpr
      simpa only [not_not, Set.ofPred_mem_eq] using hz
    have hle : (∫ ξ, inner ℝ (V ξ) (toPlane (0, 1)) ∂ν) ≤ 0 := by
      apply integral_nonpos_of_ae
      filter_upwards [hnot, hmem] with ξ hn hm
      exact le_of_not_gt (fun hp => hn (hm.mpr hp))
    exact (not_lt_of_ge hle) (hflux ▸ hfluxpos)
  obtain ⟨hbound, hint, hfin⟩ := hF802 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀
    H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM
  have hνfin : ν univ < ⊤ := lt_of_le_of_lt hfin (ENNReal.mul_lt_top (by norm_num) hint)
  have hprob : IsProbabilityMeasure (markedPlusMeasure P μ J O Ms Xb D M) :=
    cond_isProbabilityMeasure_of_finite hApos.ne' ((lt_of_le_of_lt (measure_mono (subset_univ A)) hνfin).ne)
  have hSmem : ∀ᵐ ξ ∂ν, (markedStep D ξ ∈ A ↔ 0 < inner ℝ (V (markedStep D ξ)) (toPlane (0, 1))) := by
    have hh := hmem
    change ∀ᵐ ξ ∂(markedMeasure P μ J O Ms Xb D M), _ at hh
    rw [← hSmap] at hh
    exact ae_of_ae_map hSm hh
  have hBmem : ∀ᵐ ξ ∂ν, (markedBack D ξ ∈ A ↔ 0 < inner ℝ (V (markedBack D ξ)) (toPlane (0, 1))) := by
    have hh := hmem
    change ∀ᵐ ξ ∂(markedMeasure P μ J O Ms Xb D M), _ at hh
    rw [← hBmap] at hh
    exact ae_of_ae_map hBm hh
  have hBS : ∀ᵐ ξ ∂ν, V (markedStep D (markedBack D ξ)) = V (markedBack D ξ) := by
    have hh := hVS
    change ∀ᵐ ξ ∂(markedMeasure P μ J O Ms Xb D M), _ at hh
    rw [← hBmap] at hh
    exact ae_of_ae_map hBm hh
  refine ⟨hApos, hAm, hprob, ?_, ?_⟩
  · filter_upwards [hmem, hSmem, hBmem, hVS, hBS, hinv] with ξ h0 h1 h2 h3 h4 h5
    rw [h5.2.2.2] at h4
    rw [h3] at h1
    rw [← h4] at h2
    exact ⟨h1.trans h0.symm, h2.trans h0.symm⟩
  · have hac : markedPlusMeasure P μ J O Ms Xb D M ≪ ν := cond_absolutelyContinuous
    have henv : Measurable (fun ξ : MarkedState D => ξ.ω) := by
      exact ((comap_measurable (MarkedState.coord (D := D))).fst)
    exact (hac.map henv).trans
      ((Measure.absolutelyContinuous_of_le hbound).trans (withDensity_absolutelyContinuous _ _))

end AhlbergHoffman.A2.PartF
