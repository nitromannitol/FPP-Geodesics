/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.FluxIdentity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Invariance of the conditional marked crossing measure

Restrict to the invariant positive-velocity set
and normalize. The proof also covers zero mass and needs no Palm positivity.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace MarkedCrossingAux

/-- An almost everywhere measurable measure-preserving map preserves conditional
measure on a null-measurable invariant set, including when the set has zero mass. -/
theorem marked_cond_map {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {T : α → α} (hm : AEMeasurable T ν) (hmap : ν.map T = ν)
    {A : Set α} (hA : NullMeasurableSet A ν) (hinv : T ⁻¹' A =ᵐ[ν] A) :
    AEMeasurable T ν[|A] ∧ (ν[|A]).map T = ν[|A] := by
  have hpre : T ⁻¹' (toMeasurable ν A) =ᵐ[ν] A := by
    have hh : ∀ᵐ x ∂ν.map T, (x ∈ toMeasurable ν A) = (x ∈ A) := by
      rw [hmap]
      exact hA.toMeasurable_ae_eq
    have he : T ⁻¹' (toMeasurable ν A) =ᵐ[ν] T ⁻¹' A := ae_of_ae_map hm hh
    exact he.trans hinv
  have hr : (ν.restrict A).map T = ν.restrict A := by
    calc
      (ν.restrict A).map T = (ν.restrict (T ⁻¹' (toMeasurable ν A))).map T :=
        congrArg (Measure.map T) (Measure.restrict_congr_set hpre).symm
      _ = (ν.map T).restrict (toMeasurable ν A) :=
        (Measure.restrict_map_of_aemeasurable hm (measurableSet_toMeasurable ν A)).symm
      _ = ν.restrict A := by rw [hmap, Measure.restrict_congr_set hA.toMeasurable_ae_eq]
  refine ⟨hm.mono_ac cond_absolutelyContinuous, ?_⟩
  rw [ProbabilityTheory.cond, Measure.map_smul _ hm.restrict, hr]

end MarkedCrossingAux

theorem Route.F814 (hF805 : Stmt.F805) (hF804 : Stmt.F804)
    (hF810 : Stmt.F810) (hF801 : Stmt.F801) : Stmt.F814 := by
  intro P inst hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀
    H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD M hM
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
  have hAi : ∀ᵐ ξ ∂ν, (markedStep D ξ ∈ A ↔ ξ ∈ A) ∧
      (markedBack D ξ ∈ A ↔ ξ ∈ A) := by
    filter_upwards [hmem, hSmem, hBmem, hVS, hBS, hinv] with ξ h0 h1 h2 h3 h4 h5
    rw [h5.2.2.2] at h4
    rw [h3] at h1
    rw [← h4] at h2
    exact ⟨h1.trans h0.symm, h2.trans h0.symm⟩
  obtain ⟨hS, hSe⟩ := MarkedCrossingAux.marked_cond_map hSm hSmap hAmν
    (Filter.eventuallyEqSet_iff.mpr (hAi.mono fun ξ h => h.1))
  obtain ⟨hB, hBe⟩ := MarkedCrossingAux.marked_cond_map hBm hBmap hAmν
    (Filter.eventuallyEqSet_iff.mpr (hAi.mono fun ξ h => h.2))
  exact ⟨hS, hB, hSe, hBe⟩

end AhlbergHoffman.A2.PartF
