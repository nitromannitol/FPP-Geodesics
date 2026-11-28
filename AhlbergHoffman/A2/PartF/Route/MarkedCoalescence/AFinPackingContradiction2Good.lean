/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedCoalescence.AFinPackingContradiction2
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# The full invariant set of good marked states

Coalescence and end order give conditional fullness.
The invariant velocity identifies the conditioning event as a null-measurable
set, even when that event has zero mass. Conditional fullness and finiteness
then identify the good set with the conditioning event modulo null sets.
-/
@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace MarkedCoalescenceAux

/-- A conditionally full subset of a finite-mass event agrees with that event almost surely. -/
theorem ae_eq_of_cond_full {α : Type*} [MeasurableSpace α] {ν : Measure α} {A B : Set α}
    (hA : NullMeasurableSet A ν) (hfin : ν A ≠ ⊤) (hBA : B ⊆ A)
    (hfull : ∀ᵐ x ∂ν[|A], x ∈ B) : B =ᵐ[ν] A := by
  have hr : ∀ᵐ x ∂ν.restrict A, x ∈ B :=
    (Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr hfin)).1 hfull
  filter_upwards [(ae_restrict_iff'₀ hA).1 hr] with x hx
  exact propext ⟨fun h => hBA h, hx⟩

/-- A state has at most one velocity. -/
theorem markedVelocity_unique {D : MarkedVarData} {ξ : MarkedState D} {v w : Plane}
    (hv : HasMarkedVelocity D ξ v) (hw : HasMarkedVelocity D ξ w) : v = w :=
  tendsto_nhds_unique hv.1 hw.1

end MarkedCoalescenceAux
open MarkedCoalescenceAux

theorem Route.F834 (hF827 : Stmt.F827) (hF833 : Stmt.F833) (hF806 : Stmt.F806)
    (hF801 : Stmt.F801) (hF802 : Stmt.F802) (hF804 : Stmt.F804)
    (hF805 : Stmt.F805) (hF810 : Stmt.F810) : Stmt.F834 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD G hG M hM
  let ν := markedMeasure P μ J O Ms Xb D M
  let A := markedSigmaPlus P μ J O Ms Xb D
  let B := markedGood P μ C J O Ms Xb D G
  have hb := hF802 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM
  have hac₀ : Measure.map (fun ξ : MarkedState D => ξ.ω) ν ≪ P :=
    (Measure.absolutelyContinuous_of_le hb.1).trans (withDensity_absolutelyContinuous _ _)
  have hac : Measure.map (fun ξ : MarkedState D => ξ.ω) (markedPlusMeasure P μ J O Ms Xb D M) ≪ P :=
    ((cond_absolutelyContinuous (μ := ν) (s := A)).map (MarkedCrossingAux.measurable_marked_env D)).trans hac₀
  have hsigma := (hF801 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM).1
  have hs₀ : ∀ᵐ ξ ∂ν, ξ ∈ markedSigma P μ J O Ms Xb D := ae_restrict_mem₀ hsigma
  obtain ⟨V, hVm, _, hv, hvs, _⟩ := hF810 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM
  have hmem : ∀ᵐ ξ ∂ν, ξ ∈ A ↔ 0 < inner ℝ (V ξ) (toPlane (0, 1)) := by
    filter_upwards [hs₀, hv] with ξ hξ hvξ
    constructor
    · rintro ⟨_, w, hw, hpos⟩
      rwa [markedVelocity_unique hvξ hw]
    · exact fun h => ⟨hξ, V ξ, hvξ, h⟩
  have hAm₀ : NullMeasurableSet A ν := by
    apply (nullMeasurableSet_lt aemeasurable_const (hVm.inner_const (𝕜 := ℝ) (c := toPlane (0, 1)))).congr
    filter_upwards [hmem] with ξ hξ
    exact propext hξ.symm
  have hAfinite : ν A ≠ ⊤ := by
    apply ne_of_lt
    refine (measure_mono (subset_univ A)).trans_lt (hb.2.2.trans_lt ?_)
    exact ENNReal.mul_lt_top (by norm_num) hb.2.1
  have hs : ∀ᵐ ξ ∂markedPlusMeasure P μ J O Ms Xb D M, ξ ∈ A := ae_cond_mem₀ hAm₀
  have hd := ae_marked_environment hac
    (hF806 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD)
  have hfull : ∀ᵐ ξ ∂markedPlusMeasure P μ J O Ms Xb D M, ξ ∈ B := by
    filter_upwards [hs, hd,
      hF827 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM,
      hF833 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM]
      with ξ hξ hdξ hco ho
    obtain ⟨hl, hu⟩ := hdξ ξ rfl hξ.1.2.1
    exact ⟨hξ, hl, hu, hco false hu, hco true hl, ho hl hu⟩
  have hBA : B ⊆ A := fun ξ hξ => hξ.1
  have heq : B =ᵐ[ν] A := ae_eq_of_cond_full hAm₀ hAfinite hBA hfull
  have hBm₀ : NullMeasurableSet B ν := hAm₀.congr heq.symm
  have hBm : NullMeasurableSet B M :=
    (nullMeasurableSet_restrict_of_subset (fun ξ hξ => hξ.1.1)).1 hBm₀
  obtain ⟨hf, hg, hfm, hgm⟩ := hF805 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM
  have hpullf {p : MarkedState D → Prop} (h : ∀ᵐ ξ ∂ν, p ξ) : ∀ᵐ ξ ∂ν, p (markedStep D ξ) :=
    ae_of_ae_map hf (hfm.symm ▸ h)
  have hpullg {p : MarkedState D → Prop} (h : ∀ᵐ ξ ∂ν, p ξ) : ∀ᵐ ξ ∂ν, p (markedBack D ξ) :=
    ae_of_ae_map hg (hgm.symm ▸ h)
  have hinv : ∀ᵐ ξ ∂ν, (markedStep D ξ ∈ A ↔ ξ ∈ A) ∧ (markedBack D ξ ∈ A ↔ ξ ∈ A) := by
    filter_upwards [hmem, hpullf hmem, hpullg hmem, hvs, hpullg hvs,
      hF804 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM]
      with ξ h0 hf hg h1 h2 hinv
    have hback : V (markedBack D ξ) = V ξ := by
      rw [hinv.2.2.2] at h2
      exact h2.symm
    exact ⟨by rw [hf, h1, h0], by rw [hg, hback, h0]⟩
  refine ⟨hfull, hBm, ?_⟩
  filter_upwards [heq, hpullf heq, hpullg heq, hinv] with ξ h0 hf hg hi
  exact ⟨by simpa only [← h0, ← hf] using hi.1,
    by simpa only [← h0, ← hg] using hi.2⟩

end AhlbergHoffman.A2.PartF
