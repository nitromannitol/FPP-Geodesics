/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.NoExtremal
public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem

/-!
# Reduction to two positive ends

The four null end events cannot cover the full extremal regime.
All inputs from the rest of the proof are explicit conditional hypotheses.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

/-- Some interior Palm event has positive measure. -/
theorem Route.F529 (hF506 : Stmt.F506) (hF517 : Stmt.F517) (hF518 : Stmt.F518)
    (hF522 : Stmt.F522) (hF525 : Stmt.F525) (hF528 : Stmt.F528) : Stmt.F529 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀ hA X hX R hR Q₀ hQ₀
  by_contra h
  have hp : Q₀ (palmIntPlus μ C J t₀ (H₀ : ℝ) O) = 0 :=
    le_antisymm (le_of_not_gt (fun hh => h (Or.inl hh))) (zero_le)
  have hm : Q₀ (palmIntMinus μ C J t₀ (H₀ : ℝ) O) = 0 :=
    le_antisymm (le_of_not_gt (fun hh => h (Or.inr hh))) (zero_le)
  have hu : Q₀ (palmIntPlus μ C J t₀ (H₀ : ℝ) O ∪
      palmIntMinus μ C J t₀ (H₀ : ℝ) O) = 0 := measure_union_null hp hm
  have hext := hF517 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hu
  obtain ⟨q₀, hq₀⟩ := hF518 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR
  have he (τ σ : Bool) : Q₀ {z | z ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R ∧
      2 ≤ (if τ then endSetPlus O X R q₀ σ z else endSetMinus O X R q₀ σ z).encard} = 0 := by
    by_contra hn
    have hpos := lt_of_le_of_ne (zero_le) (Ne.symm hn)
    obtain ⟨J', C', O', X', R', Q₀', q₀', hJ', hC', hO', hA', hX', hR', hQ₀', hq₀', ht⟩ :=
      hF525 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hq₀ τ σ hpos
    rw [hF528 P hP hμ hQ hC' hJ' hO' hc H₀ hH₀ hA' hX' hR' hQ₀' hq₀'] at ht
    exact (lt_irrefl 0) ht
  have hall : ∀ᵐ z ∂Q₀, ∀ τ σ : Bool, ¬ (z ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R ∧
      2 ≤ (if τ then endSetPlus O X R q₀ σ z else endSetMinus O X R q₀ σ z).encard) := by
    exact ae_all_iff.mpr fun τ => ae_all_iff.mpr fun σ =>
      measure_eq_zero_iff_ae_notMem.mp (he τ σ)
  obtain ⟨_, _, _, hpos, _, _, hac⟩ := hF506 P hP hμ hQ hC hJ hc H₀ hH₀ hA hQ₀
  have hends : ∀ᵐ z ∂Q₀, ∀ ρ : Slope, (z.1, ρ) ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R →
      ∃ σ : Bool, 2 ≤ (endSetPlus O X R q₀ σ (z.1, ρ)).encard ∨
        2 ≤ (endSetMinus O X R q₀ σ (z.1, ρ)).encard :=
    ae_of_ae_map measurable_fst.aemeasurable
      (hac.ae_le (hF522 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hq₀))
  have hzero : Q₀ (palmSpace μ C J t₀ (H₀ : ℝ)) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hall, hends, show ∀ᵐ z ∂Q₀, z ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R from
      mem_ae_iff.mpr hext] with z hall hends hz
    obtain ⟨σ, hs⟩ := hends z.2 hz
    rcases hs with hs | hs
    · exact fun _ => hall true σ ⟨hz, hs⟩
    · exact fun _ => hall false σ ⟨hz, hs⟩
  rw [hzero] at hpos
  exact (lt_irrefl 0) hpos

end AhlbergHoffman.A2.PartF
