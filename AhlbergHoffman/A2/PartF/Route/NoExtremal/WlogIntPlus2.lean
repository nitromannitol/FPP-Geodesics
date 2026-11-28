/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.NoExtremal
public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem
public import AhlbergHoffman.A2.PartF.Route.DetourCost.BasicTranslate

/-!
# Bigeodesics at Palm sites

Translate the selection along the Palm orbit and use
extremality to identify the signs of both arms.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

/-- Every selected translate has two one-sided signs. -/
theorem Route.F519 (hF511 : Stmt.F511) (hF516 : Stmt.F516)
    (hF558 : Stmt.F558) : Stmt.F519 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀ X hX R hR q₀ hq₀
  have hsel : ∀ᵐ ω ∂P, ∀ x : Vertex, ∀ ρ : Slope,
      (latticeShift x ω, ρ) ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R →
      q₀ (latticeShift x ω, ρ) ∈ Qbi₀ (latticeShift x ω) 0 (J.int μ) ∧
      BusemannLinearTo (latticeShift x ω)
        (fun n : ℕ => q₀ (latticeShift x ω, ρ) n) ρ := by
    apply ae_all_iff.mpr
    intro x
    have hm : MeasurePreserving (latticeShift x) P P := by
      rw [latticeShift_eq_shift]
      exact hP.ergodic.1.measurePreserving_shift x
    exact hm.quasiMeasurePreserving.ae hq₀.1
  filter_upwards [hsel, hF511 P hP hμ hQ hC hJ hc H₀ hH₀ hX hR,
    hF558 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR,
    hF516 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR]
    with ω hs hi he ha ρ hz m
  have hq := hs (X ω ρ m) ρ (he ρ hz m)
  have horbit := hi ρ (palmExt_subset_palmSpace hz) m
  have hmem : palmBigeo X R q₀ m (ω, ρ) ∈ Qbi₀ ω (X ω ρ m) (J.int μ) := by
    have ht := DetourCostAux.Qbi_translate ω (X ω ρ m) 0
      (q₀ (latticeShift (X ω ρ m) ω, ρ)) (J.int μ) [] hq.1
    unfold palmBigeo
    rw [horbit]
    simpa only [Qbi₀, zero_add, List.map_nil] using ht
  have hlin : BusemannLinearTo ω (fun n : ℕ => palmBigeo X R q₀ m (ω, ρ) n) ρ := by
    simpa only [palmBigeo, horbit] using PartA.fixed_busemannLinearTo_shift hq.2
  obtain ⟨hp, hn⟩ := ha ρ hz m _ hmem hlin
  refine ⟨hmem, hlin, ?_, ?_⟩
  · rcases hp with hp | hp
    · exact ⟨true, hp⟩
    · exact ⟨false, hp⟩
  · rcases hn with hn | hn
    · exact ⟨true, hn⟩
    · exact ⟨false, hn⟩

/-- A countable intersection of full-measure orbit events has full measure. -/
theorem Route.F517 (hF506 : Stmt.F506) (hF512 : Stmt.F512)
    (hF513 : Stmt.F513) : Stmt.F517 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O _ t₀ δ₀ γ hc H₀ hH₀ hA X hX R hR Q₀ hQ₀ hn
  have hf := hF506 P hP hμ hQ hC hJ hc H₀ hH₀ hA hQ₀
  have hm := hF512 P hP hμ hQ hC hJ hc H₀ hH₀ hA hX hR hQ₀
  have hp := hF513 P hP hμ hQ hC hJ hc H₀ hH₀ hA hX hR hQ₀
  have ht : Tendsto (siteShift X) (ae Q₀) (ae Q₀) := by
    simpa only [hp.1] using Measure.tendsto_ae_map hm.1
  have hr : Tendsto R (ae Q₀) (ae Q₀) := by
    simpa only [hp.2] using Measure.tendsto_ae_map hm.2
  have hb : ∀ᵐ z ∂Q₀, z ∈ palmSpace μ C J t₀ (H₀ : ℝ) \
      (palmIntPlus μ C J t₀ (H₀ : ℝ) O ∪ palmIntMinus μ C J t₀ (H₀ : ℝ) O) := by
    filter_upwards [show ∀ᵐ z ∂Q₀, z ∈ palmSpace μ C J t₀ (H₀ : ℝ) from
      mem_ae_iff.mpr hf.2.1, show ∀ᵐ z ∂Q₀,
        z ∉ palmIntPlus μ C J t₀ (H₀ : ℝ) O ∪
          palmIntMinus μ C J t₀ (H₀ : ℝ) O from measure_eq_zero_iff_ae_notMem.mp hn]
      with z hz hz'
    exact ⟨hz, hz'⟩
  apply mem_ae_iff.mp
  change ∀ᵐ z ∂Q₀, ∀ m : ℤ, _
  apply ae_all_iff.mpr
  intro m
  cases m with
  | ofNat n => exact (ht.iterate n).eventually hb
  | negSucc n => exact (hr.iterate (n + 1)).eventually hb

end AhlbergHoffman.A2.PartF
