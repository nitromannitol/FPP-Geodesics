/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.PalmSystem.TInvarianceTransport

/-!
# Counting-measure form of horizontal Palm invariance

Generic measure calculation for the invariance of the Palm measure. Count the slope marks
of the consecutive-site transport and identify the outgoing and incoming
integrals using the successor and predecessor characterizations.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace PalmSystemAux

theorem map_siteShift_of_consecutive {P : Measure Config} [SFinite P]
    {Q₀ : Measure (Config × Slope)} {B : Set (Config × Slope)} {H : ℝ}
    {X : Config → Slope → ℤ → Vertex}
    (hB : MeasurableSet B)
    (hQ₀ : ∀ F, MeasurableSet F → Q₀ F = ∫⁻ ω, palmSectionCount (B ∩ F) ω ∂P)
    (hτ : ∀ y, MeasurePreserving (latticeShift y) P P)
    (hT : AEMeasurable (siteShift X) Q₀)
    (hBfull : ∀ᵐ z ∂Q₀, z ∈ B)
    (hends : ∀ᵐ ω ∂P, ∀ ρ,
      (∀ b, (ω, ρ) ∈ consecutivePalmSites H B 0 b ↔ (ω, ρ) ∈ B ∧ X ω ρ 1 = b) ∧
      (∀ a, (ω, ρ) ∈ consecutivePalmSites H B a 0 ↔ (ω, ρ) ∈ B ∧ X ω ρ (-1) = a))
    (hendsQ : ∀ᵐ z ∂Q₀, ∀ ρ,
      (∀ b, (z.1, ρ) ∈ consecutivePalmSites H B 0 b ↔ (z.1, ρ) ∈ B ∧ X z.1 ρ 1 = b) ∧
      (∀ a, (z.1, ρ) ∈ consecutivePalmSites H B a 0 ↔ (z.1, ρ) ∈ B ∧ X z.1 ρ (-1) = a)) :
    Measure.map (siteShift X) Q₀ = Q₀ := by
  classical
  apply Measure.ext
  intro F hF
  let D : Vertex → Vertex → Set (Config × Slope) := fun a b =>
    consecutivePalmSites H B a b ∩ markedTranslate b ⁻¹' F
  have hD (a b : Vertex) : MeasurableSet (D a b) :=
    (measurableSet_consecutivePalmSites hB a b).inter
      (hF.preimage (measurable_markedTranslate b))
  let m : Config → Vertex → Vertex → ℝ≥0∞ := fun ω a b => palmSectionCount (D a b) ω
  have hmass : (∫⁻ ω, ∑' b, m ω 0 b ∂P) = ∫⁻ ω, ∑' a, m ω a 0 ∂P := by
    apply MassTransport.lintegral_tsum_out_eq_in_ae hτ
    · exact fun a b => aemeasurable_palmSectionCount P (hD a b)
    · intro y a b
      exact ae_of_all _ fun ω => by
        apply congrArg (fun s : Set Slope => (s.encard : ℝ≥0∞))
        ext ρ
        change ((latticeShift y ω, ρ) ∈ consecutivePalmSites H B a b ∧
          markedTranslate b (latticeShift y ω, ρ) ∈ F) ↔
          ((ω, ρ) ∈ consecutivePalmSites H B (a + y) (b + y) ∧
          markedTranslate (b + y) (ω, ρ) ∈ F)
        rw [consecutivePalmSites_translate]
        simp only [markedTranslate, latticeShift_latticeShift, add_comm y]
  have hout : (∫⁻ ω, ∑' b, m ω 0 b ∂P) = (Measure.map (siteShift X) Q₀) F := by
    rw [lintegral_tsum (fun b => aemeasurable_palmSectionCount P (hD 0 b))]
    have heq (b : Vertex) : (∫⁻ ω, m ω 0 b ∂P) = Q₀ (D 0 b) := by
      rw [hQ₀ (D 0 b) (hD 0 b)]
      apply lintegral_congr
      intro ω
      apply congrArg (fun s : Set Slope => (s.encard : ℝ≥0∞))
      ext ρ
      change (ω, ρ) ∈ D 0 b ↔ (ω, ρ) ∈ B ∩ D 0 b
      exact (and_iff_right_of_imp (fun h => by simpa only [markedTranslate_zero] using h.1.1)).symm
    change (∑' b, ∫⁻ ω, m ω 0 b ∂P) = _
    simp_rw [heq]
    rw [Measure.map_apply_of_aemeasurable hT hF]
    have hmeasure (b : Vertex) : Q₀ (D 0 b) =
        ∫⁻ z, (D 0 b).indicator (fun _ => (1 : ℝ≥0∞)) z ∂Q₀ := by
      simpa only [one_mul] using (lintegral_indicator_const (μ := Q₀) (hD 0 b) 1).symm
    simp_rw [hmeasure]
    rw [← lintegral_tsum (fun b => (measurable_const.indicator (hD 0 b)).aemeasurable)]
    rw [← lintegral_indicator_one₀ (hT.nullMeasurable hF)]
    apply lintegral_congr_ae
    filter_upwards [hendsQ, hBfull] with z hz hb
    have heq (b : Vertex) : z ∈ D 0 b ↔ X z.1 z.2 1 = b ∧ siteShift X z ∈ F := by
      change (z ∈ consecutivePalmSites H B 0 b ∧ markedTranslate b z ∈ F) ↔ _
      rw [(hz z.2).1 b, and_iff_right hb]
      constructor
      · rintro ⟨he, hf⟩
        exact ⟨he, by simpa only [siteShift, ← he, markedTranslate] using hf⟩
      · rintro ⟨he, hf⟩
        exact ⟨he, by simpa only [siteShift, he, markedTranslate] using hf⟩
    rw [tsum_eq_single (X z.1 z.2 1)]
    · by_cases hf : siteShift X z ∈ F
      · simp only [indicator_of_mem ((heq _).mpr ⟨rfl, hf⟩), indicator_of_mem (show z ∈ siteShift X ⁻¹' F from hf), Pi.one_apply]
      · rw [indicator_of_notMem (fun h => hf ((heq _).mp h).2)]
        exact (indicator_of_notMem (show z ∉ siteShift X ⁻¹' F from hf) _).symm
    · intro b hb'
      exact indicator_of_notMem (fun h => hb' ((heq b).mp h).1.symm) _
  have hin : (∫⁻ ω, ∑' a, m ω a 0 ∂P) = Q₀ F := by
    rw [hQ₀ F hF]
    apply lintegral_congr_ae
    filter_upwards [hends] with ω hω
    simp only [m, palmSectionCount_eq_tsum]
    rw [ENNReal.tsum_comm]
    apply tsum_congr
    intro ρ
    have hd (a : Vertex) : (ω, ρ) ∈ D a 0 ↔
        (ω, ρ) ∈ B ∩ F ∧ X ω ρ (-1) = a := by
      simp only [D, mem_inter_iff, mem_preimage, markedTranslate_zero, (hω ρ).2 a]
      tauto
    rw [tsum_eq_single (X ω ρ (-1))]
    · by_cases hf : (ω, ρ) ∈ B ∩ F
      · simp only [indicator_of_mem ((hd _).mpr ⟨hf, rfl⟩), indicator_of_mem hf]
      · simp only [indicator_of_notMem (fun h => hf ((hd _).mp h).1), indicator_of_notMem hf]
    · intro a ha
      exact indicator_of_notMem (fun h => ha ((hd a).mp h).2.symm) _
  exact hout.symm.trans (hmass.trans hin)

end PalmSystemAux
end AhlbergHoffman.A2.PartF
