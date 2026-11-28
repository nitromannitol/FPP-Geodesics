/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.PalmSystem.TInvarianceMeasure

/-!
# Invariance of the horizontal Palm measure

Apply mass transport to consecutive horizontal sites, counting their slope
marks, then use the almost sure inverse to obtain backward invariance.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
open PalmSystemAux

theorem Route.F513 (hF500 : Stmt.F500) (hF503 : Stmt.F503) (hF506 : Stmt.F506)
    (hF508 : Stmt.F508) (hF512 : Stmt.F512) : Stmt.F513 := by
  classical
  intro P _ hP μ hμ Q hQ C hC J hJ t₀ δ₀ γ hc H₀ hH₀ hA X hX R hR Q₀ hQ₀
  obtain ⟨Ω, _, hΩae, hBm⟩ := hF503 P hP hμ hQ hC hJ hc H₀ hH₀
  let B : Set (Config × Slope) := {z | z.1 ∈ Ω ∧ z ∈ palmSpace μ C J t₀ (H₀ : ℝ)}
  have hB : MeasurableSet B := hBm
  obtain ⟨_, hsupp, _, _, _, _, hac⟩ := hF506 P hP hμ hQ hC hJ hc H₀ hH₀ hA hQ₀
  obtain ⟨hT, hRm⟩ := hF512 P hP hμ hQ hC hJ hc H₀ hH₀ hA hX hR hQ₀
  have lift_ae {p : Config → Prop} (h : ∀ᵐ ω ∂P, p ω) : ∀ᵐ z ∂Q₀, p z.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hac.ae_le h)
  have hτ (y : Vertex) : MeasurePreserving (latticeShift y) P P := by
    rw [latticeShift_eq_shift]
    exact hP.ergodic.1.measurePreserving_shift y
  have hΩall : ∀ᵐ ω ∂P, ∀ y : Vertex, latticeShift y ω ∈ Ω :=
    ae_all_iff.mpr fun y => (hτ y).quasiMeasurePreserving.ae hΩae
  have hBae : ∀ᵐ ω ∂P, ∀ ρ, (ω, ρ) ∈ B ↔
      (ω, ρ) ∈ palmSpace μ C J t₀ (H₀ : ℝ) := by
    filter_upwards [hΩae] with ω hω ρ
    exact and_iff_right hω
  obtain ⟨hheavy, hcov⟩ := hF500 P hP hμ hQ hC hJ (t₀ := t₀)
  have hends : ∀ᵐ ω ∂P, ∀ ρ,
      (∀ b, (ω, ρ) ∈ consecutivePalmSites (H₀ : ℝ) B 0 b ↔
        (ω, ρ) ∈ B ∧ X ω ρ 1 = b) ∧
      (∀ a, (ω, ρ) ∈ consecutivePalmSites (H₀ : ℝ) B a 0 ↔
        (ω, ρ) ∈ B ∧ X ω ρ (-1) = a) := by
    filter_upwards [hΩall, hcov, hF508 P hP hμ hQ hC hJ hc H₀ hH₀ hX,
      hBae] with ω hω hcw he hb ρ
    have hs (y : Vertex) : y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) 0 ρ ω ↔
        y ∈ horizLattice (H₀ : ℝ) ∧ markedTranslate y (ω, ρ) ∈ B := by
      change (_ ∧ _ ∧ _) ↔ _
      simp only [sub_zero]
      constructor
      · rintro ⟨hy, ha, hr⟩
        exact ⟨hy, hω y, hr.1, (hcw (H₀ : ℝ) y).1.mp ha,
          by change ρ ∈ heavyBigeoSlopes μ J t₀ (latticeShift y ω) 0
             rw [hheavy]; exact hr⟩
      · rintro ⟨hy, _, _, ha, hh⟩
        exact ⟨hy, (hcw (H₀ : ℝ) y).1.mpr ha, by rw [← hheavy]; exact hh⟩
    by_cases hz : (ω, ρ) ∈ B
    · have hh := consecutivePalmSites_endpoints (he ρ ((hb ρ).mp hz)) hs
      exact ⟨fun b => (hh.1 b).trans (and_iff_right hz).symm,
        fun a => (hh.2 a).trans (and_iff_right hz).symm⟩
    · constructor
      · intro b
        constructor
        · intro hh
          exact False.elim (hz (by simpa only [markedTranslate_zero] using hh.1))
        · exact fun hh => False.elim (hz hh.1)
      · intro a
        constructor
        · intro hh
          exact False.elim (hz (by simpa only [markedTranslate_zero] using hh.2.1))
        · exact fun hh => False.elim (hz hh.1)
  have hBfull : ∀ᵐ z ∂Q₀, z ∈ B := by
    filter_upwards [lift_ae hΩae,
      (show ∀ᵐ z ∂Q₀, z ∈ palmSpace μ C J t₀ (H₀ : ℝ) from ae_iff.mpr hsupp)] with z hω hz
    exact ⟨hω, hz⟩
  have hforward : Measure.map (siteShift X) Q₀ = Q₀ :=
    map_siteShift_of_consecutive hB (fun F hF => palmMeasure_eq_lintegral_section hQ₀ hBae hF)
      hτ hT hBfull hends (lift_ae hends)
  refine ⟨hforward, ?_⟩
  have hinv : (fun z => R (siteShift X z)) =ᵐ[Q₀] id := by
    filter_upwards [lift_ae hR,
      (show ∀ᵐ z ∂Q₀, z ∈ palmSpace μ C J t₀ (H₀ : ℝ) from ae_iff.mpr hsupp)] with z hz hm
    exact (hz z.2 hm).1
  calc
    Measure.map R Q₀ = Measure.map R (Measure.map (siteShift X) Q₀) := by rw [hforward]
    _ = Measure.map (fun z => R (siteShift X z)) Q₀ := by
      exact AEMeasurable.map_map_of_aemeasurable (by rwa [hforward]) hT
    _ = Measure.map id Q₀ := Measure.map_congr hinv
    _ = Q₀ := Measure.map_id

end AhlbergHoffman.A2.PartF
