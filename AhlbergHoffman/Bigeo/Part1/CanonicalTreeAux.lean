/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.R418.Deductions.Basic

/-!
# Helper for the canonical tree from the sector family and the ray event

The sector family of `R418.Sector.sector` holds almost surely; a Borel subset of full measure, intersected
over all translates, gives the shift-invariant event `Ω_ρ`. Uniqueness among rays with `Dir(g) ∩ S_ρ ≠ ∅`
uses the ray event `Ω_ray` (supplied as a hypothesis, discharged in the main statement).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.Bigeo.Part1

open AhlbergHoffman.R418

theorem canonicalTree_of_rayEvent (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (ρ : Plane →L[ℝ] ℝ) (hρ : IsSupporting μ ρ)
    (Ωray : Set Config) (hR : IsRayEvent P μ Ωray) :
    ∃ (Ωρ : Set Config) (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ), IsCanonicalTree P μ ρ Ωρ G := by
  have hsm := Deductions.smooth hP hμ
  obtain ⟨G, hG, hs⟩ := Sector.sector hP hμ hsm hρ
  have hE := isStationaryExtension_self_of_assumptionA1 hP
  obtain ⟨hRm, hR1, -, hRp⟩ := hR
  have hr : ∀ᵐ ω ∂P, ω ∈ Ωray := mem_ae_iff.2 ((prob_compl_eq_zero_iff hRm).2 hR1)
  have hgood : ∀ᵐ ω ∂P, ω ∈ Ωray ∧ (∀ e : Edge, 0 < ω e) ∧
      Tendsto (fun z : ℤ × ℤ => |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖)
        cofinite (𝓝 0) ∧ Sector.IsSectorFamily μ ρ ω (G ω) := by
    filter_upwards [hr,
      ae_pos_and_existsUnique_geodesic P hP, hμ, hs] with ω h1 h2 h3 h4
    exact ⟨h1, h2.1, h3, h4⟩
  set M : Set Config := (toMeasurable P {ω | ¬ (ω ∈ Ωray ∧ (∀ e : Edge, 0 < ω e) ∧
      Tendsto (fun z : ℤ × ℤ => |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖)
        cofinite (𝓝 0) ∧ Sector.IsSectorFamily μ ρ ω (G ω))})ᶜ with hM
  have hMm : MeasurableSet M := (measurableSet_toMeasurable _ _).compl
  have hM1 : P Mᶜ = 0 := by
    rw [hM, compl_compl, measure_toMeasurable]
    exact hgood
  have hMsub : ∀ ω ∈ M, ω ∈ Ωray ∧ (∀ e : Edge, 0 < ω e) ∧
      Tendsto (fun z : ℤ × ℤ => |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖)
        cofinite (𝓝 0) ∧ Sector.IsSectorFamily μ ρ ω (G ω) := by
    intro ω hω
    by_contra hn
    exact hω (subset_toMeasurable P _ hn)
  have hmeas : ∀ v, Measurable (envAct v) := fun v => (hE.measurePreserving_act v).measurable
  refine ⟨⋂ v, envAct v ⁻¹' M, G, ?_, ?_, ?_, hG.measurable, hG.covariant, ?_⟩
  · exact MeasurableSet.iInter fun v => hmeas v hMm
  · have : P (⋂ v, envAct v ⁻¹' M)ᶜ = 0 := by
      rw [compl_iInter]
      refine measure_iUnion_null fun v => ?_
      rw [← preimage_compl]
      rw [(hE.measurePreserving_act v).measure_preimage hMm.compl.nullMeasurableSet]
      exact hM1
    rw [prob_compl_eq_zero_iff (MeasurableSet.iInter fun v => hmeas v hMm)] at this
    exact this
  · intro w
    ext ω
    simp only [mem_preimage, mem_iInter]
    constructor
    · intro h u
      have := h (u - w)
      rwa [show envAct (u - w) (envAct w ω) = envAct u ω by
        show Shape.shift (u - w) (Shape.shift w ω) = _
        rw [Shape.shift_shift, add_sub_cancel]] at this
    · intro h v
      show Shape.shift v (Shape.shift w ω) ∈ M
      rw [Shape.shift_shift]
      exact h _
  · intro ω hω
    have h0 : ω ∈ M := by
      have := mem_iInter.1 hω 0
      rwa [mem_preimage, show envAct 0 ω = ω from Shape.shift_zero ω] at this
    obtain ⟨hray, hpos, hshape, hF⟩ := hMsub ω h0
    have hlin : ∀ x, ∀ g ∈ rays ω x, BusemannLinearTo ω g ρ → g = G ω x := fun x g hg hl =>
      hF.unique x g ⟨hg, Deductions.isDirectedIn_of_busemannLinearTo hpos hshape hg.2 hl⟩
    refine ⟨fun x => ⟨(hF.mem x).1, hF.busemann x, hlin x, fun g hg ⟨u, hu1, hu2⟩ => ?_⟩,
      hF.coalesce, hF.finite_anc⟩
    obtain ⟨-, ⟨ρ', ⟨hs', hl'⟩, -⟩, hsub⟩ := (hRp ω hray).2.1 x g hg
    have hρ' : ρ' = ρ :=
      Deductions.eq_of_mem_contactArc hsm hs' hρ (hsub ρ' hs' hl' hu1) hu2
    subst hρ'
    exact hlin x g hg hl'
end AhlbergHoffman.Bigeo.Part1
