/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Marked.Defs

/-!
# A skew product of a measure-preserving map and fibrewise slab-preserving maps
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartB.CornerFlux.Marked

/-- The slab measure over a configuration. -/
noncomputable def slab (L : Config → ℝ) (ω : Config) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioo 0 (L ω))).prod volume

theorem measurableSet_levelWindow {L : Config → ℝ} (hL : Measurable L) :
    MeasurableSet (levelWindow L) :=
  (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
    (measurableSet_lt (measurable_fst.comp measurable_snd) (hL.comp measurable_fst))

theorem slab_apply (L : Config → ℝ) (ω : Config) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    slab L ω S = (volume.prod volume) (S ∩ (Ioo 0 (L ω) ×ˢ univ)) := by
  unfold slab
  have := Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (Ioo 0 (L ω)) univ
  rw [Measure.restrict_univ] at this
  rw [this, Measure.restrict_apply hS]

theorem slab_apply_section (L : Config → ℝ) (ω : Config) {A : Set LevelBase} :
    (Prod.mk ω ⁻¹' (A ∩ levelWindow L)) = Prod.mk ω ⁻¹' A ∩ (Ioo 0 (L ω) ×ˢ univ) := by
  ext y
  simp [levelWindow]

theorem levelMeasure_apply {P : Measure Config} [SFinite P] {L : Config → ℝ}
    (hL : Measurable L) {A : Set LevelBase} (hA : MeasurableSet A) :
    levelMeasure P L A = ∫⁻ ω, slab L ω (Prod.mk ω ⁻¹' A) ∂P := by
  unfold levelMeasure
  rw [Measure.restrict_apply hA, Measure.prod_apply (hA.inter (measurableSet_levelWindow hL))]
  refine lintegral_congr fun ω => ?_
  rw [slab_apply L ω (measurable_prodMk_left hA), slab_apply_section]

theorem measurable_slab_section {L : Config → ℝ} (hL : Measurable L) {A : Set LevelBase}
    (hA : MeasurableSet A) : Measurable fun ω => slab L ω (Prod.mk ω ⁻¹' A) := by
  have : (fun ω => slab L ω (Prod.mk ω ⁻¹' A)) =
      fun ω => (volume.prod volume) (Prod.mk ω ⁻¹' (A ∩ levelWindow L)) := by
    funext ω
    rw [slab_apply L ω (measurable_prodMk_left hA), slab_apply_section]
  rw [this]
  exact measurable_measure_prodMk_left (hA.inter (measurableSet_levelWindow hL))

theorem measurePreserving_skew {P : Measure Config} [IsProbabilityMeasure P]
    {L : Config → ℝ} (hL : Measurable L) {θ : Config → Config} (hθ : MeasurePreserving θ P P)
    {F : Config → ℝ × ℝ → ℝ × ℝ} (hF : Measurable fun p : LevelBase => F p.1 p.2)
    (hfib : ∀ᵐ ω ∂P, Measure.map (F ω) (slab L ω) = slab L (θ ω)) :
    MeasurePreserving (fun p : LevelBase => (θ p.1, F p.1 p.2))
      (levelMeasure P L) (levelMeasure P L) := by
  have hf : Measurable fun p : LevelBase => (θ p.1, F p.1 p.2) :=
    (hθ.measurable.comp measurable_fst).prodMk hF
  refine ⟨hf, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply hf hA, levelMeasure_apply hL (hf hA), levelMeasure_apply hL hA]
  have h1 : ∀ᵐ ω ∂P, slab L ω (Prod.mk ω ⁻¹' ((fun p : LevelBase => (θ p.1, F p.1 p.2)) ⁻¹' A))
      = slab L (θ ω) (Prod.mk (θ ω) ⁻¹' A) := by
    filter_upwards [hfib] with ω hω
    have hFω : Measurable (F ω) := hF.comp measurable_prodMk_left
    have := Measure.map_apply (μ := slab L ω) hFω
      (measurable_prodMk_left (x := θ ω) hA)
    rw [hω] at this
    exact this.symm
  rw [lintegral_congr_ae h1]
  have hg := measurable_slab_section hL hA
  have := lintegral_map hg hθ.measurable (μ := P)
  rw [hθ.map_eq] at this
  exact this.symm

end AhlbergHoffman.A2.PartB.CornerFlux.Marked
