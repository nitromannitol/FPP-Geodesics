/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.SigmaVarConstructionMeasurable
public import AhlbergHoffman.A2.PartF.Stmt.JumpFlux

/-!
# Construction of the marked current

Express the fixed-environment current in coordinates,
then use the Borel enumeration of the slopes and the joint Borel profiles.
-/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour
namespace MarkedCrossingAux

/-- Borel measurability on a fixed fibre gives null measurability for the Dirac level measure. -/
theorem nullMeasurableSet_levelMeasure_dirac (L : Config → ℝ) (ω : Config) {S : Set LevelBase}
    (hS : MeasurableSet (Prod.mk ω ⁻¹' S)) :
    NullMeasurableSet S (levelMeasure (Measure.dirac ω) L) := by
  let ν : Measure (ℝ × ℝ) := (volume.prod volume).restrict (Ioo 0 (L ω) ×ˢ univ)
  have heq : levelMeasure (Measure.dirac ω) L = ν.map (Prod.mk ω) := by
    ext A hA
    rw [levelMeasure_dirac_apply, (measurableEmbedding_prodMk_left ω).map_apply]
  rw [heq]
  have hm : MeasurableSet (Prod.mk ω '' (Prod.mk ω ⁻¹' S)) :=
    (measurableEmbedding_prodMk_left ω).measurableSet_image.mpr hS
  apply hm.nullMeasurableSet.congr
  change ∀ᵐ p ∂ν.map (Prod.mk ω), (p ∈ Prod.mk ω '' (Prod.mk ω ⁻¹' S)) = (p ∈ S)
  rw [(measurableEmbedding_prodMk_left ω).ae_map_iff]
  exact ae_of_all _ fun p => by simp

/-- Exact slice formula; the global data need not be Borel. -/
theorem currentMeasure_dirac_apply (L : Config → ℝ) (B : Config → ℝ → Cocycle)
    (ω : Config) {A : Set (CrossingState L B)} (hA : MeasurableSet A) :
    currentMeasure (Measure.dirac ω) L B A =
      ∑ i : Fin 4, levelMeasure (Measure.dirac ω) L (pull i A) := by
  unfold currentMeasure
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Measure.map_apply (measurable_stateOf i) hA]
  exact Measure.comap_apply₀ _ _ Subtype.val_injective
    (fun s hs => Measure.MeasurableSet.nullMeasurableSet_subtype_coe
      (nullMeasurableSet_levelMeasure_dirac L ω (measurable_outSet_section L B ω i)) hs)
    ((measurable_stateOf i) hA).nullMeasurableSet

/-- Integrating an almost-everywhere measurable family of measures defines a measure. -/
theorem exists_measure_lintegral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure α) (κ : α → Measure β)
    (hm : ∀ A, MeasurableSet A → AEMeasurable (fun a => κ a A) ν) :
    ∃ M : Measure β, ∀ A, MeasurableSet A → M A = ∫⁻ a, κ a A ∂ν := by
  let M : Measure β := Measure.ofMeasurable
    (fun A _ => ∫⁻ a, κ a A ∂ν) (by simp only [measure_empty, lintegral_zero]) (by
      intro f hf hd
      simp_rw [measure_iUnion hd hf]
      exact lintegral_tsum (fun n => hm (f n) (hf n)))
  exact ⟨M, fun A hA => Measure.ofMeasurable_apply A hA⟩

end MarkedCrossingAux
end AhlbergHoffman.A2.PartF
