/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Construction of the Palm measure

Integrate the weighted counting measure on each
section. Almost everywhere measurability on every Borel set comes from the measurability of cardinalities of Borel sections.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace AhlbergHoffman.A2.PartF
namespace PalmSystemAux

/-- Integrating measures whose evaluations are almost everywhere measurable
produces a measure, without requiring a measurable choice of section points. -/
theorem exists_measure_of_ae_evaluations {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (P : Measure α) (ν : α → Measure β)
    (hν : ∀ s, MeasurableSet s → AEMeasurable (fun x => ν x s) P) :
    ∃ M : Measure β, ∀ s, MeasurableSet s → M s = ∫⁻ x, ν x s ∂P := by
  refine ⟨Measure.ofMeasurable (fun s _ => ∫⁻ x, ν x s ∂P) (by simp) ?_, ?_⟩
  · intro f hf hd
    simp_rw [measure_iUnion hd hf]
    exact lintegral_tsum (fun i => hν (f i) (hf i))
  · intro s hs
    exact Measure.ofMeasurable_apply s hs

end PalmSystemAux

theorem Route.F505 (hF504 : Stmt.F504) : Stmt.F505 := by
  intro P _ hP μ hμ Q hQ C hC J hJ t₀ δ₀ γ hc H₀ hH₀
  classical
  let ν : Config → Measure (Config × Slope) := fun ω =>
    (heavyEventA μ C J t₀ (H₀ : ℝ) 0).indicator (fun _ => (1 : ℝ≥0∞)) ω •
      Measure.sum (fun ρ : ↥(heavyBigeoSlopes μ J t₀ ω 0) =>
        Measure.dirac (ω, (ρ : Slope)))
  have hν (F : Set (Config × Slope)) (hF : MeasurableSet F) (ω : Config) :
      ν ω F = ∑' ρ : ↥(heavyBigeoSlopes μ J t₀ ω 0),
        F.indicator (fun _ => (1 : ℝ≥0∞)) (ω, (ρ : Slope)) *
          (heavyEventA μ C J t₀ (H₀ : ℝ) 0).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    dsimp only [ν]
    rw [Measure.smul_apply, Measure.sum_apply _ hF]
    simp only [Measure.dirac_apply' _ hF, smul_eq_mul, mul_comm,
      ENNReal.tsum_mul_left]
    rfl
  obtain ⟨M, hM⟩ := PalmSystemAux.exists_measure_of_ae_evaluations P ν
    (fun F hF => by
      simp_rw [hν F hF]
      exact hF504 P hP hμ hQ hC hJ hc H₀ hH₀ hF)
  refine ⟨M, ?_⟩
  intro F hF
  rw [hM F hF]
  simp_rw [hν F hF]

end AhlbergHoffman.A2.PartF
