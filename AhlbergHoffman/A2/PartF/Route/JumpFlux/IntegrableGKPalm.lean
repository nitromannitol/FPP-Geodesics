/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Function.SimpleFunc
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The Palm integral formula for nonnegative Borel functions

The standard machine. If a measure `Q₀`
satisfies `Q₀(F) = 𝔼[∑_{ρ ∈ H(ω)} 1_F(ω, ρ) a(ω)]` for every Borel `F`, and the expectations on the right
are almost everywhere measurable, then `∫ f dQ₀ = 𝔼[∑_{ρ ∈ H(ω)} f(ω, ρ) a(ω)]` for every Borel
`f ≥ 0`, with an almost everywhere measurable integrand (indicators of Borel sets, additivity,
monotone convergence).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace AhlbergHoffman.A2.PartF

namespace JumpFluxAux

/-- Monotone convergence for `[0, ∞]`-valued sums. -/
theorem tsum_iSup_of_monotone {β : Type*} {f : ℕ → β → ℝ≥0∞} (hf : ∀ b, Monotone fun n => f n b) :
    ∑' b, ⨆ n, f n b = ⨆ n, ∑' b, f n b := by
  rw [ENNReal.tsum_eq_iSup_sum]
  simp_rw [ENNReal.tsum_eq_iSup_sum]
  have h : ∀ s : Finset β, ∑ b ∈ s, ⨆ n, f n b = ⨆ n, ∑ b ∈ s, f n b := fun s =>
    ENNReal.finsetSum_iSup_of_monotone (fun b => hf b)
  simp_rw [h]
  exact iSup_comm

/-- The Palm integral formula for nonnegative Borel functions. -/
theorem palm_lintegral_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {P : Measure α}
    {Q₀ : Measure (α × β)} (H : α → Set β) (a : α → ℝ≥0∞)
    (hQ₀ : ∀ F : Set (α × β), MeasurableSet F →
      Q₀ F = ∫⁻ ω, ∑' ρ : ↥(H ω), F.indicator (fun _ => (1 : ℝ≥0∞)) (ω, (ρ : β)) * a ω ∂P)
    (hAEM : ∀ F : Set (α × β), MeasurableSet F →
      AEMeasurable (fun ω => ∑' ρ : ↥(H ω), F.indicator (fun _ => (1 : ℝ≥0∞)) (ω, (ρ : β)) * a ω) P)
    (f : α × β → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f z ∂Q₀ = ∫⁻ ω, ∑' ρ : ↥(H ω), f (ω, (ρ : β)) * a ω ∂P ∧
      AEMeasurable (fun ω => ∑' ρ : ↥(H ω), f (ω, (ρ : β)) * a ω) P := by
  refine Measurable.ennreal_induction (motive := fun f => ∫⁻ z, f z ∂Q₀ =
      ∫⁻ ω, ∑' ρ : ↥(H ω), f (ω, (ρ : β)) * a ω ∂P ∧
        AEMeasurable (fun ω => ∑' ρ : ↥(H ω), f (ω, (ρ : β)) * a ω) P) ?_ ?_ ?_ hf
  · intro c F hF
    have h1 : ∀ ω, ∑' ρ : ↥(H ω), F.indicator (fun _ => c) (ω, (ρ : β)) * a ω =
        c * ∑' ρ : ↥(H ω), F.indicator (fun _ => (1 : ℝ≥0∞)) (ω, (ρ : β)) * a ω := by
      intro ω
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun ρ => ?_
      by_cases h : (ω, (ρ : β)) ∈ F
      · simp [Set.indicator_of_mem h]
      · simp [Set.indicator_of_notMem h]
    simp_rw [h1]
    refine ⟨?_, (hAEM F hF).const_mul c⟩
    rw [lintegral_indicator_const hF, lintegral_const_mul'' c (hAEM F hF), hQ₀ F hF]
  · intro f g _ hf hg ⟨h1, h2⟩ ⟨h3, h4⟩
    have h5 : ∀ ω, ∑' ρ : ↥(H ω), (f + g) (ω, (ρ : β)) * a ω =
        ∑' ρ : ↥(H ω), f (ω, (ρ : β)) * a ω + ∑' ρ : ↥(H ω), g (ω, (ρ : β)) * a ω := by
      intro ω
      rw [← ENNReal.tsum_add]
      exact tsum_congr fun ρ => by simp [add_mul]
    simp_rw [h5]
    refine ⟨?_, h2.add h4⟩
    change ∫⁻ z, (f z + g z) ∂Q₀ = _
    rw [lintegral_add_left hf, lintegral_add_left' h2, h1, h3]
  · intro f hfm hmono ih
    have h5 : ∀ ω, ∑' ρ : ↥(H ω), (⨆ n, f n (ω, (ρ : β))) * a ω =
        ⨆ n, ∑' ρ : ↥(H ω), f n (ω, (ρ : β)) * a ω := by
      intro ω
      simp_rw [ENNReal.iSup_mul]
      exact tsum_iSup_of_monotone (fun ρ n m hnm => mul_le_mul_left (hmono hnm _) _)
    simp_rw [h5]
    refine ⟨?_, AEMeasurable.iSup fun n => (ih n).2⟩
    rw [lintegral_iSup hfm hmono, lintegral_iSup' (fun n => (ih n).2)
      (ae_of_all _ fun ω n m hnm => ?_)]
    · exact iSup_congr fun n => (ih n).1
    · exact ENNReal.tsum_le_tsum fun ρ => mul_le_mul_left (hmono hnm _) _

end JumpFluxAux

end AhlbergHoffman.A2.PartF
