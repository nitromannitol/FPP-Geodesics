/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Barrier.Probability

/-! # The vanishing error in the central-wedge probability estimate

Canonical-corner exclusion and inner-wedge squeezing contribute separate
vanishing errors. The small exceptional event is fixed before the
endpoint sequence tends to infinity.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartC

theorem expectation_central_prob_bound_of_cover {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (A C D : ℕ → Set Ω) (B : Set Ω)
    (hA : ∀ k, MeasurableSet (A k)) (hC : ∀ k, MeasurableSet (C k))
    (hD : ∀ k, MeasurableSet (D k)) (hB : MeasurableSet B)
    {ε : ℝ≥0∞} (hPB : P B ≤ ε)
    (hcorner : Tendsto (fun k => P (A k \ C k)) atTop (𝓝 0))
    (hcover : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∈ A k → ω ∈ C k → ω ∈ B ∨ ω ∈ D k) :
    ∃ e : ℕ → ℝ≥0∞, Tendsto e atTop (𝓝 0) ∧
      ∀ k, P (A k \ D k) ≤ ε + e k := by
  let F : ℕ → Set Ω := fun k => (A k ∩ C k) \ (B ∪ D k)
  have hFm (k : ℕ) : MeasurableSet (F k) := (hA k |>.inter (hC k)).diff (hB.union (hD k))
  have havoid : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∉ F k := by
    filter_upwards [hcover] with ω hω
    filter_upwards [hω] with k hk hF
    exact hF.2 (hk hF.1.1 hF.1.2)
  have hlim := Barrier.tendsto_measure_zero_of_ae_eventually_not_mem P F hFm havoid
  refine ⟨fun k => P (A k \ C k) + P (F k), ?_, fun k => ?_⟩
  · simpa only [add_zero] using hcorner.add hlim
  · have hsub : A k \ D k ⊆ B ∪ ((A k \ C k) ∪ F k) := by
      rintro ω ⟨ha, hd⟩
      by_cases hb : ω ∈ B
      · exact Or.inl hb
      by_cases hc : ω ∈ C k
      · exact Or.inr (Or.inr ⟨⟨ha, hc⟩, fun h => h.elim hb hd⟩)
      · exact Or.inr (Or.inl ⟨ha, hc⟩)
    calc
      P (A k \ D k) ≤ P (B ∪ ((A k \ C k) ∪ F k)) := measure_mono hsub
      _ ≤ P B + P ((A k \ C k) ∪ F k) := measure_union_le _ _
      _ ≤ P B + (P (A k \ C k) + P (F k)) := add_le_add le_rfl (measure_union_le _ _)
      _ ≤ ε + (P (A k \ C k) + P (F k)) := add_le_add hPB le_rfl

end AhlbergHoffman.A2.PartC
