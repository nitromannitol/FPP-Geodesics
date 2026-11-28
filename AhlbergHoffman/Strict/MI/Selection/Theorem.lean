/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Selection.LengthTail
public import AhlbergHoffman.Strict.MI.Selection.MeanFamily

/-! # The full metric length interface -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.MI

/-- MI(4) with atoms: all source length and clipping-uniform cheap-path conclusions. -/
theorem miLength_of_iid {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    {p : ℝ} (hp : 1 < p) (hp₂ : p ≤ 2) (hMoment : ∫⁻ u, (u : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) : MILength P F μ p := by
  obtain ⟨ε, c, C, Cℓ, hε, hc, hC, hCℓ, M₀, hM₀, γ, hsel, hmean, hcheap⟩ :=
    exists_selected_geodesic_mean hPF (integrable_weight_of_moment hp hMoment) hAtom
  have hbound : ∀ m : ℕ, 1 ≤ m → P (cheapPathEvent ⊤ ε m) ≤
      ENNReal.ofReal (C * Real.exp (-c * m)) := by
    intro m hm
    simpa only [cheapPathEvent, clippedWalkCost, Finset.mem_singleton, exists_eq_left,
      Finset.card_singleton, Nat.cast_one, mul_one] using
      hcheap {0} m hm (⟨⊤, le_top⟩ : ClippingLevel M₀)
  have hselTop : ∀ z : ℤ × ℤ, ∀ᵐ ω ∂P, IsSelectedGeodesic ω ⊤ (γ ⟨⊤, le_top⟩ z ω) :=
    fun z => (hsel ⟨⊤, le_top⟩ z).2
  obtain ⟨Clen, hClen, htail⟩ := exists_selected_length_tail_constants hPF hp hp₂ hMoment
    hε hC hbound hselTop
  refine ⟨ε, c, C, Cℓ, c, Clen, hε, hc, hC, hCℓ, hc, hClen, M₀, hM₀, γ,
    hsel, hmean, htail, ?_, hcheap⟩
  intro z hz
  exact ae_eventually_selected_length_le hμ hε hC.le hc hbound hselTop hz

end AhlbergHoffman.Strict.MI
