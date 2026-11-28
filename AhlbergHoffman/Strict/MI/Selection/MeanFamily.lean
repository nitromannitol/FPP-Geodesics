/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Selection.LengthMean

/-! # Uniform mean-length bounds for a clipped selected family -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.MI

theorem mean_length_algebra {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    r * a + b ≤ (a + b + 1) * (r + 1) := by
  nlinarith only [ha, hr, mul_nonneg hb hr]

/-- The selected family has uniformly linear mean length, with the same clipping and cheap-path
constants retained for the length-tail and lifting arguments. No atomlessness is used. -/
theorem exists_selected_geodesic_mean {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (hF : Integrable (fun t : ℝ≥0 => (t : ℝ)) F)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞)) :
    ∃ ε c C Cℓ : ℝ, 0 < ε ∧ 0 < c ∧ 0 < C ∧ 0 < Cℓ ∧
      ∃ M₀ : ℝ≥0, 1 ≤ M₀ ∧
        ∃ γ : (M : ClippingLevel M₀) → (z : ℤ × ℤ) → Config → grid.Walk 0 z,
          (∀ (M : ClippingLevel M₀) (z : ℤ × ℤ),
            (∀ path : grid.Walk 0 z, MeasurableSet {ω | γ M z ω = path}) ∧
            ∀ᵐ ω ∂P, IsSelectedGeodesic ω M.val (γ M z ω)) ∧
          (∀ (M : ClippingLevel M₀) (z : ℤ × ℤ),
            ∫⁻ ω, ((γ M z ω).length : ℝ≥0∞) ∂P ≤
              ENNReal.ofReal (Cℓ * (latticeL1 z + 1))) ∧
          ∀ (V : Finset (ℤ × ℤ)) (m : ℕ), 1 ≤ m → ∀ M : ClippingLevel M₀,
            P {ω | ∃ x ∈ V, ∃ y : ℤ × ℤ, ∃ path : grid.Walk x y,
              path.IsPath ∧ m ≤ path.length ∧ clippedWalkCost ω M.val path ≤ ε * path.length} ≤
              ENNReal.ofReal (C * V.card * Real.exp (-c * m)) := by
  obtain ⟨ε, c, C, hε, hc, hC, M₀, hM₀, hcheap⟩ := measure_longPaths_cheap_le F hAtom
  have hMpos (M : ClippingLevel M₀) : 0 < M.val :=
    (show (0 : ℝ≥0∞) < M₀ by exact_mod_cast (zero_lt_one.trans_le hM₀)).trans_le M.property
  choose γ hγm hγsel using fun (M : ClippingLevel M₀) (z : ℤ × ℤ) =>
    exists_measurable_selected_geodesic hPF hAtom (hMpos M) 0 z
  let a : ℝ := meanWeight F / ε
  let b : ℝ := C / (1 - Real.exp (-c))
  have ha : 0 ≤ a := div_nonneg (integral_nonneg fun t => NNReal.coe_nonneg t) hε.le
  have hb : 0 ≤ b := div_nonneg hC.le
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))).le
  have hCℓ : 0 < a + b + 1 := by linarith only [ha, hb]
  refine ⟨ε, c, C, a + b + 1, hε, hc, hC, hCℓ, M₀, hM₀, γ,
    fun M z => ⟨hγm M z, hγsel M z⟩, ?_, ?_⟩
  · intro M z
    obtain ⟨path, _, hlen⟩ := exists_coordinate_path z
    have hbound : ∀ m : ℕ, 1 ≤ m → P (cheapPathEvent M.val ε m) ≤
        ENNReal.ofReal (C * Real.exp (-c * m)) := by
      intro m hm
      simpa only [cheapPathEvent, clippedWalkCost, Finset.mem_singleton, exists_eq_left,
        Finset.card_singleton, Nat.cast_one, mul_one] using hcheap P hPF {0} m hm M.val M.property
    have h := lintegral_selected_length_le hPF hF hε hC.le hc hbound (hγsel M z) path
    rw [hlen] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hr : 0 ≤ latticeL1 z := by unfold latticeL1 planeL1; positivity
    simpa only [a, b, mul_div_assoc] using mean_length_algebra ha hb hr
  · intro V m hm M
    exact hcheap P hPF V m hm M.val M.property

end AhlbergHoffman.Strict.MI
