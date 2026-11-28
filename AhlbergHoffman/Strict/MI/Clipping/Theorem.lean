/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Clipping.Mean

/-! # The clipping lift with its uniform moment rate -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.MI

theorem one_le_latticeL1 {z : ℤ × ℤ} (hz : z ≠ 0) : 1 ≤ latticeL1 z := by
  change 1 ≤ |(z.1 : ℝ)| + |(z.2 : ℝ)|
  by_cases h : z.1 = 0
  · have h2 : z.2 ≠ 0 := fun h2 => hz (Prod.ext h h2)
    have h2r : (1 : ℝ) ≤ |(z.2 : ℝ)| := by exact_mod_cast Int.one_le_abs h2
    exact h2r.trans (le_add_of_nonneg_left (abs_nonneg _))
  · have h1r : (1 : ℝ) ≤ |(z.1 : ℝ)| := by exact_mod_cast Int.one_le_abs h
    exact h1r.trans (le_add_of_nonneg_right (abs_nonneg _))

/-- **Lifting a clipped geodesic**, with atoms allowed: one constant controls both expected excess and
the mean deficit, uniformly over all finite clipping levels above `M₀` and all nonzero displacements. -/
theorem exists_clipping_lift {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    {p : ℝ} (hp : 1 < p) (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞)) :
    ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℝ≥0, 1 ≤ M₀ ∧
      ∀ M : ℝ≥0, M₀ ≤ M → ∀ z : ℤ × ℤ, z ≠ 0 →
        ∃ γ : Config → grid.Walk 0 z,
          (∀ path, MeasurableSet {ω | γ ω = path}) ∧
          (∀ᵐ ω ∂P, IsSelectedGeodesic ω M (γ ω)) ∧
          (∀ᵐ ω ∂P, passageTime (clipConfig M ω) 0 z ≤ passageTime ω 0 z ∧
            (passageTime ω 0 z : ℝ) ≤ (passageTime (clipConfig M ω) 0 z : ℝ) +
              excessCost M ω (γ ω)) ∧
          Integrable (fun ω => (excessCost M ω (γ ω) : ℝ)) P ∧
          (∫⁻ ω, (excessCost M ω (γ ω) : ℝ≥0∞) ∂P ≤
            (∫⁻ t : ℝ≥0, ((t - M : ℝ≥0) : ℝ≥0∞) ∂F) *
              ∫⁻ ω, ((γ ω).length : ℝ≥0∞) ∂P) ∧
          (∫ ω, (excessCost M ω (γ ω) : ℝ) ∂P) ≤ C * latticeL1 z * (M : ℝ) ^ (1 - p) ∧
          0 ≤ meanPassageTime P z - meanClippedPassageTime P M z ∧
          meanPassageTime P z - meanClippedPassageTime P M z ≤
            C * latticeL1 z * (M : ℝ) ^ (1 - p) := by
  obtain ⟨ε, c, Ccheap, Cℓ, hε, hc, hCcheap, hCℓ, M₀, hM₀, γ, hsel, hlen, hcheap⟩ :=
    exists_selected_geodesic_mean hPF (integrable_weight_of_moment hp hMoment) hAtom
  let K := ∫ t : ℝ≥0, (t : ℝ) ^ p ∂F
  have hK : 0 ≤ K := integral_nonneg fun t => Real.rpow_nonneg t.coe_nonneg p
  have hC : 0 < 2 * K * Cℓ + 1 := by positivity
  refine ⟨2 * K * Cℓ + 1, hC, M₀, hM₀, fun M hM z hz => ?_⟩
  let level : ClippingLevel M₀ := ⟨M, ENNReal.coe_le_coe.mpr hM⟩
  have hbound : ∀ m : ℕ, 1 ≤ m → P (cheapPathEvent M ε m) ≤
      ENNReal.ofReal (Ccheap * Real.exp (-c * m)) := by
    intro m hm
    simpa only [cheapPathEvent, clippedWalkCost, Finset.mem_singleton, exists_eq_left,
      Finset.card_singleton, Nat.cast_one, mul_one] using hcheap {0} m hm level
  have hcoerc := ae_eventually_not_cheapPath hCcheap.le hc hbound
  have hR := one_le_latticeL1 hz
  have hr0 : 0 ≤ latticeL1 z := (by norm_num : (0 : ℝ) ≤ 1).trans hR
  have hMpos : 0 < M := (zero_lt_one.trans_le hM₀).trans_le hM
  obtain ⟨hi, hEZ, hnonneg, hmean⟩ := clipping_mean_bounds hPF hp hMoment hMpos hε hcoerc
    (hsel level z).1 (hsel level z).2 (mul_nonneg hCℓ.le (by linarith only [hR])) (hlen level z)
  have halg : K * (M : ℝ) ^ (1 - p) * (Cℓ * (latticeL1 z + 1)) ≤
      (2 * K * Cℓ + 1) * latticeL1 z * (M : ℝ) ^ (1 - p) := by
    have hpow := Real.rpow_nonneg M.coe_nonneg (1 - p)
    have hab : latticeL1 z + 1 ≤ 2 * latticeL1 z := by linarith only [hR]
    calc
      _ = K * Cℓ * (M : ℝ) ^ (1 - p) * (latticeL1 z + 1) := by ring
      _ ≤ K * Cℓ * (M : ℝ) ^ (1 - p) * (2 * latticeL1 z) :=
        mul_le_mul_of_nonneg_left hab (by positivity)
      _ ≤ _ := by nlinarith only [mul_nonneg hr0 hpow]
  exact ⟨γ level z, (hsel level z).1, (hsel level z).2,
    ((hsel level z).2.mono fun ω hω => passageTime_clipping_lift hω), hi,
    lintegral_excessCost_le hPF hε hcoerc (hsel level z).2,
    hEZ.trans halg, hnonneg, hmean.trans halg⟩

end AhlbergHoffman.Strict.MI
