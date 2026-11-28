/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Selection.LengthMean
public import AhlbergHoffman.Strict.MI.Shape.Radial

/-! # Almost-sure eventual length bounds -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.MI

/-- The cost of the selected unclipped minimizer is the passage time. -/
theorem selected_top_cost_eq_passageTime {ω : Config} {u v : ℤ × ℤ}
    {path : grid.Walk u v} (hpath : IsSelectedGeodesic ω ⊤ path) :
    clippedWalkCost ω ⊤ path = (passageTime ω u v : ℝ) := by
  rw [clippedWalkCost_top]
  have : Nonempty (grid.Walk u v) := ⟨path⟩
  have hmin : walkCost ω path ≤ passageTime ω u v := by
    apply le_ciInf
    intro other
    exact NNReal.coe_le_coe.mp (by simpa only [clippedWalkCost_top] using hpath.2.1 other)
  exact congrArg NNReal.toReal
    (le_antisymm hmin (AhlbergHoffman.Shape.passageTime_le_walkCost ω path))

/-- Exponential cheap-path tails give almost-sure exclusion at all large thresholds. -/
theorem ae_eventually_not_cheapPath {P : Measure Config} {M : ℝ≥0∞} {ε C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c)
    (hbound : ∀ m : ℕ, 1 ≤ m → P (cheapPathEvent M ε m) ≤
      ENNReal.ofReal (C * Real.exp (-c * m))) :
    ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop, ω ∉ cheapPathEvent M ε m := by
  have hsum : (∑' k : ℕ, P (cheapPathEvent M ε (k + 1))) ≠ ∞ := by
    rw [← lintegral_cheapLength M ε]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_cheapLength_le hC hc hbound)
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hω
  refine eventually_atTop.mpr ⟨m₀ + 1, fun m hm => ?_⟩
  have h := hm₀ (m - 1) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h

/-- A nonzero lattice direction has a strictly positive shape-norm value. -/
theorem shapeNorm_pos (μ : PlaneNorm) {z : ℤ × ℤ} (hz : z ≠ 0) : 0 < μ.1 (toPlane z) := by
  have hne : μ.1 (toPlane z) ≠ 0 := fun h => AhlbergHoffman.Shape.toPlane_ne_zero hz (μ.2 _ h)
  exact lt_of_le_of_ne (apply_nonneg μ.1 _) hne.symm

/-- The source's exact coefficient `2 μ(z)/ε` for each fixed direction. -/
theorem ae_eventually_selected_length_le {P : Measure Config} {μ : PlaneNorm}
    (hμ : IsShapeNorm P μ) {ε C c : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) (hc : 0 < c)
    (hbound : ∀ m : ℕ, 1 ≤ m → P (cheapPathEvent ⊤ ε m) ≤
      ENNReal.ofReal (C * Real.exp (-c * m)))
    {γ : (z : ℤ × ℤ) → Config → grid.Walk 0 z}
    (hγ : ∀ z : ℤ × ℤ, ∀ᵐ ω ∂P, IsSelectedGeodesic ω ⊤ (γ z ω))
    {z : ℤ × ℤ} (hz : z ≠ 0) :
    ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop,
      ((γ (N • z) ω).length : ℝ) ≤ (2 * μ.1 (toPlane z) / ε) * N := by
  have hpos := shapeNorm_pos μ hz
  have hcoef : 0 < 2 * μ.1 (toPlane z) / ε := div_pos (by positivity) hε
  have hsel := ae_all_iff.mpr hγ
  filter_upwards [hsel, ae_tendsto_radial hμ z, ae_eventually_not_cheapPath hC hc hbound]
    with ω hω hrad hcheap
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hcheap
  have hT : ∀ᶠ N : ℕ in atTop, (passageTime ω 0 (N • z) : ℝ) / N <
      2 * μ.1 (toPlane z) := hrad.eventually (gt_mem_nhds (by linarith only [hpos]))
  have hN : ∀ᶠ N : ℕ in atTop, (m₀ : ℝ) ≤ (2 * μ.1 (toPlane z) / ε) * N := by
    have htop := Tendsto.atTop_mul_const hcoef tendsto_natCast_atTop_atTop
    simpa only [mul_comm] using htop.eventually_ge_atTop (m₀ : ℝ)
  filter_upwards [hT, hN, eventually_ge_atTop 1] with N hTN hNN hN1
  by_cases hlen : m₀ ≤ (γ (N • z) ω).length
  · have hcost : ε * (γ (N • z) ω).length < clippedWalkCost ω ⊤ (γ (N • z) ω) := by
      by_contra h
      exact hm₀ m₀ le_rfl ⟨N • z, γ (N • z) ω, (hω _).1, hlen, not_lt.mp h⟩
    rw [selected_top_cost_eq_passageTime (hω _)] at hcost
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    have hTle : (passageTime ω 0 (N • z) : ℝ) ≤ 2 * μ.1 (toPlane z) * N :=
      ((div_lt_iff₀ hN0).mp hTN).le
    calc
      ((γ (N • z) ω).length : ℝ) ≤ (passageTime ω 0 (N • z) : ℝ) / ε := by
        rw [le_div_iff₀ hε, mul_comm]
        exact hcost.le
      _ ≤ (2 * μ.1 (toPlane z) * N) / ε := div_le_div_of_nonneg_right hTle hε.le
      _ = _ := by ring
  · have hl : ((γ (N • z) ω).length : ℝ) ≤ m₀ := by exact_mod_cast (not_le.mp hlen).le
    exact hl.trans hNN

end AhlbergHoffman.Strict.MI
