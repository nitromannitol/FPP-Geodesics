/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Infra.Ergodic.Birkhoff
public import Mathlib.Dynamics.Ergodic.Ergodic

/-!
# Sublinear ergodic sums of a decreasing family

Source: Part I, Section 7 ("Backward Birkhoff for the period shift ... Dominated convergence as m → ∞ gives zero. Both steps use countably many tests.").
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Sublinear ergodic sums of a decreasing family** (Part I, Section 7). Let `θ` be an ergodic map, `D` integrable, and
`V m` a decreasing sequence of measurable functions with `0 ≤ V m ≤ D` tending to `0` pointwise. Then almost surely,
for every `ε > 0` there is `m` with `∑_{i<k} V m (θ^i ω) ≤ ε k` for all large `k`. -/
theorem ae_exists_sum_iterate_le_of_antitone {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {θ : Ω → Ω} (herg : Ergodic θ μ) {D : Ω → ℝ} (hD : Integrable D μ)
    {V : ℕ → Ω → ℝ} (hVm : ∀ m, Measurable (V m)) (hV0 : ∀ m x, 0 ≤ V m x) (hVD : ∀ m x, V m x ≤ D x)
    (_hVanti : ∀ x, Antitone fun m => V m x) (hVlim : ∀ x, Tendsto (fun m => V m x) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ᶠ k : ℕ in atTop, ∑ i ∈ Finset.range k, V m (θ^[i] x) ≤ ε * k := by
  have hbd : ∀ m, ∀ᵐ x ∂μ, ‖V m x‖ ≤ D x := fun m =>
    Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hV0 m x)]; exact hVD m x
  have hVi : ∀ m, Integrable (V m) μ := fun m => hD.mono' (hVm m).aestronglyMeasurable (hbd m)
  have hint : Tendsto (fun m => ∫ x, V m x ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence D (fun m => (hVm m).aestronglyMeasurable)
      hD hbd (Eventually.of_forall hVlim)
  have hae : ∀ᵐ x ∂μ, ∀ m, Tendsto (fun n : ℕ => birkhoffAverage ℝ θ (V m) n x) atTop
      (𝓝 (∫ y, V m y ∂μ)) :=
    ae_all_iff.2 fun m => ae_tendsto_birkhoffAverage_integral_of_ergodic herg (hVi m)
  filter_upwards [hae] with x hx ε hε
  obtain ⟨m, hm⟩ := (hint.eventually (gt_mem_nhds hε)).exists
  refine ⟨m, ?_⟩
  filter_upwards [(hx m).eventually (gt_mem_nhds hm), eventually_gt_atTop 0] with k hk hk0
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk0
  have hk' : (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, V m (θ^[i] x) < ε := by
    simpa [birkhoffAverage, birkhoffSum] using hk
  have := (inv_mul_lt_iff₀ hkpos).1 hk'
  linarith

end AhlbergHoffman.Ordinary
