/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Main.NoDisjointRaysNoBigeodesic

/-!
# Provider of Theorem 2.2 in measure form

Derived from the almost-sure form (`no_disjoint_rays_no_bigeodesic`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Ordinary.Main

/-- Provider of `AhlbergHoffman.ah_2_2` (Part I, Section 9). -/
theorem ah_2_2 (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (_hμ : IsShapeNorm P μ) (u : Plane) (hu : ‖u‖ = 1)
    (_hdiff : DifferentiableAt ℝ μ.1 u) :
    P {ω | ∃ (x y : ℤ × ℤ) (g h : ℕ → ℤ × ℤ), g ∈ rays ω x ∧ h ∈ rays ω y ∧
          Disjoint (range g) (range h) ∧ u ∈ dir g ∧ u ∈ dir h} = 0 ∧
    P {ω | ∃ g : ℤ → ℤ × ℤ, IsBigeodesic ω g ∧ u ∈ biDir g} = 0 := by
  have h := ae_iff.1 (no_disjoint_rays_no_bigeodesic P hP u hu)
  refine ⟨measure_mono_null ?_ h, measure_mono_null ?_ h⟩
  · intro ω hω hn
    exact hn.1 hω
  · intro ω hω hn
    exact hn.2 hω

end AhlbergHoffman.Ordinary.Main
