/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.PrescribedDirection

/-!
# Provider of Theorem 2.2 in almost-sure form (Part I, Section 9)
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Ordinary.Main

/-- Provider of `AhlbergHoffman.no_disjoint_rays_no_bigeodesic` (Part I, Section 9). -/
theorem no_disjoint_rays_no_bigeodesic (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA1 P) (u : Plane) (hu : ‖u‖ = 1) :
    ∀ᵐ ω ∂P,
      (¬ ∃ (x y : ℤ × ℤ) (g h : ℕ → ℤ × ℤ), g ∈ rays ω x ∧ h ∈ rays ω y ∧
          Disjoint (range g) (range h) ∧ u ∈ dir g ∧ u ∈ dir h) ∧
      (¬ ∃ g : ℤ → ℤ × ℤ, IsBigeodesic ω g ∧ u ∈ biDir g) :=
  ae_no_disjoint_rays_no_bigeodesic_of_mem_dir P hP u hu

end AhlbergHoffman.Ordinary.Main
