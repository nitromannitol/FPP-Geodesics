/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.PrescribedFamily

/-!
# Provider of uniqueness of the ray of a fixed supporting slope (Theorem 2.6; Part I, Section 9)

The prescribed family of rays of slope `ρ` (A1-FAMILY) contains every ray of slope `ρ` from every root.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Ordinary.Main

/-- Provider of `AhlbergHoffman.unique_at_support` (Part I, Section 9). -/
theorem unique_at_support (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (ρ : Plane →L[ℝ] ℝ) (hρ : IsSupporting μ ρ) :
    ∀ᵐ ω ∂P, ∀ g ∈ rays ω 0, ∀ h ∈ rays ω 0,
      BusemannLinearTo ω g ρ → BusemannLinearTo ω h ρ → g = h := by
  filter_upwards [ae_prescribed_coalescing_family P hP μ hμ ρ hρ] with ω hω g hg h hh hgρ hhρ
  obtain ⟨G, -, hG, -⟩ := hω
  exact (hG 0 g hg hgρ).trans (hG 0 h hh hhρ).symm

end AhlbergHoffman.Ordinary.Main
