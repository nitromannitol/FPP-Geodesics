/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Obligations.Differences.Realization
public import AhlbergHoffman.Statements.Realized

/-!
# Provider of the realization of every supporting slope at the origin (Theorem 2.6; Part I, Section 7)
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Ordinary.Main

/-- Provider of `AhlbergHoffman.realized_eq` (Part I, Section 7). -/
theorem realized_eq (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, realized μ ω = {ρ | IsSupporting μ ρ} := by
  filter_upwards [ae_exists_injective_ray_busemannLinearTo P hP.broaderLaw μ hμ] with ω h
  refine Set.Subset.antisymm (fun ρ hρ => hρ.1) fun ρ hρ => ?_
  obtain ⟨g, hg, -, hgρ, -⟩ := h 0 ρ hρ
  exact ⟨hρ, g, hg, hgρ⟩

end AhlbergHoffman.Ordinary.Main
