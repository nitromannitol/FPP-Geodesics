/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Obligations.Differences.RaysLinear
public import AhlbergHoffman.Ordinary.Obligations.Inputs.InjectiveRays

/-!
# Provider of linearity of the Busemann function of every ray (Theorem 2.5; Part I, Section 7)

Rays are injective almost surely under A1, and A1 is a case of the broader law.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Ordinary.Main

/-- Provider of `AhlbergHoffman.all_rays_linear` (Part I, Section 7). -/
theorem all_rays_linear (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ g ∈ rays ω 0, ∃ ρ, IsSupporting μ ρ ∧ BusemannLinearTo ω g ρ ∧
      dir g ⊆ contactArc μ ρ := by
  filter_upwards [ae_busemannLinearTo_of_injective_ray P hP.broaderLaw μ hμ,
    ae_injective_of_isRay_of_isBigeodesic P hP] with ω hlin hinj g hg
  exact hlin 0 g hg (hinj.1 g hg.2)

end AhlbergHoffman.Ordinary.Main
