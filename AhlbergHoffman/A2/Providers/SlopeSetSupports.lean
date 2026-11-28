/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.PartA

/-!
# Proof of `AhlbergHoffman.A2.slopeSet_supports_and_gaps`

From `PartA.isTangent_mem_slopeSet` (tangent functionals), `PartA.extremePoints_supportSet_subset_slopeSet`
(endpoints of `I_p`) and `PartA.exists_corner_of_isGap` (gaps lie in the interiors of corners).
-/

public section

open MeasureTheory

namespace AhlbergHoffman.A2.Providers.SlopeSetSupports

/-- **Tangent functionals and corners.** Under A2, `D` contains every tangent functional and both
endpoints of `I_p` for every `p ∈ ∂B`, and every component `J = (a, b)` of `𝒮 \ D` lies in the
interior of `I_{p_J}` for a corner `p_J ∈ ∂B`. -/
theorem slopeSet_supports_and_gaps (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    (∀ ρ : Plane →L[ℝ] ℝ, IsTangent μ ρ → ρ ∈ slopeSet P) ∧
    (∀ p : Plane, μ.1 p = 1 →
      {s : Plane →L[ℝ] ℝ | IsSupporting μ s ∧ s p = 1}.extremePoints ℝ ⊆ slopeSet P) ∧
    ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b → ∃ p : Plane, μ.1 p = 1 ∧
      {s : Plane →L[ℝ] ℝ | IsSupporting μ s ∧ s p = 1}.Nontrivial ∧
      ∀ r : Plane →L[ℝ] ℝ, IsSupporting μ r → SlopeCCW a r b →
        r ∈ {s : Plane →L[ℝ] ℝ | IsSupporting μ s ∧ s p = 1} \
          {s : Plane →L[ℝ] ℝ | IsSupporting μ s ∧ s p = 1}.extremePoints ℝ :=
  ⟨fun _ hρ => PartA.isTangent_mem_slopeSet P hP μ hμ hρ,
    fun p hp => PartA.extremePoints_supportSet_subset_slopeSet P hP μ hμ p hp,
    fun _ _ hab => PartA.exists_corner_of_isGap P hP μ hμ hab⟩

end AhlbergHoffman.A2.Providers.SlopeSetSupports
