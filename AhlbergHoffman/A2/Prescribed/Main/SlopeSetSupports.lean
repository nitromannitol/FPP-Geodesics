/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Main.Slopes
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.TangentExtreme
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.FaceExtreme
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.GapCorner

/-!
# Proof of `AhlbergHoffman.A2.slopeSet_supports_and_gaps`

The statement is the same as that of `AhlbergHoffman/A2/Surface/Main/SlopeSetSupports.lean`. The proof assembles the lemmas of this development.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.Prescribed.Main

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
  by
  have hD := Prescribed.slopeSet_eq_extremeSlopes P hP μ hμ
  rw [hD]
  refine ⟨fun ρ hρ => Prescribed.mem_extremeSlopes_of_isTangent μ ρ hρ,
    fun p hp => Prescribed.extremePoints_supportSet_subset μ p hp, fun a b hab => ?_⟩
  exact Prescribed.gap_extremeSlopes_supportSet μ a b hab

end AhlbergHoffman.A2.Prescribed.Main
