/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Main.RealizedEq
public import AhlbergHoffman.Ordinary.Main.UniqueAtSupport
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.Infra.Convex.Circle

/-!
# Provider of Theorem 2.6 with the closed set of all supporting forms

Derived from `realized_eq`, `unique_at_support` and the closedness of the supporting forms.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Ordinary.Main

/-- Provider of `AhlbergHoffman.ah_2_6` (Part I, Sections 7 and 9). -/
theorem ah_2_6 (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∃ C : Set (Plane →L[ℝ] ℝ), C ⊆ {ρ | IsSupporting μ ρ} ∧ IsClosed C ∧
      {ρ | IsTangent μ ρ} ⊆ C ∧ (∀ᵐ ω ∂P, realized μ ω = C) ∧
      ∀ ρ ∈ C, P {ω | ∃ g ∈ rays ω 0, ∃ h ∈ rays ω 0, g ≠ h ∧
        BusemannLinearTo ω g ρ ∧ BusemannLinearTo ω h ρ} = 0 := by
  refine ⟨{ρ | IsSupporting μ ρ}, subset_rfl, Convex.isClosed_setOf_isSupporting μ.2,
    fun ρ hρ => ?_, realized_eq P hP μ hμ, fun ρ hρ => ?_⟩
  · obtain ⟨p, hp1, hp2, hp3, -⟩ := hρ
    exact ⟨p, hp1, hp2, hp3⟩
  · refine measure_mono_null ?_ (ae_iff.1 (unique_at_support P hP μ hμ ρ hρ))
    rintro ω ⟨g, hg, h, hh, hne, hgρ, hhρ⟩ hall
    exact hne (hall g hg h hh hgρ hhρ)

end AhlbergHoffman.Ordinary.Main
