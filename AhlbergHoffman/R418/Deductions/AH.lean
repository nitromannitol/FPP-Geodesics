/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Deductions.Rays
public import AhlbergHoffman.Statements.IsTangent

/-!
# The Ahlberg–Hoffman corollaries

From the theorems of `Deductions.Rays`:

* `Deductions.ah_2_2`: Theorem 2.2 of Ahlberg and Hoffman; an almost-sure statement gives probability zero to the
  complement of its event (`ae_iff`). The differentiability hypothesis at `u` is not needed: the
  smoothness premise holds everywhere (`differentiableAt_shapeNorm`).
* `Deductions.ah_2_4`: Theorem 2.4 of Ahlberg and Hoffman (the cardinality of rays) at the root `0`, with `κ = 𝔠`.
* `Deductions.ah_2_6`: Theorem 2.6 of Ahlberg and Hoffman. `C` is the set of supporting functionals. It is closed
  (`Convex.isClosed_setOf_isSupporting`), contains every tangent functional (a tangent functional is
  supporting by definition), is almost surely the realized set (realization of every support), and the
  two-ray event at each of its points is null (fixed functional).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.R418.Deductions

/-- **Theorem 2.2 of Ahlberg and Hoffman.** -/
theorem ah_2_2 (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (_μ : PlaneNorm) (_hμ : IsShapeNorm P _μ) (u : Plane) (hu : ‖u‖ = 1)
    (_hdiff : DifferentiableAt ℝ _μ.1 u) :
    P {ω | ∃ (x y : ℤ × ℤ) (g h : ℕ → ℤ × ℤ), g ∈ rays ω x ∧ h ∈ rays ω y ∧
          Disjoint (range g) (range h) ∧ u ∈ dir g ∧ u ∈ dir h} = 0 ∧
    P {ω | ∃ g : ℤ → ℤ × ℤ, IsBigeodesic ω g ∧ u ∈ biDir g} = 0 := by
  have h := ae_iff.1 (no_disjoint_rays_no_bigeodesic P hP u hu)
  refine ⟨measure_mono_null ?_ h, measure_mono_null ?_ h⟩
  · intro ω hω hn
    exact hn.1 hω
  · intro ω hω hn
    exact hn.2 hω

/-- **Theorem 2.4 of Ahlberg and Hoffman**: the number of rays from `0` is almost surely constant,
namely `𝔠`. -/
theorem ah_2_4 (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P) :
    ∃ κ : Cardinal, ∀ᵐ ω ∂P, Cardinal.mk (rays ω 0) = κ :=
  ⟨Cardinal.continuum, (card_rays P hP).mono fun _ h => h 0⟩

/-- **Theorem 2.6 of Ahlberg and Hoffman**, with `C` the set of all supporting functionals. -/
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

end AhlbergHoffman.R418.Deductions
