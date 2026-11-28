/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.PartA

/-!
# Proof of `AhlbergHoffman.A2.fixed_direction_coalescence`

Theorem 2.2 of Ahlberg and Hoffman under A2. The three conclusions are
`PartA.mem_slopeSet_of_unique_support`, `PartA.ae_coalesce_of_mem_dir` and
`PartA.ae_no_disjoint_no_bigeodesic`.
-/

public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.Providers.FixedDirection

/-- **Theorem 2.2 of Ahlberg and Hoffman under A2.** Under A2, let `u` be a unit
vector such that `u/μ(u)` has a unique supporting functional `r_u`. Then `r_u ∈ D`; for the
canonical family `G_{r_u}`, almost surely every ray accumulating at `u` coalesces with it; and
almost surely no two disjoint rays accumulate at `u` and no bigeodesic has an arm accumulating at
`u`. -/
theorem fixed_direction_coalescence (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (u : Plane) (hu : ‖u‖ = 1)
    (ru : Plane →L[ℝ] ℝ)
    (hru : {r : Plane →L[ℝ] ℝ | IsSupporting μ r ∧ r ((μ.1 u)⁻¹ • u) = 1} = {ru}) :
    ru ∈ slopeSet P ∧
      (∀ G : Config → ℤ × ℤ → ℕ → ℤ × ℤ, IsCanonicalFamily P G ru →
        ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, u ∈ dir g → Coalesce g (G ω x)) ∧
      ∀ᵐ ω ∂P, (¬ ∃ (x y : ℤ × ℤ) (g h : ℕ → ℤ × ℤ), g ∈ rays ω x ∧ h ∈ rays ω y ∧
          Disjoint (range g) (range h) ∧ u ∈ dir g ∧ u ∈ dir h) ∧
        ¬ ∃ g : ℤ → ℤ × ℤ, IsBigeodesic ω g ∧ u ∈ biDir g :=
  ⟨PartA.mem_slopeSet_of_unique_support P hP μ hμ u hu ru hru,
    fun G hG => PartA.ae_coalesce_of_mem_dir P hP μ hμ u hu ru hru G hG,
    PartA.ae_no_disjoint_no_bigeodesic P hP μ hμ u hu ru hru⟩

end AhlbergHoffman.A2.Providers.FixedDirection
