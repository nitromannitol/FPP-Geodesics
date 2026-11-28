/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.PartA.FixedSlope.AssemblyAux
public import AhlbergHoffman.A2.PartA.FixedSlope.PrefixAux

/-!
# Fixed-slope uniqueness

The proof has these steps: half-plane setup and the transverse gap, restricted metric and
conditional Birkhoff, good indices and the restricted canonical rays `R_a`, the restricted drift, the order
of restricted rays, equality of boundary increments by measurable witnesses
and recurrence, prefix convergence, final contradiction. The proof is split into helper lemmas along
those steps.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2.PartA

/-- **Fixed-slope uniqueness**: under A2, for a fixed slope `r` with canonical family `G_r`, almost
surely at every root `v`, `G_r(v)` is Busemann-linear to `r` and every ray from `v` Busemann-linear to `r`
equals `G_r(v)`. -/
theorem ae_fixed_slope_unique (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ} (hG : IsCanonicalFamily P G r) :
    ∀ᵐ ω ∂P, ∀ v : ℤ × ℤ, BusemannLinearTo ω (G ω v) r ∧
      ∀ g ∈ rays ω v, BusemannLinearTo ω g r → g = G ω v := by
  exact ae_fixed_slope_unique_of_prefix_convergence fixed_prefix_convergence_of_boundary_eq P hP hG

end AhlbergHoffman.A2.PartA
