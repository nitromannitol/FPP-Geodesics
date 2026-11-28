/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Strip
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Prescribed.Core.Staircase
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.Infra.Planar.Line
public import AhlbergHoffman.Infra.Planar.Lattice
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.DensityAux

/-!
# Density of a covariant set of sites
Part II, Section 2 and (2.2) (the maximal distance from K_{AN} to a covariant set of positive probability is o(N)).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Density of a covariant set of sites** (Part II, Section 2 and (2.2)). For a measurable set `A` of configurations of
positive probability (the covariant set of sites is `G(ω) = {v : θ_v ω ∈ A}`), almost surely, for every `K` and `ε > 0`
and all large `N`, every `x` with `|x|_∞ ≤ K N` has a site `v ∈ G(ω)` with `|v - x|_∞ ≤ ε N`. -/
theorem ae_exists_mem_near_of_measure_pos (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {A : Set Config} (hA : MeasurableSet A) (hpos : 0 < P A) :
    ∀ᵐ ω ∂P, ∀ (K : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ x : ℤ × ℤ,
      max |(x.1 : ℝ)| |(x.2 : ℝ)| ≤ K * N →
        ∃ v : ℤ × ℤ, latticeShift v ω ∈ A ∧ max |(v.1 : ℝ) - x.1| |(v.2 : ℝ) - x.2| ≤ ε * N := by
  have hgood : ∀ K j : ℕ, ∀ᵐ ω ∂P, ∀ᶠ x : ℤ × ℤ in cofinite, ∃ v : ℤ × ℤ,
      latticeShift v ω ∈ A ∧
      (Shape.supNorm (v - x) : ℝ) ≤ (1 / ((j : ℝ) + 1) / ((K : ℝ) + 1)) * Shape.supNorm x :=
    fun K j => A2.PartB.Late.ae_exists_good_near hP.ergodic hA hpos (by positivity)
  have hone := A2.PartB.Late.ae_exists_good_near hP.ergodic hA hpos one_pos
  filter_upwards [ae_all_iff.mpr fun K => ae_all_iff.mpr (hgood K), hone] with ω hω h1 K ε hε
  obtain ⟨x₀, v₀, hv₀, -⟩ := h1.exists
  exact densityAux_eventually_near {v | latticeShift v ω ∈ A} v₀ hv₀ hω K ε hε

end AhlbergHoffman.A2.Prescribed
