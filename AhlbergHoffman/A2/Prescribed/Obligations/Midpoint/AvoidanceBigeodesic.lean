/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCoalescingFamily
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Prescribed.Core.DeletedDistance
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.A2.Statements.OtherEdges
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.Statements.IsShapeNorm
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.CondDistrib
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.Prescribed.Obligations.Midpoint.AvoidanceBigeodesicAux

/-!
# A failure of exact avoidance produces a bigeodesic through the square whose forward suffixes are in `D({u})`
Part III, Section 4.4 (subsec:midpoint: "extract a subsequence through one vertex w ... two-sided simple geodesic through w by diagonal extraction ... forward suffix is a prefix limit").
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.Prescribed

/-- **A failure of exact avoidance produces a bigeodesic through the square whose forward suffixes are in `D({u})`**
(Part III, Section 4.4). Let `u` be a unit vector and `S` a finite set of sites. If for every `j` there are
sites `x, z` with `|x|, |z| ≥ j` and `|ẑ - u| < 1/(j+1)` and a geodesic from `x` to `z` visiting `S`, then at a metric
configuration there is a bigeodesic `γ` with `γ 0 ∈ S` such that, for every `i ≥ 0`, the forward ray from `γ(-i)` is a
subsequential prefix limit of geodesics from `γ(-i)` to terminals `z → {u}`. -/
theorem exists_bigeodesic_of_visits (ω : Config) (hω : IsMetricConfig ω) (u : Plane) (hu : ‖u‖ = 1)
    (S : Finset (ℤ × ℤ))
    (hfail : ∀ j : ℕ, ∃ x z : ℤ × ℤ, (j : ℝ) ≤ ‖toPlane x‖ ∧ (j : ℝ) ≤ ‖toPlane z‖ ∧
      ‖unitDir z - u‖ < 1 / ((j : ℝ) + 1) ∧
      ∃ p : grid.Walk x z, IsGeodesic ω p ∧ ∃ v ∈ S, v ∈ p.support) :
    ∃ γ : ℤ → ℤ × ℤ, IsBigeodesic ω γ ∧ γ 0 ∈ S ∧
      ∀ i : ℕ, (fun k : ℕ => γ ((k : ℤ) - i)) ∈ prefixLimitSet ω (γ (-(i : ℤ))) {u} := by
  -- the extraction needs neither metric uniqueness nor `‖u‖ = 1`
  have _ := hω
  have _ := hu
  exact avoidanceBigeodesic_main ω u S hfail

end AhlbergHoffman.A2.Prescribed
