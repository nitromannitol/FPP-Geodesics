/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Faces.Obligations.Order.CcwLabelingAux

/-!
# Circular order of three ends and an exterior end
Part IV, Section 4 (relabel the three a, b, c in the circular order a, b, c, E).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Circular order of three ends and an exterior end** (Part IV, Section 4). On a metric
configuration let `E, g₀, g₁, g₂` be rays with pairwise distinct ends. Then the three `g_i` can be relabeled `a, b, c`
so that `a, b, c` are in counterclockwise order and `a, b, E` are in counterclockwise order, that is, the four ends are
in the circular order `a, b, c, E`. -/
theorem exists_ccw_labeling_with_exterior (ω : Config) (hω : IsMetricConfig ω) (E : ℕ → ℤ × ℤ)
    (g : Fin 3 → ℕ → ℤ × ℤ) (hE : E ∈ rays ω (E 0)) (hg : ∀ i, g i ∈ rays ω (g i 0))
    (hgg : ∀ i j, i ≠ j → ¬ Coalesce (g i) (g j)) (hEg : ∀ i, ¬ Coalesce E (g i)) :
    ∃ σ : Equiv.Perm (Fin 3), EndsCCW (g (σ 0)) (g (σ 1)) (g (σ 2)) ∧
      EndsCCW (g (σ 0)) (g (σ 1)) E := by
  have htot : ∀ i j : Fin 3, i ≠ j → EndsCCW E (g i) (g j) ∨ EndsCCW E (g j) (g i) := by
    intro i j hij
    exact PartA.endsCCW_or_endsCCW hω hE (hg i) (hg j) (hEg i) (hgg i j hij) (hEg j)
  obtain ⟨σ, h₁, h₂⟩ := ccwLabeling_exists_sorted (fun i j => EndsCCW E (g i) (g j)) htot
    (fun i j h => EndsCCW.not_swap h) (fun i j k h h' => ccwLabeling_trans_cut h h')
  exact ⟨σ, ccwLabeling_endsCCW_of_cut h₁ h₂, h₁.rotate⟩

end AhlbergHoffman.A2.Faces
