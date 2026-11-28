/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Obligations.Area.CcwDominatingAuxMerge

/-!
# Counterclockwise lists dominated by one list
Part II, Sections 5.1 and 5.2 (insertion preserves all lower bounds on the list sum; union of finite lists).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Counterclockwise lists dominated by one list** (Part II, Sections 5.1 and 5.2). On a
metric configuration, for finitely many counterclockwise lists of distinct ends of a collection there is one
counterclockwise list whose list sum is nonnegative and at least that of each given list, on every unit face
simultaneously. -/
theorem exists_isCCWEndList_dominating (ω : Config) (hω : IsMetricConfig ω) {ι : Type*}
    (H : ι → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ι → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    (Ls : Set (List ι)) (hfin : Ls.Finite)
    (hLs : ∀ l ∈ Ls, IsCCWEndList (l.map fun i => H i 0)) :
    ∃ l : List ι, IsCCWEndList (l.map fun i => H i 0) ∧
      (∀ z : ℤ × ℤ, 0 ≤ listSum ω (l.map fun i => B i 0) (unitFace z)) ∧
      ∀ l' ∈ Ls, ∀ z : ℤ × ℤ,
        listSum ω (l'.map fun i => B i 0) (unitFace z) ≤
          listSum ω (l.map fun i => B i 0) (unitFace z) := by
  exact ccwDom_exists_dominating ω hω H B hH hB Ls hfin hLs

end AhlbergHoffman.A2.Faces
