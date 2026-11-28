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
public import AhlbergHoffman.A2.Faces.Obligations.Area.ListSumMonoAux

/-!
# List sums are nonnegative and monotone under sub-lists
Part II, Section 5.1 (lists of at most two ends have sum zero; insertion preserves all lower bounds on the list sum).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **List sums are nonnegative and monotone under sub-lists** (Part II, Section 5.1). On a metric
configuration, for a counterclockwise list `l` of ends of a collection and a sub-list `l₀` of `l`, the list sum of `l₀`
on every unit face is nonnegative and at most that of `l`. -/
theorem listSum_nonneg_and_le_of_sublist (ω : Config) (hω : IsMetricConfig ω) {ι : Type*}
    (H : ι → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ι → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    (l l₀ : List ι) (hl : IsCCWEndList (l.map fun i => H i 0)) (hsub : l₀.Sublist l) (z : ℤ × ℤ) :
    0 ≤ listSum ω (l₀.map fun i => B i 0) (unitFace z) ∧
      listSum ω (l₀.map fun i => B i 0) (unitFace z) ≤
        listSum ω (l.map fun i => B i 0) (unitFace z) := by
  exact listSumMono_main ω hω H B hH hB l l₀ hl hsub z

end AhlbergHoffman.A2.Faces
