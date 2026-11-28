/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Prescribed.Obligations.Exclusion.Smooth
public import AhlbergHoffman.A2.Prescribed.Obligations.Exclusion.Corner
public import AhlbergHoffman.A2.Prescribed.Obligations.AllRays.LinearExtreme
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.BusemannLinearUnique
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.TangentClosure
public import AhlbergHoffman.A2.Prescribed.Obligations.AllRays.SlopeSetEqAux

/-!
# The slope set is the set of extreme points of the dual ball
Part III, Sections 5.1 and 5.2 (D = E_*).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **The slope set is the set of extreme points of the dual ball** (Part III, Sections 5.1 and 5.2). -/
theorem slopeSet_eq_extremeSlopes (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    slopeSet P = extremeSlopes μ := by
  ext r
  constructor
  · exact slopeSetEq_mem_extremeSlopes P hP μ hμ
  · intro hr
    rcases (mem_extremeSlopes_iff μ r).1 hr with hT | ⟨u, hu, hru⟩
    · obtain ⟨u, hu, hsupp⟩ := slopeSetEq_tangent_direction μ hT
      obtain ⟨G, hG, -⟩ := exclusion_smooth P hP μ hμ {u} isCompact_singleton
        (singleton_nonempty u) r (by
          intro u' hu'
          rw [mem_singleton_iff] at hu'
          subst hu'
          exact ⟨hu, hsupp⟩)
      exact ⟨G, hG⟩
    · obtain ⟨r₁, r₂, G₁, G₂, -, hext, hG₁, hG₂, -⟩ := exclusion_corner P hP μ hμ u hu
      rw [hext] at hru
      rcases hru with rfl | rfl
      · exact ⟨G₁, hG₁⟩
      · exact ⟨G₂, hG₂⟩

end AhlbergHoffman.A2.Prescribed
