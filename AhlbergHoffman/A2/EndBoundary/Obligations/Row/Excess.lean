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
public import AhlbergHoffman.A2.Statements.OtherEdges
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.ExcessAux

/-!
# The excess of a line at a site
Part IV, Section 6 (eq:excess).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.EndBoundary

/-- **The excess of a line at a site** (Part IV, Section 6, `eq:excess`). For a
bigeodesic `q` with Busemann functions `B⁺, B⁻` of its two arms, the excess
`e_N(y) = T(q_{-N}, y) + T(y, q_N) - T(q_{-N}, q_N)` of the route through `y` is nonnegative, decreasing in `N`, and
converges to `d_q(y) = (B⁺ + B⁻)(y, q_0)`. -/
theorem excess_eq_busemann_sum (ω : Config) (q : ℤ → ℤ × ℤ) (hbi : IsBigeodesic ω q)
    (Bp Bm : ℤ × ℤ → ℤ × ℤ → ℝ) (hBp : IsBusemann ω (fun k : ℕ => q (k : ℤ)) Bp)
    (hBm : IsBusemann ω (fun k : ℕ => q (-(k : ℤ))) Bm) (y : ℤ × ℤ) :
    (∀ N : ℕ, 0 ≤ (passageTime ω (q (-(N : ℤ))) y : ℝ) + passageTime ω y (q (N : ℤ)) -
        passageTime ω (q (-(N : ℤ))) (q (N : ℤ))) ∧
      Antitone (fun N : ℕ => (passageTime ω (q (-(N : ℤ))) y : ℝ) + passageTime ω y (q (N : ℤ)) -
        passageTime ω (q (-(N : ℤ))) (q (N : ℤ))) ∧
      Tendsto (fun N : ℕ => (passageTime ω (q (-(N : ℤ))) y : ℝ) + passageTime ω y (q (N : ℤ)) -
        passageTime ω (q (-(N : ℤ))) (q (N : ℤ))) atTop (𝓝 (Bp y (q 0) + Bm y (q 0))) := by
  have hsplit := fun N : ℕ => excess_aux_eq_fwd_add_bwd ω hbi y N
  refine ⟨fun N => excess_aux_nonneg ω q y N, ?_, ?_⟩
  · refine antitone_nat_of_succ_le fun N => ?_
    rw [hsplit N, hsplit (N + 1)]
    exact add_le_add (excess_aux_fwd_succ_le ω hbi y N) (excess_aux_bwd_succ_le ω hbi y N)
  · have h := (excess_aux_fwd_tendsto ω q y Bp hBp).add (excess_aux_bwd_tendsto ω q y Bm hBm)
    refine h.congr fun N => ?_
    exact (hsplit N).symm

end AhlbergHoffman.A2.EndBoundary
