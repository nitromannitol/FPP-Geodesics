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
public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.Excess
public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.EscapeHitAux

/-!
# Small excess forces a hit of the block
Part IV, (6.2) and Section 6 (eq:transverse-escape, steps: avoidance interval and legs hit it; fix the leg and a hit w; cancellation gives T(y_i, w) = B_{q^sigma}(y_i, w)).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.EndBoundary

/-- **Small excess forces a hit of the block** (Part IV, (6.2) and Section 6). On a metric
configuration let `q` be an injective bigeodesic with Busemann functions `B⁺, B⁻` of its arms and a block bound `K` on
the interval `q[a, b]`, `0 < a ≤ b`, of the positive arm. If `d_q(y) = (B⁺ + B⁻)(y, q_0) < K`, then there are a site `w`
of the interval and a sign `σ` with `T(y, w) = B_{q^σ}(y, w)`. -/
theorem exists_blockHit_of_small_excess (ω : Config) (hω : IsMetricConfig ω) (q : ℤ → ℤ × ℤ)
    (hq : ∀ j : ℤ, grid.Adj (q j) (q (j + 1))) (_hinj : Function.Injective q) (hbi : IsBigeodesic ω q)
    (Bp Bm : ℤ × ℤ → ℤ × ℤ → ℝ) (hBp : IsBusemann ω (fun k : ℕ => q (k : ℤ)) Bp)
    (hBm : IsBusemann ω (fun k : ℕ => q (-(k : ℤ))) Bm) (a b : ℤ) (ha : 0 < a) (_hab : a ≤ b) (K : ℝ)
    (hK : BlockTest ω q hq a b K) (y : ℤ × ℤ) (hy : Bp y (q 0) + Bm y (q 0) < K) :
    ∃ (w : ℤ × ℤ) (σ : Bool), w ∈ q '' Set.Icc a b ∧
      (passageTime ω y w : ℝ) = if σ then Bp y w else Bm y w := by
  obtain ⟨-, -, hlim⟩ := excess_eq_busemann_sum ω q hbi Bp Bm hBp hBm y
  obtain ⟨w, hw, σ, hfreq⟩ := escapeHit_exists_frequent_hit ω hω q hq hbi a b ha K hK y
    (hlim.eventually (gt_mem_nhds hy))
  exact ⟨w, σ, hw, escapeHit_eq_busemann_of_frequent ω q Bp Bm hBp hBm y w σ hfreq⟩

end AhlbergHoffman.A2.EndBoundary
