/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Obligations.Collection.LateDifferencesAux

/-!
# Late differences are the Busemann differences
Part III, Sections 4.2 and 4.3 (subsec:finite: "the differences of an end in H(U) agree at each fixed pair with all sufficiently late ordinary differences on its common approximating sequence, by cancellation at a merger").
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Late differences are the Busemann differences** (Part III, Sections 4.2 and 4.3). On a metric
configuration, let `H` be a represented end with Busemann function `B`, and `z k` terminals such that at every root `x`
and depth `m`, eventually the geodesic from `x` to `z k` is longer than `m` and begins with the first `m` steps of
`H x`. Then at every pair `(x, y)` the differences `T(x, z k) - T(y, z k)` are eventually equal to `B x y`. -/
theorem eventually_passageTime_sub_eq_busemann (ω : Config) (_hω : IsMetricConfig ω)
    (H : ℤ × ℤ → ℕ → ℤ × ℤ) (hH : IsRepresentedEnd ω H) (B : ℤ × ℤ → ℤ × ℤ → ℝ)
    (hB : IsBusemann ω (H 0) B) (z : ℕ → ℤ × ℤ)
    (hz : ∀ (x : ℤ × ℤ) (m : ℕ), ∀ᶠ k in atTop, ∃ p : grid.Walk x (z k), IsGeodesic ω p ∧
      m < p.length ∧ ∀ l ≤ m, p.getVert l = H x l) (x y : ℤ × ℤ) :
    ∀ᶠ k in atTop, (passageTime ω x (z k) : ℝ) - passageTime ω y (z k) = B x y := by
  obtain ⟨i, j, hij⟩ := hH.coalesce x y
  have hBxy := lateDifferences_busemann_eq hH hB hij
  have hv : H y j = H x i := by simpa using (hij 0).symm
  filter_upwards [hz x (max i j), hz y (max i j)] with k hp hq
  obtain ⟨p, hp, -, hpv⟩ := hp
  obtain ⟨q, hq, -, hqv⟩ := hq
  rw [hBxy]
  exact lateDifferences_sub_eq_of_getVert p q hp hq (i := i) (j := j)
    (hpv i (le_max_left i j)) ((hqv j (le_max_right i j)).trans hv)

end AhlbergHoffman.A2.Faces
