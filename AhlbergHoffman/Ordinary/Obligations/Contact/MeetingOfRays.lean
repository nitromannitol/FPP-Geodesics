/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Ordinary.Obligations.Contact.MeetingOfRaysAuxGeometry

/-!
# Meeting of two upward paths that start in the wrong order

Source: Part I, Sections 7 and 8 (order on a boundary; the two calibrated rays join alternating boundary points and meet).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Meeting of two upward paths that start in the wrong order** (Part I, Section 8). Let `q` start at `a` and `p`
at `b` on one row, with `a₁ + Ha + Hb < b₁`; below or on the row `q` stays within `Ha` of `a` and `p` within `Hb` of
`b`; both tend upward; `p` is eventually in the cone `x₁ ≤ c₀ x₂` and `q` in the cone `c₁ x₂ ≤ x₁` with `c₀ < c₁`.
Then `p` and `q` have a common vertex. -/
theorem exists_common_vertex_of_separated_paths (p q : ℕ → ℤ × ℤ) (hp : ∀ n, grid.Adj (p n) (p (n + 1)))
    (hq : ∀ n, grid.Adj (q n) (q (n + 1))) (a b : ℤ × ℤ) (hab : a.2 = b.2) (hq0 : q 0 = a) (hp0 : p 0 = b)
    (Ha Hb : ℕ) (hsep : a.1 + Ha + Hb < b.1)
    (hqc : ∀ n, (q n).2 ≤ a.2 → ‖toPlane (q n - a)‖ ≤ Ha) (hpc : ∀ n, (p n).2 ≤ b.2 → ‖toPlane (p n - b)‖ ≤ Hb)
    (hqup : Tendsto (fun n => (q n).2) atTop atTop) (hpup : Tendsto (fun n => (p n).2) atTop atTop)
    (c₀ c₁ : ℝ) (hc : c₀ < c₁) (hpcone : ∀ᶠ n in atTop, ((p n).1 : ℝ) ≤ c₀ * (p n).2)
    (hqcone : ∀ᶠ n in atTop, c₁ * (q n).2 ≤ ((q n).1 : ℝ)) :
    ∃ i j : ℕ, p i = q j := by
  exact MeetingAux.exists_common_vertex p q hp hq a b hab hq0 hp0 Ha Hb hsep hqc hpc hqup hpup c₀ c₁
    hc hpcone hqcone

end AhlbergHoffman.Ordinary
