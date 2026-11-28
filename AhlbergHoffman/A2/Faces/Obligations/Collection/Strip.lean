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
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Faces.Obligations.Collection.StripAux

/-!
# Strip condition from uniform linearity along `v`
Part II, Section 5.2 and (5.5); Part III, Section 4.2 (eq:strip: for the projection, pass along every sequence of perimeter vertices to j/N -> lambda in [0, 1]; the displacement divided by N tends to lambda v).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Strip condition from uniform linearity along `v`** (Part II, Section 5.2 and (5.5); Part III, Section 4.2). Let `a` be a
signed coordinate unit vector, `|β| ≤ 1` and `v = a + β Rot a`. Suppose that almost surely, along all sequences of scales
`R n → ∞`, starts `x n = O (R n)`, ends `y n` with `(y n - x n) / R n → l v`, `l ∈ [0, 1]`, and members `i n`, the
normalized values `B (i n) (x n) (y n) / R n` converge to `l κ` (one number `κ`, the same for all members). Then the
range of the Busemann values over the collection at the pairs `(π x, x)` on the perimeter of `Q_N` is `o (N)`:
`eq:strip` holds. -/
theorem ae_strip_of_uniform_linear (P : Measure Config) [IsProbabilityMeasure P]
    (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ) (a : ℤ × ℤ)
    (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) (β : ℝ) (hβ : |β| ≤ 1) (κ : ℝ)
    (hlin : ∀ᵐ ω ∂P, ∀ (R : ℕ → ℝ) (x y : ℕ → ℤ × ℤ) (i : ℕ → ℕ) (l : ℝ), l ∈ Icc (0 : ℝ) 1 →
      Tendsto R atTop atTop → (∃ C : ℝ, ∀ n, ‖toPlane (x n)‖ ≤ C * R n) →
      Tendsto (fun n => (R n)⁻¹ • (toPlane (y n) - toPlane (x n))) atTop
        (𝓝 (l • (toPlane a + β • toPlane (rotZ a)))) →
      Tendsto (fun n => B (i n) ω (x n) (y n) / R n) atTop (𝓝 (l * κ))) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ => (⨆ x ∈ squarePerimeter a N,
      busemannRange (fun i => B i ω) (columnProj a β x) x) / (N : ENNReal)) atTop (𝓝 0) := by
  filter_upwards [hlin] with ω hω
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεtop
  · exact Filter.Eventually.of_forall fun N => le_top
  · have hε' : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
    filter_upwards [strip_eventually_le ha hβ κ (fun i => B i ω) hω hε'] with N hN
    refine ENNReal.div_le_of_le_mul ?_
    refine iSup_le fun x => iSup_le fun hx => ?_
    unfold busemannRange
    refine iSup_le fun i => iSup_le fun j => ?_
    calc ENNReal.ofReal (B i ω (columnProj a β x) x - B j ω (columnProj a β x) x)
        ≤ ENNReal.ofReal (ε.toReal * N) := ENNReal.ofReal_le_ofReal (hN x hx i j)
      _ = ε * N := by
        rw [ENNReal.ofReal_mul hε'.le, ENNReal.ofReal_toReal hεtop, ENNReal.ofReal_natCast]

end AhlbergHoffman.A2.Faces
