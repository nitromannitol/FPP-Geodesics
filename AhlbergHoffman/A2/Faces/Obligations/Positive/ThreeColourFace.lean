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
public import AhlbergHoffman.Infra.Planar.Line
public import AhlbergHoffman.Infra.Planar.LineWinding
public import AhlbergHoffman.Infra.Planar.TreeOrder
public import AhlbergHoffman.Infra.Planar.Cocycle
public import AhlbergHoffman.A2.Faces.Obligations.Positive.ThreeColourFaceAuxMain

/-!
# A face with three strict colours
Part II, Section 5.3 (prop:positive-area#face-sum, #three-color-face: if V has finitely many d-coloured sites, some face has three strict colours); Part IV, Sections 4 and 5.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **A face with three strict colours** (Part II, Section 5.3). Let `l` be the line through two distinct
geodesic rays from a common root, with strict colours on all vertices, the colour pattern of the joined line (no `b` on the
`a`-part, no `a` on the `b`-part, `a` and `b` far out, a `d` at one of the central vertices). If one side `V` of the line
contains only finitely many `d`-coloured vertices, some unit face has strict winners of all three colours. -/
theorem exists_face_hasThreeStrictColors_of_finite (ω : Config) (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {Rm Rp : ℕ → ℤ × ℤ} (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x) (hne : Rm ≠ Rp)
    (S : Fin 3 → ℤ × ℤ → ℝ) (col : ℤ × ℤ → Fin 3) (hcol : ∀ w, IsStrictColor S (col w) w)
    (hA : ∀ n : ℤ, n ≤ 0 → col (Planar.lineOfRays Rm Rp n) ≠ 1)
    (hB : ∀ n : ℤ, 1 ≤ n → col (Planar.lineOfRays Rm Rp n) ≠ 0)
    (hAt : ∃ K : ℤ, ∀ n : ℤ, n ≤ -K → col (Planar.lineOfRays Rm Rp n) = 0)
    (hBt : ∃ K : ℤ, ∀ n : ℤ, K ≤ n → col (Planar.lineOfRays Rm Rp n) = 1)
    (hd : col (Planar.lineOfRays Rm Rp 0) = 2 ∨ col (Planar.lineOfRays Rm Rp 1) = 2)
    (V : ℤ × ℤ → Prop)
    (hV : (∀ z, V z ↔ Planar.IsRightOf (Planar.lineOfRays Rm Rp) z) ∨
      (∀ z, V z ↔ Planar.IsLeftOf (Planar.lineOfRays Rm Rp) z))
    (hfin : {z : ℤ × ℤ | V z ∧ col z = 2}.Finite) :
    ∃ c : ℤ × ℤ, HasThreeStrictColors S (unitFace c) := by
  exact threeColourFaceAux_main ω hω hRm hRp hne S col hcol hA hB hAt hBt hd V hV hfin

end AhlbergHoffman.A2.Faces
