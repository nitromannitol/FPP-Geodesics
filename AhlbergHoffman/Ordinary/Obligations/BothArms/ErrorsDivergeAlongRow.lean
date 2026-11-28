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
public import AhlbergHoffman.Ordinary.Obligations.BothArms.ErrorsDivergeAlongRowAuxGeometry

/-!
# The errors diverge along the row (12.2)

Source: Part I, Section 12 and (12.2) ((12.2): along the two transverse directions each error A_±(y_i) tends to infinity by rooted shape at its fixed endpoint and the spatial asymptote in 2.5; the normalized displacement from y_i to either endpoint approaches a transverse unit direction, outside both compact contacts).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The errors diverge along the row (12.2)** (Part I, Section 12 and (12.2)). Let `ρ` be a supporting form whose contact lies
in the open upper half-plane, `T` satisfy the rooted shape asymptotics, and `Bp`, `Bm` be cocycles that are
asymptotically linear to `ρ` and `-ρ`. Then for any fixed sites `u`, `v`, `o`, the quantities `T(y, u) - Bp(y, u)` and
`T(y, v) - Bm(y, v)` tend to `+∞` as `y = o + (n, 0)` with `|n| → ∞`. -/
theorem tendsto_sub_busemann_cofinite (ω : Config) (μ : PlaneNorm) (ρ : Plane →L[ℝ] ℝ) (hρ : IsSupporting μ ρ)
    (hρc : ∀ u ∈ contactArc μ ρ, 0 < u 1)
    (hshape : ∀ x : ℤ × ℤ, Tendsto (fun z : ℤ × ℤ =>
      |(passageTime ω x (x + z) : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0))
    (Bp Bm : ℤ × ℤ → ℤ × ℤ → ℝ)
    (hBp : Tendsto (fun y : ℤ × ℤ => |Bp 0 y - ρ (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0))
    (hBm : Tendsto (fun y : ℤ × ℤ => |Bm 0 y - (-ρ) (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0))
    (hcp : ∀ x y z : ℤ × ℤ, Bp x z = Bp x y + Bp y z) (hcm : ∀ x y z : ℤ × ℤ, Bm x z = Bm x y + Bm y z)
    (u v o : ℤ × ℤ) :
    Tendsto (fun n : ℤ => (passageTime ω (o + (n, 0)) u : ℝ) - Bp (o + (n, 0)) u) cofinite atTop ∧
      Tendsto (fun n : ℤ => (passageTime ω (o + (n, 0)) v : ℝ) - Bm (o + (n, 0)) v) cofinite atTop := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ErrorsDivergeAlongRowAux.row_pos hρ hρc
  exact ⟨ErrorsDivergeAlongRowAux.tendsto_sub_cocycle ω μ ρ hshape Bp hBp hcp h1 h2 u o,
    ErrorsDivergeAlongRowAux.tendsto_sub_cocycle ω μ (-ρ) hshape Bm hBm hcm h3 h4 v o⟩

end AhlbergHoffman.Ordinary
