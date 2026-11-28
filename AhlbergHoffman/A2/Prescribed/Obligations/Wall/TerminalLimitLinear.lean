/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Strip
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Prescribed.Core.Staircase
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.Infra.Planar.Line
public import AhlbergHoffman.Infra.Planar.Lattice
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.CofinalBounds
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.TerminalLimitLinearAux

/-!
# Fields that are limits of differences to terminals tending to a smooth direction are spatially linear
Part II, Section 3.2 ("the same bounds apply to fields b_R obtained as pointwise limits of ordinary differences to terminals approaching directions u_R -> u ... a smooth accumulation direction gives the spatial linear asymptote").
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Fields that are limits of differences to terminals tending to a smooth direction are spatially linear**
(Part II, Section 3.2). Almost surely, let `u` be a unit vector with a unique supporting form `r` at
`u / μ(u)`, let `z_n` be terminals with `|z_n| → ∞` and direction tending to `u`, and let `b` be a field such that
`T(x, z_n) - T(y, z_n) → b(x, y)` at every pair. Then `|b(0, y) - r(y)| = o(|y|)` as `|y| → ∞`. -/
theorem ae_field_linear_of_terminals (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ (u : Plane) (r : Plane →L[ℝ] ℝ), ‖u‖ = 1 → supportSet μ ((μ.1 u)⁻¹ • u) = {r} →
      ∀ z : ℕ → ℤ × ℤ, Tendsto (fun n => ‖toPlane (z n)‖) atTop atTop →
        Tendsto (fun n => unitDir (z n)) atTop (𝓝 u) → ∀ b : ℤ × ℤ → ℤ × ℤ → ℝ,
          (∀ x y : ℤ × ℤ, Tendsto (fun n => (passageTime ω x (z n) : ℝ) - passageTime ω y (z n))
            atTop (𝓝 (b x y))) →
          Tendsto (fun y : ℤ × ℤ => |b 0 y - r (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0) := by
  filter_upwards [ae_cofinal_bounds P hP μ hμ] with ω hcof
  intro u r hu hsupp z hz hzu b hb
  refine terminalAux_field_linear ω u r ?_ z hz hzu b hb
  intro v R y z' hR hzR hzu' hv ε hε
  have hv0 : Tendsto (fun n => (R n)⁻¹ • (toPlane (y n) - toPlane ((fun _ => (0 : ℤ × ℤ)) n)))
      atTop (𝓝 v) := by
    simpa [terminalAux_toPlane_zero] using hv
  have h := hcof u hu v R (fun _ => 0) y z' hR ⟨0, fun n => by simp [terminalAux_toPlane_zero]⟩
    hzR hzu' hv0 ε hε
  filter_upwards [h] with n hn
  obtain ⟨⟨r₁, hr₁, h₁⟩, r₂, hr₂, h₂⟩ := hn
  rw [hsupp, Set.mem_singleton_iff] at hr₁ hr₂
  subst hr₁ hr₂
  rw [abs_le]
  constructor <;> linarith

end AhlbergHoffman.A2.Prescribed
