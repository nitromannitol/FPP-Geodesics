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
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.RadialLimit
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.BoxShapeSequences
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.CofinalBoundsAux

/-!
# The cofinal bounds
Part II, Section 3.2 and (3.4).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **The cofinal bounds** (Part II, Section 3.2 and (3.4)). Almost surely: for every unit vector
`u`, all scales `R_n → ∞`, starts `x_n = O(R_n)`, `y_n` with `(y_n - x_n)/R_n → v`, and terminals `z_n` with
`|z_n|/R_n → ∞` and direction tending to `u`, the normalized differences `(T(x_n, z_n) - T(y_n, z_n))/R_n` are
eventually within `ε` of the interval `[min_{r ∈ I} r(v), max_{r ∈ I} r(v)]`, `I = I_{u/μ(u)}`. -/
theorem ae_cofinal_bounds (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ u : Plane, ‖u‖ = 1 → ∀ (v : Plane) (R : ℕ → ℝ) (x y z : ℕ → ℤ × ℤ),
      Tendsto R atTop atTop → (∃ C : ℝ, ∀ n, ‖toPlane (x n)‖ ≤ C * R n) →
      Tendsto (fun n => ‖toPlane (z n)‖ / R n) atTop atTop →
      Tendsto (fun n => unitDir (z n)) atTop (𝓝 u) →
      Tendsto (fun n => (R n)⁻¹ • (toPlane (y n) - toPlane (x n))) atTop (𝓝 v) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        (∃ r ∈ supportSet μ ((μ.1 u)⁻¹ • u),
          r v - ε ≤ ((passageTime ω (x n) (z n) : ℝ) - passageTime ω (y n) (z n)) / R n) ∧
        ∃ r ∈ supportSet μ ((μ.1 u)⁻¹ • u),
          ((passageTime ω (x n) (z n) : ℝ) - passageTime ω (y n) (z n)) / R n ≤ r v + ε := by
  filter_upwards [ae_radial_limit P hP μ hμ, ae_passageTime_sub_norm_tendsto P hP μ hμ]
    with ω hRad hBox
  intro u hu v R x y z hR hC hz hzu hv ε hε
  obtain ⟨C, hC⟩ := hC
  have hy := cofinalAux_bound_y R x y v C hR hC hv
  have up := cofinalAux_upper μ ω hRad hBox u v hu R x y z C (C + ‖v‖ + 1) hR
    (Filter.Eventually.of_forall hC) hy hz hzu hv ε hε
  have hv' : Tendsto (fun n => (R n)⁻¹ • (toPlane (x n) - toPlane (y n))) atTop (𝓝 (-v)) := by
    refine hv.neg.congr (fun n => ?_)
    rw [← smul_neg, neg_sub]
  have lo := cofinalAux_upper μ ω hRad hBox u (-v) hu R y x z (C + ‖v‖ + 1) C hR hy
    (Filter.Eventually.of_forall hC) hz hzu hv' ε hε
  filter_upwards [up, lo] with n hup hlo
  obtain ⟨r₁, hr₁, h₁⟩ := hlo
  obtain ⟨r₂, hr₂, h₂⟩ := hup
  refine ⟨⟨r₁, hr₁, ?_⟩, r₂, hr₂, h₂⟩
  rw [map_neg] at h₁
  have e : ((passageTime ω (x n) (z n) : ℝ) - passageTime ω (y n) (z n)) / R n
      = -(((passageTime ω (y n) (z n) : ℝ) - passageTime ω (x n) (z n)) / R n) := by ring
  rw [e]
  linarith

end AhlbergHoffman.A2.Prescribed
