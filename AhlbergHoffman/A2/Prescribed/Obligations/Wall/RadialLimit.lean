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
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.RadialLimitAuxLower
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.RationalBracket

/-!
# The radial limit
Part II, Section 3.2 and (3.3) (with the countability and measurability remarks of Part II, Section 3.2).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **The radial limit** (Part II, Section 3.2 and (3.3)). Almost surely, for every unit vector `u`, every
scale `R_n → ∞`, starts `x_n = O(R_n)`, terminals `z_n` with `|z_n| / R_n → ∞` and direction tending to `u`, and sites
`p_n` with `(x_n - p_n) / R_n → u`, one has `(T(p_n, z_n) - T(x_n, z_n)) / R_n → μ(u)`. -/
theorem ae_radial_limit (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ u : Plane, ‖u‖ = 1 → ∀ (R : ℕ → ℝ) (x p z : ℕ → ℤ × ℤ), Tendsto R atTop atTop →
      (∃ C : ℝ, ∀ n, ‖toPlane (x n)‖ ≤ C * R n) →
      Tendsto (fun n => ‖toPlane (z n)‖ / R n) atTop atTop →
      Tendsto (fun n => unitDir (z n)) atTop (𝓝 u) →
      Tendsto (fun n => (R n)⁻¹ • (toPlane (x n) - toPlane (p n))) atTop (𝓝 u) →
        Tendsto (fun n => ((passageTime ω (p n) (z n) : ℝ) - passageTime ω (x n) (z n)) / R n)
          atTop (𝓝 (μ.1 u)) := by
  filter_upwards [ae_radial_upper_bound P hP μ hμ,
    ae_radial_bracket_lower_bound P hP μ hμ] with ω hupper hlower
  intro u hu R x p z hR hx hz hzu hp
  apply tendsto_order.2
  constructor
  · intro a ha
    let ε : ℝ := (μ.1 u - a) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith only [ha]
    obtain ⟨δ, hδ, η, hη, hη1, hcoef⟩ := radial_coefficients_close μ u ε hε
    obtain ⟨w₁, w₂, hw₁, hw₂, hdot, hdet, hbr, hq₁, hq₂⟩ :=
      exists_periodWords_bracket u hu δ hδ
    have hmin := lt_min (hcoef _ hq₁) (hcoef _ hq₂)
    filter_upwards [hlower u hu w₁ w₂ hw₁ hw₂ hdot hdet hbr η hη hη1
      R x p z hR hx hz hzu hp ε hε] with n hn
    dsimp only [ε] at hmin hn
    linarith only [hmin, hn]
  · intro b hb
    have hε : 0 < b - μ.1 u := sub_pos.2 hb
    simpa only [add_sub_cancel] using hupper R x p z u hR hx hp (b - μ.1 u) hε

end AhlbergHoffman.A2.Prescribed
