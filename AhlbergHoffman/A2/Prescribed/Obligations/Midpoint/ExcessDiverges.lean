/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Prescribed.Obligations.Midpoint.ExcessDivergesAuxBad

/-!
# Equation `eq:excess-diverges` for a prescribed direction
Part III, Section 4.4 (subsec:midpoint, exact avoidance and eq:excess-diverges).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Equation `eq:excess-diverges` for a prescribed direction** (Part III, Section 4.4, with
`U = {u}`). For a fixed unit vector `u`, almost surely, for every site `w` and every level `M`, the additive excess
`D_w(x, z) = T(x, w) + T(w, z) - T(x, z)` exceeds `M` once `|x - w|` and `|z - w|` are large and the direction of
`z - w` is close to `u`. -/
theorem excess_diverges (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (u : Plane) (hu : ‖u‖ = 1) :
    ∀ᵐ ω ∂P, ∀ (w : ℤ × ℤ) (M : ℝ), ∃ j : ℕ, ∀ x z : ℤ × ℤ, (j : ℝ) ≤ ‖toPlane (x - w)‖ →
      (j : ℝ) ≤ ‖toPlane (z - w)‖ → ‖unitDir (z - w) - u‖ < 1 / ((j : ℝ) + 1) →
        M < (passageTime ω x w : ℝ) + passageTime ω w z - passageTime ω x z := by
  have hall : ∀ᵐ ω ∂P, ∀ (w : ℤ × ℤ) (m : ℕ), ω ∉ ExcessBad u w (m : ℝ) := by
    rw [ae_all_iff]
    intro w
    rw [ae_all_iff]
    intro m
    exact measure_eq_zero_iff_ae_notMem.1 (excessAux_measure_bad P hP μ hμ u hu w m)
  filter_upwards [hall] with ω hω w M
  have h := hω w ⌈M⌉₊
  simp only [ExcessBad, Set.mem_ofPred_eq, not_forall, not_exists, not_and, not_le] at h
  obtain ⟨j, hj⟩ := h
  exact ⟨j, fun x z hx hz hd => lt_of_le_of_lt (Nat.le_ceil M) (hj x z hx hz hd)⟩

end AhlbergHoffman.A2.Prescribed
