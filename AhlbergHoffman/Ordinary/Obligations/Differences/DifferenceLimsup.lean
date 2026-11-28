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
public import AhlbergHoffman.Infra.Shape.Lattice
public import AhlbergHoffman.R418.Metric.Box
public import AhlbergHoffman.Ordinary.Main.Differentiability
public import AhlbergHoffman.Ordinary.Obligations.Differences.SecantBound
public import AhlbergHoffman.Ordinary.Obligations.Differences.DifferenceLimsupAuxUniform

/-!
# The upper error tends to zero (Part I, Section 7)

Source: Part I, Section 7 (limsup E_z(0,b)/|b| ≤ 0 for every sequence |b| → ∞ and arbitrary terminals z).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The upper error tends to zero (Part I, Section 7)**. Under the broader law, almost surely, for every sequence
`b n` with `|b n| → ∞` and every terminals `z n`, and every `ε > 0`, for all large `n`:
`T(0, z n) - T(b n, z n) - μ(z n) + μ(z n - b n) ≤ ε |b n|`. -/
theorem ae_eventually_difference_le (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ b z : ℕ → ℤ × ℤ, Tendsto (fun n => ‖toPlane (b n)‖) atTop atTop → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, (passageTime ω 0 (z n) : ℝ) - passageTime ω (b n) (z n) - μ.1 (toPlane (z n)) +
        μ.1 (toPlane (z n - b n)) ≤ ε * ‖toPlane (b n)‖ := by
  obtain ⟨F, hF, hiid, -⟩ := hP.exists_atom_lt_half
  have hdiff : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ (⇑μ.1) x := fun x hx =>
    Main.differentiableAt_of_broaderLaw P hP μ hμ x hx
  filter_upwards [ae_eventually_sub_le_fderiv_mul P hP μ hμ, R418.ae_abs_passageTime_sub_le hiid hμ] with
    ω hsec hshape b z hb ε hε
  obtain ⟨B, hB⟩ := DifferenceLimsupAux.exists_forall_upperErr_le μ hdiff ω hshape hsec hε
  filter_upwards [hb.eventually_ge_atTop B] with n hn
  exact hB (b n) (z n) hn

end AhlbergHoffman.Ordinary
