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
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.RadialSeparationFrame
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.RadialSeparationAux

/-!
# The two forward staircases separate the rear from the front
Part II, Section 3.2 (two rational directions bracketing u in an arc shorter than pi/2; the minimizer from p to z hits one of the two forward staircases).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **The two forward staircases separate the rear from the front** (Part II, Section 3.2). Let `w₁, w₂`
be period words with primitive displacements `q₁, q₂` making an angle in `(0, π/2)` (`q₁ · q₂ > 0`, `det ≠ 0`), and `u` a
unit vector strictly between them (`u = s q₁ + t q₂`, `s, t > 0`). Then there are `ε > 0` and `R₀` such that, for every site
`c` and every walk `Γ` from `p` to `z` with `|z - c| ≥ R₀`, the direction of `z - c` within `ε` of `u`, `|p - c| ≥ R₀` and the
direction of `p - c` within `ε` of `-u`, the walk `Γ` visits one of the two forward staircases
`ℓ_j([0, ∞))`, `ℓ_j = staircaseLine c w_j`. -/
theorem exists_mem_support_staircases_of_opposite (w₁ w₂ : List (ℤ × ℤ)) (hw₁ : IsPeriodWord w₁)
    (hw₂ : IsPeriodWord w₂) (hdot : 0 < dotZ w₁.sum w₂.sum)
    (hdet : w₁.sum.1 * w₂.sum.2 - w₁.sum.2 * w₂.sum.1 ≠ 0) (u : Plane) (hu : ‖u‖ = 1)
    (hbr : ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ u = s • toPlane w₁.sum + t • toPlane w₂.sum) :
    ∃ ε R₀ : ℝ, 0 < ε ∧ ∀ (c p z : ℤ × ℤ) (Γ : grid.Walk p z), R₀ ≤ ‖toPlane (z - c)‖ →
      ‖unitDir (z - c) - u‖ < ε → R₀ ≤ ‖toPlane (p - c)‖ → ‖unitDir (p - c) + u‖ < ε →
        ∃ v ∈ Γ.support, v ∈ staircaseLine c w₁ '' Set.Ici 0 ∨ v ∈ staircaseLine c w₂ '' Set.Ici 0 := by
  have hH : RadialSepHyp w₁ w₂ u := ⟨hw₁, hw₂, hdet, hu, hbr⟩
  have frame : ∀ {v₁ v₂ : List (ℤ × ℤ)} {x : Plane}, RadialSepHyp v₁ v₂ x → 0 < v₁.sum.1 →
      0 < v₂.sum.1 → RadialSepConclusion v₁ v₂ x := fun h h1 h2 =>
    exists_mem_support_staircases_of_opposite_frame _ _ h.1 h.2.1 h1 h2 h.2.2.1 _ h.2.2.2.1
      h.2.2.2.2
  have R1 : ∀ {v₁ v₂ : List (ℤ × ℤ)} {x : Plane}, RadialSepHyp v₁ v₂ x →
      0 < (radialSepRotWord v₁).sum.1 → 0 < (radialSepRotWord v₂).sum.1 →
        RadialSepConclusion v₁ v₂ x := fun h h1 h2 =>
    radialSep_of_rot (frame (radialSepHyp_rot h) h1 h2)
  have R2 : ∀ {v₁ v₂ : List (ℤ × ℤ)} {x : Plane}, RadialSepHyp v₁ v₂ x →
      0 < (radialSepRotWord (radialSepRotWord v₁)).sum.1 →
        0 < (radialSepRotWord (radialSepRotWord v₂)).sum.1 →
          RadialSepConclusion v₁ v₂ x := fun h h1 h2 =>
    radialSep_of_rot (R1 (radialSepHyp_rot h) h1 h2)
  have R3 : ∀ {v₁ v₂ : List (ℤ × ℤ)} {x : Plane}, RadialSepHyp v₁ v₂ x →
      0 < (radialSepRotWord (radialSepRotWord (radialSepRotWord v₁))).sum.1 →
        0 < (radialSepRotWord (radialSepRotWord (radialSepRotWord v₂))).sum.1 →
          RadialSepConclusion v₁ v₂ x := fun h h1 h2 =>
    radialSep_of_rot (R2 (radialSepHyp_rot h) h1 h2)
  have hdot' : 0 < w₁.sum.1 * w₂.sum.1 + w₁.sum.2 * w₂.sum.2 := hdot
  have key : RadialSepConclusion w₁ w₂ u := by
    by_cases hx : 0 < w₁.sum.1 * w₂.sum.1
    · rcases pos_and_pos_or_neg_and_neg_of_mul_pos hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact frame hH h1 h2
      · refine R2 hH ?_ ?_ <;> simp only [radialSepRotWord_sum] <;> omega
    · have hy : 0 < w₁.sum.2 * w₂.sum.2 := by linarith
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine R3 hH ?_ ?_ <;> simp only [radialSepRotWord_sum] <;> omega
      · refine R1 hH ?_ ?_ <;> simp only [radialSepRotWord_sum] <;> omega
  exact key

end AhlbergHoffman.A2.Prescribed
