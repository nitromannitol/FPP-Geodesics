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
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.RationalBracketAux

/-!
# Two bracketing rational directions with period words
Part II, Section 3.2 ("choose two rational directions strictly bracketing u in an arc shorter than pi/2, their primitive periods q_1, q_2, and a monotone period word for each").
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Two bracketing rational directions with period words** (Part II, Section 3.2). For every unit vector
`u` and `δ > 0` there are period words `w₁, w₂` whose displacements `q₁, q₂` make an angle in `(0, π/2)`, bracket `u`
strictly (`u = s q₁ + t q₂`, `s, t > 0`) and have directions within `δ` of `u`. -/
theorem exists_periodWords_bracket (u : Plane) (hu : ‖u‖ = 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ w₁ w₂ : List (ℤ × ℤ), IsPeriodWord w₁ ∧ IsPeriodWord w₂ ∧ 0 < dotZ w₁.sum w₂.sum ∧
      w₁.sum.1 * w₂.sum.2 - w₁.sum.2 * w₂.sum.1 ≠ 0 ∧
      (∃ s t : ℝ, 0 < s ∧ 0 < t ∧ u = s • toPlane w₁.sum + t • toPlane w₂.sum) ∧
      ‖(‖toPlane w₁.sum‖)⁻¹ • toPlane w₁.sum - u‖ < δ ∧
      ‖(‖toPlane w₂.sum‖)⁻¹ • toPlane w₂.sum - u‖ < δ := by
  obtain ⟨z₁, z₂, hdot, hdet, ⟨s, t, hs, ht, hst⟩, hd₁, hd₂⟩ := bracket_lattice_pair hu hδ
  have hz₁ : z₁ ≠ 0 := by
    rintro rfl
    simp [dotZ] at hdot
  have hz₂ : z₂ ≠ 0 := by
    rintro rfl
    simp [dotZ] at hdot
  obtain ⟨g₁, q₁, hg₁, hq₁, rfl⟩ := bracket_exists_primitive_smul hz₁
  obtain ⟨g₂, q₂, hg₂, hq₂, rfl⟩ := bracket_exists_primitive_smul hz₂
  obtain ⟨w₁, hw₁, hs₁⟩ := bracket_exists_word hq₁
  obtain ⟨w₂, hw₂, hs₂⟩ := bracket_exists_word hq₂
  have hg : (0 : ℤ) < ((g₁ * g₂ : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hg₁ hg₂
  refine ⟨w₁, w₂, hw₁, hw₂, ?_⟩
  rw [hs₁, hs₂]
  rw [bracket_dotZ_nsmul] at hdot
  rw [bracket_det_nsmul] at hdet
  rw [bracket_toPlane_nsmul, bracket_toPlane_nsmul] at hst
  rw [bracket_toPlane_nsmul, bracket_inv_norm_smul (by exact_mod_cast hg₁)] at hd₁
  rw [bracket_toPlane_nsmul, bracket_inv_norm_smul (by exact_mod_cast hg₂)] at hd₂
  refine ⟨(mul_pos_iff_of_pos_left hg).1 hdot, ?_, ⟨s * g₁, t * g₂, by positivity, by positivity, ?_⟩,
    hd₁, hd₂⟩
  · exact (mul_pos_iff_of_pos_left hg).1 hdet |>.ne'
  · rw [hst, smul_smul, smul_smul]

end AhlbergHoffman.A2.Prescribed
