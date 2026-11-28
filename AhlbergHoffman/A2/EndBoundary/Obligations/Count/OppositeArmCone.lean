/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.OppositeArmConeAux

/-!
# The opposite arm avoids the cone
Part IV, Section 3 (on the opposite arm of the line supplying g, B_g(w, z) = -T(w, z) by exact calibration towards the forward tail; none of its accumulation directions lies in C).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- **The opposite arm avoids the cone** (Part IV, Section 3). On a
metric configuration, let `q` be an injective bigeodesic whose forward arm has Busemann function asymptotically linear to a
form `ρ` that is positive away from `0` on a cone `C`. Then none of the accumulation directions of the backward arm lies
in `C`. -/
theorem dir_oppositeArm_disjoint_cone (ω : Config) (hω : IsMetricConfig ω) (q : ℤ → ℤ × ℤ)
    (hinj : Function.Injective q) (hbi : IsBigeodesic ω q) (ρ : Plane →L[ℝ] ℝ)
    (hlin : BusemannLinearTo ω (fun k : ℕ => q k) ρ) (C : Set Plane)
    (hCk : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C) (hρ : ∀ x ∈ C, x ≠ 0 → 0 < ρ x) :
    ∀ v ∈ dir (fun k : ℕ => q (-(k : ℤ))), v ∉ C := by
  have _ := hω
  have _ := hCk
  intro v hv hvC
  have hv0 : v ≠ 0 := by
    rintro rfl
    simpa using hv.1
  have hpos : 0 < ρ v := hρ v hvC hv0
  have hev : ∀ᶠ x in 𝓝 v, ρ v / 2 < ρ x :=
    (ρ.continuous.tendsto v).eventually (lt_mem_nhds (half_lt_self hpos))
  have hfr : ∃ᶠ k : ℕ in atTop, ρ v / 2 < ρ (unitDir (q (-(k : ℤ)))) :=
    (mapClusterPt_iff_frequently.1 hv.2) _ hev
  obtain ⟨c, hc⟩ := oppositeArmCone_rho_le hbi hlin (ε := ρ v / 4) (by positivity)
  have hnorm := oppositeArmCone_tendsto_norm hinj
  have hbig : ∀ᶠ k : ℕ in atTop, 4 * |c| / ρ v < ‖toPlane (q (-(k : ℤ)))‖ :=
    hnorm.eventually (eventually_gt_atTop _)
  obtain ⟨k, hk1, hk2⟩ := (hfr.and_eventually hbig).exists
  set t := toPlane (q (-(k : ℤ))) with ht
  have hn : 0 < ‖t‖ := lt_of_le_of_lt (by positivity) hk2
  have hρu : ρ (unitDir (q (-(k : ℤ)))) = ‖t‖⁻¹ * ρ t := by
    simp only [unitDir, map_smul, smul_eq_mul, ht]
  have h1 : ρ v / 2 * ‖t‖ < ρ t := by
    have := hk1
    rw [hρu] at this
    have h2 := mul_lt_mul_of_pos_left this hn
    rwa [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul, mul_comm] at h2
  have h3 := hc k
  have h4 : 4 * |c| < ‖t‖ * ρ v := (div_lt_iff₀ hpos).1 hk2
  have h5 := le_abs_self c
  nlinarith

end AhlbergHoffman.A2.EndBoundary
