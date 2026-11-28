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
public import Mathlib.Data.EReal.Basic
public import AhlbergHoffman.Ordinary.Obligations.Differences.TwoRays
public import AhlbergHoffman.Ordinary.Obligations.Differences.LineSlopesAuxGeometry
public import AhlbergHoffman.Ordinary.Obligations.Differences.LineSlopesAuxLinear

/-!
# Opposite slopes on a line

Source: Part I, Section 7 (the two arm slopes of a line are opposite).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Opposite slopes on a line** (Part I, Section 7). If both arms of a bigeodesic have Busemann functions
asymptotically linear to `ρ` (forward arm) and `ρ'` (backward arm), then `ρ + ρ' = 0`. -/
theorem add_eq_zero_of_isBigeodesic (ω : Config) (q : ℤ → ℤ × ℤ) (hq : IsBigeodesic ω q)
    (ρ ρ' : Plane →L[ℝ] ℝ) (hρ : BusemannLinearTo ω (fun j : ℕ => q j) ρ)
    (hρ' : BusemannLinearTo ω (fun j : ℕ => q (-(j : ℤ))) ρ') : ρ + ρ' = 0 := by
  classical
  obtain ⟨B, hB, hBlin⟩ := hρ
  obtain ⟨B', hB', hBlin'⟩ := hρ'
  have hg := LineSlopesAux.forward_mem_rays hq
  have hh := LineSlopesAux.backward_mem_rays hq
  -- (7.7) for the two arms: the excess is identically `0` on a line, so the supremum is `0`
  have hlim := tendsto_passExcess_rays ω (q 0) (fun j : ℕ => q j) (fun j : ℕ => q (-(j : ℤ))) hg hh
    B B' hB hB'
  have hconst : Tendsto (fun p : ℕ × ℕ =>
      ((passExcess ω (q 0) (q (p.1 : ℤ)) (q (-(p.2 : ℤ))) : ℝ) : EReal)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun p => ?_
    rw [LineSlopesAux.passExcess_line hq p.1 p.2]
    simp
  have hsup : (⨆ y : ℤ × ℤ, ((B (q 0) y + B' (q 0) y : ℝ) : EReal)) = 0 :=
    tendsto_nhds_unique hlim hconst
  -- hence `(B + B')(q 0, y) ≤ 0` for every `y`
  have hle : ∀ y : ℤ × ℤ, B (q 0) y + B' (q 0) y ≤ 0 := fun y => by
    have h : ((B (q 0) y + B' (q 0) y : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) := by
      rw [EReal.coe_zero, ← hsup]
      exact le_iSup (fun y : ℤ × ℤ => ((B (q 0) y + B' (q 0) y : ℝ) : EReal)) y
    exact EReal.coe_le_coe_iff.1 h
  -- re-base from `q 0` to the origin: `(B + B')(0, y) ≤ (B + B')(0, q 0)`
  have hF : ∀ y : ℤ × ℤ, B 0 y + B' 0 y ≤ B 0 (q 0) + B' 0 (q 0) := fun y => by
    rw [LineSlopesAux.busemann_rebase hB (q 0) y, LineSlopesAux.busemann_rebase hB' (q 0) y]
    linarith [hle y]
  -- the sum of the two asymptotic linearities
  have hsum := hBlin.add hBlin'
  rw [add_zero] at hsum
  have hlin : Tendsto (fun y : ℤ × ℤ =>
      |(B 0 y + B' 0 y) - (ρ + ρ') (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0) := by
    refine squeeze_zero (fun y => by positivity) (fun y => ?_) hsum
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    have e : B 0 y + B' 0 y - (ρ + ρ') (toPlane y) =
        (B 0 y - ρ (toPlane y)) + (B' 0 y - ρ' (toPlane y)) := by
      rw [show (ρ + ρ') (toPlane y) = ρ (toPlane y) + ρ' (toPlane y) from rfl]
      ring
    rw [e]
    exact abs_add_le _ _
  exact LineSlopesAux.eq_zero_of_le_of_tendsto (ρ + ρ') (fun y => B 0 y + B' 0 y)
    (B 0 (q 0) + B' 0 (q 0)) hF hlin

end AhlbergHoffman.Ordinary
