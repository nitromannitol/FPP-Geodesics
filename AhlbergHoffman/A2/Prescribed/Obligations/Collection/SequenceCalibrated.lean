/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCoalescingFamily
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Prescribed.Core.DeletedDistance
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.A2.Statements.OtherEdges
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.A2.Prescribed.Obligations.Terminal.CalibratingLimitFieldAux

/-!
# Prefix limits of geodesics to a sequence are calibrated by the limiting field
Part III, Section 2 (lem:collection: "every prefix limit on the original list is calibrated by b").
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.Prescribed

/-- **Prefix limits of geodesics to a sequence are calibrated by the limiting field** (Part III, Section 2).
If the differences `T(x, z_i) - T(y, z_i)` converge to `b(x, y)` at all pairs, then every subsequential prefix limit `g`
of geodesics from any start `x` to the `z_i` is calibrated by `b`: `b(g_i, g_k) = T(g_i, g_k)` for `i ≤ k`. -/
theorem calibrates_of_isGeodesicPrefixLimit (ω : Config) (z : ℕ → ℤ × ℤ) (b : ℤ × ℤ → ℤ × ℤ → ℝ)
    (hb : ∀ x y : ℤ × ℤ, Tendsto (fun i => (passageTime ω x (z i) : ℝ) - passageTime ω y (z i))
      atTop (𝓝 (b x y)))
    (x : ℤ × ℤ) (g : ℕ → ℤ × ℤ) (hg : IsGeodesicPrefixLimit ω x z g) : Calibrates ω b g := by
  intro i k hik
  have hfreq : ∃ᶠ j in atTop, (passageTime ω (g i) (z j) : ℝ) - passageTime ω (g k) (z j) =
      (passageTime ω (g i) (g k) : ℝ) := by
    refine (hg k).mono fun j hj => ?_
    obtain ⟨p, hp, -, hpg⟩ := hj
    have h := calibratingLimit_sub_eq_of_isGeodesic hp hik
    rwa [hpg i hik, hpg k le_rfl] at h
  exact tendsto_nhds_unique_of_frequently_eq (hb (g i) (g k)) tendsto_const_nhds hfreq

end AhlbergHoffman.A2.Prescribed
