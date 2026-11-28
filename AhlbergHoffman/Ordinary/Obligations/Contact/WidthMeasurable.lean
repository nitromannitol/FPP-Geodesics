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
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.Ordinary.Obligations.Contact.TranslateContact
public import AhlbergHoffman.Ordinary.Obligations.Contact.WidthMeasurableAuxGeometry

/-!
# Widths are measurable and covariant

Source: Part I, Section 8 (the extrema `l_ab, u_ab` are the liminf and limsup over the countable terminal tails), Part I, Section 8 (stationarity of `Z_i`).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Widths are measurable and covariant** (Part I, Section 8). For a compact set `K` of directions and two sites,
the limsup and the liminf, along the terminals `z → K`, of the passage-time difference `T(x, z) - T(y, z)` are
measurable functions of the weights; and the values at the shifted weights are the values at the translated sites. -/
theorem measurable_limsup_sub_and_shift (K : Set Plane) (hK : IsCompact K) (x y : ℤ × ℤ) :
    Measurable (fun ω : Config => Filter.limsup
      (fun z : ℤ × ℤ => (passageTime ω x z : ℝ) - passageTime ω y z) (toContact K)) ∧
    Measurable (fun ω : Config => Filter.liminf
      (fun z : ℤ × ℤ => (passageTime ω x z : ℝ) - passageTime ω y z) (toContact K)) ∧
    ∀ (v : ℤ × ℤ) (ω : Config),
      Filter.limsup (fun z : ℤ × ℤ => (passageTime (Shape.shift v ω) x z : ℝ) - passageTime (Shape.shift v ω) y z)
        (toContact K) =
        Filter.limsup (fun z : ℤ × ℤ => (passageTime ω (x + v) z : ℝ) - passageTime ω (y + v) z) (toContact K) ∧
      Filter.liminf (fun z : ℤ × ℤ => (passageTime (Shape.shift v ω) x z : ℝ) - passageTime (Shape.shift v ω) y z)
        (toContact K) =
        Filter.liminf (fun z : ℤ × ℤ => (passageTime ω (x + v) z : ℝ) - passageTime ω (y + v) z) (toContact K) := by
  refine ⟨WidthMeasurableAux.measurable_limsup_toContact hK fun z => ?_,
    WidthMeasurableAux.measurable_liminf_toContact hK fun z => ?_, fun v ω => ?_⟩
  · exact (Shape.measurable_passageTime_real x z).sub (Shape.measurable_passageTime_real y z)
  · exact (Shape.measurable_passageTime_real x z).sub (Shape.measurable_passageTime_real y z)
  · -- translation by `v` fixes the filter `toContact K`, by `tendsto_add_toContact` for `v` and `-v`
    have hmap : Filter.map (fun z : ℤ × ℤ => z + v) (toContact K) = toContact K := by
      refine le_antisymm (tendsto_add_toContact K hK v) ?_
      calc toContact K
          = Filter.map (fun z : ℤ × ℤ => z + v) (Filter.map (fun z : ℤ × ℤ => z + -v) (toContact K)) := by
            rw [Filter.map_map]
            convert (Filter.map_id (f := toContact K)).symm using 2
            funext z
            simp
        _ ≤ Filter.map (fun z : ℤ × ℤ => z + v) (toContact K) :=
            Filter.map_mono (tendsto_add_toContact K hK (-v))
    simp only [Shape.passageTime_shift]
    exact ⟨by
      rw [show (fun z : ℤ × ℤ => (passageTime ω (x + v) (z + v) : ℝ) - passageTime ω (y + v) (z + v)) =
          (fun z : ℤ × ℤ => (passageTime ω (x + v) z : ℝ) - passageTime ω (y + v) z) ∘
            (fun z : ℤ × ℤ => z + v) from rfl, Filter.limsup_comp, hmap],
      by
      rw [show (fun z : ℤ × ℤ => (passageTime ω (x + v) (z + v) : ℝ) - passageTime ω (y + v) (z + v)) =
          (fun z : ℤ × ℤ => (passageTime ω (x + v) z : ℝ) - passageTime ω (y + v) z) ∘
            (fun z : ℤ × ℤ => z + v) from rfl, Filter.liminf_comp, hmap]⟩

end AhlbergHoffman.Ordinary
