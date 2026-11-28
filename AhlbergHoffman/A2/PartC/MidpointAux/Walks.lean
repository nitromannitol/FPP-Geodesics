/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.R413.Travel.Lemma4
public import AhlbergHoffman.Infra.Shape.Radial

/-! # Reversal of finite geodesics -/

@[expose] public section

namespace AhlbergHoffman.A2.PartC

theorem toPlane_max_abs_le_norm (z : ℤ × ℤ) :
    (max |z.1| |z.2| : ℝ) ≤ ‖toPlane z‖ := by
  have h0 : |(z.1 : ℝ)| ≤ ‖toPlane z‖ := by
    simpa [toPlane, Real.norm_eq_abs] using PiLp.norm_apply_le (toPlane z) 0
  have h1 : |(z.2 : ℝ)| ≤ ‖toPlane z‖ := by
    simpa [toPlane, Real.norm_eq_abs] using PiLp.norm_apply_le (toPlane z) 1
  have hmax : max |(z.1 : ℝ)| |(z.2 : ℝ)| ≤ ‖toPlane z‖ := max_le h0 h1
  simpa using hmax

theorem geoSet_comm {ω : Config} (u v : ℤ × ℤ) : geoSet ω u v = geoSet ω v u := by
  ext z
  constructor
  · rintro ⟨p, hp, hz⟩
    refine ⟨p.reverse, ?_, ?_⟩
    · change walkCost ω p.reverse = passageTime ω v u
      calc
        walkCost ω p.reverse = walkCost ω p := AhlbergHoffman.R413.walkCost_reverse ω p
        _ = passageTime ω u v := hp
        _ = passageTime ω v u := AhlbergHoffman.Shape.passageTime_symm ω u v
    · simpa using hz
  · rintro ⟨p, hp, hz⟩
    refine ⟨p.reverse, ?_, ?_⟩
    · change walkCost ω p.reverse = passageTime ω u v
      calc
        walkCost ω p.reverse = walkCost ω p := AhlbergHoffman.R413.walkCost_reverse ω p
        _ = passageTime ω v u := hp
        _ = passageTime ω u v := AhlbergHoffman.Shape.passageTime_symm ω v u
    · simpa using hz

end AhlbergHoffman.A2.PartC
