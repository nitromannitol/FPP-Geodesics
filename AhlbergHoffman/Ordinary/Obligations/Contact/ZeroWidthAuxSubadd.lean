/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Infra.Shape.Radial
public import AhlbergHoffman.Ordinary.Core.Terminal

/-!
# Zero width on every row: the triangle step for widths

Source: Part I, Section 8 ("`W_r(a, b) ≤ W_r(a, c) + W_r(b, c) = 0`").

The differences `T(x, z) - T(y, z)` are bounded by `T(x, y)`; hence if the limsup and the liminf of the differences
of `x` against `c` agree, and likewise for `y` against `c`, then the differences converge along the terminal filter
and the limsup and the liminf of the differences of `x` against `y` agree as well.
-/

@[expose] public section

open Filter Topology

namespace AhlbergHoffman.Ordinary.ZeroWidthAux

/-- The passage-time difference of two sites at any terminal is bounded by the passage time between the sites. -/
theorem abs_diff_le (ω : Config) (x y z : ℤ × ℤ) :
    |(passageTime ω x z : ℝ) - passageTime ω y z| ≤ passageTime ω x y := by
  have h1 : (passageTime ω x z : ℝ) ≤ passageTime ω x y + passageTime ω y z := by
    exact_mod_cast Shape.passageTime_triangle ω x y z
  have h2 : (passageTime ω y z : ℝ) ≤ passageTime ω x y + passageTime ω x z := by
    have := Shape.passageTime_triangle ω y x z
    rw [Shape.passageTime_symm ω y x] at this
    exact_mod_cast this
  rw [abs_le]
  constructor <;> linarith

/-- The differences are bounded above along every filter. -/
theorem isBoundedUnder_le_diff (ω : Config) (x y : ℤ × ℤ) (l : Filter (ℤ × ℤ)) :
    IsBoundedUnder (· ≤ ·) l (fun z : ℤ × ℤ => (passageTime ω x z : ℝ) - passageTime ω y z) :=
  isBoundedUnder_of ⟨passageTime ω x y, fun z => (le_abs_self _).trans (abs_diff_le ω x y z)⟩

/-- The differences are bounded below along every filter. -/
theorem isBoundedUnder_ge_diff (ω : Config) (x y : ℤ × ℤ) (l : Filter (ℤ × ℤ)) :
    IsBoundedUnder (· ≥ ·) l (fun z : ℤ × ℤ => (passageTime ω x z : ℝ) - passageTime ω y z) := by
  refine isBoundedUnder_of ⟨-(passageTime ω x y : ℝ), fun z => ?_⟩
  have := abs_diff_le ω x y z
  rw [abs_le] at this
  exact this.1

/-- The liminf of the differences is at most their limsup. -/
theorem liminf_le_limsup_diff (ω : Config) (x y : ℤ × ℤ) (l : Filter (ℤ × ℤ)) [l.NeBot] :
    Filter.liminf (fun z : ℤ × ℤ => (passageTime ω x z : ℝ) - passageTime ω y z) l ≤
      Filter.limsup (fun z : ℤ × ℤ => (passageTime ω x z : ℝ) - passageTime ω y z) l :=
  Filter.liminf_le_limsup (isBoundedUnder_le_diff ω x y l) (isBoundedUnder_ge_diff ω x y l)

/-- If the limsup and the liminf of the differences against `c` agree for `x` and for `y`, they agree for the
differences of `x` against `y` (the width triangle inequality at width zero). -/
theorem limsup_eq_liminf_of_forall_eq (ω : Config) (l : Filter (ℤ × ℤ)) [l.NeBot] (x y c : ℤ × ℤ)
    (hx : Filter.limsup (fun z : ℤ × ℤ => (passageTime ω x z : ℝ) - passageTime ω c z) l =
      Filter.liminf (fun z : ℤ × ℤ => (passageTime ω x z : ℝ) - passageTime ω c z) l)
    (hy : Filter.limsup (fun z : ℤ × ℤ => (passageTime ω y z : ℝ) - passageTime ω c z) l =
      Filter.liminf (fun z : ℤ × ℤ => (passageTime ω y z : ℝ) - passageTime ω c z) l) :
    Filter.limsup (fun z : ℤ × ℤ => (passageTime ω x z : ℝ) - passageTime ω y z) l =
      Filter.liminf (fun z : ℤ × ℤ => (passageTime ω x z : ℝ) - passageTime ω y z) l := by
  have hX : Tendsto (fun z : ℤ × ℤ => (passageTime ω x z : ℝ) - passageTime ω c z) l
      (𝓝 (Filter.limsup (fun z : ℤ × ℤ => (passageTime ω x z : ℝ) - passageTime ω c z) l)) :=
    tendsto_of_liminf_eq_limsup hx.symm rfl (isBoundedUnder_le_diff ω x c l) (isBoundedUnder_ge_diff ω x c l)
  have hY : Tendsto (fun z : ℤ × ℤ => (passageTime ω y z : ℝ) - passageTime ω c z) l
      (𝓝 (Filter.limsup (fun z : ℤ × ℤ => (passageTime ω y z : ℝ) - passageTime ω c z) l)) :=
    tendsto_of_liminf_eq_limsup hy.symm rfl (isBoundedUnder_le_diff ω y c l) (isBoundedUnder_ge_diff ω y c l)
  have hXY : Tendsto (fun z : ℤ × ℤ => (passageTime ω x z : ℝ) - passageTime ω y z) l
      (𝓝 (Filter.limsup (fun z : ℤ × ℤ => (passageTime ω x z : ℝ) - passageTime ω c z) l -
        Filter.limsup (fun z : ℤ × ℤ => (passageTime ω y z : ℝ) - passageTime ω c z) l)) :=
    (hX.sub hY).congr fun z => by ring
  exact hXY.limsup_eq.trans hXY.liminf_eq.symm

end AhlbergHoffman.Ordinary.ZeroWidthAux
