/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Calibration

/-!
# Three strict colours at one offset give positive area
Part II, Section 5.3 (a face with three strict colours persists for an open set of offsets); Part IV, Section 4.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Three strict colours at one offset give positive area** (Part II, Section 5.3). If at some
offset `(s, t)` the vertices of the face listed by `W` carry strict winners of all three colours, then the area
of such offsets is positive: the condition is open in `(s, t)`. -/
theorem faceArea_pos_of_hasThreeStrictColors (φa φb φd : ℤ × ℤ → ℝ) (W : List (ℤ × ℤ)) (s t : ℝ)
    (h : HasThreeStrictColors (offsetScores φa φb φd s t) W) :
    0 < faceArea φa φb φd W := by
  have hcont : ∀ (j : Fin 3) (w : ℤ × ℤ),
      Continuous fun p : ℝ × ℝ => offsetScores φa φb φd p.1 p.2 j w := by
    intro j w
    fin_cases j
    · simp only [Fin.zero_eta, offsetScores_zero_apply]
      exact continuous_const
    · simp only [Fin.mk_one, offsetScores_one_apply]
      exact continuous_const.sub continuous_fst
    · simp only [Fin.reduceFinMk, offsetScores_two_apply]
      exact continuous_const.add continuous_snd
  have hopen : IsOpen {p : ℝ × ℝ | HasThreeStrictColors (offsetScores φa φb φd p.1 p.2) W} := by
    have heq : {p : ℝ × ℝ | HasThreeStrictColors (offsetScores φa φb φd p.1 p.2) W} =
        ⋂ i : Fin 3, ⋃ w ∈ W, ⋂ j ∈ ({j : Fin 3 | j ≠ i} : Set (Fin 3)),
          {p : ℝ × ℝ | offsetScores φa φb φd p.1 p.2 j w < offsetScores φa φb φd p.1 p.2 i w} := by
      ext p
      simp [HasThreeStrictColors, IsStrictColor]
    rw [heq]
    refine isOpen_iInter_of_finite fun i => ?_
    refine isOpen_biUnion fun w _ => ?_
    exact (Set.toFinite _).isOpen_biInter fun j _ => isOpen_lt (hcont j w) (hcont i w)
  exact hopen.measure_pos volume ⟨(s, t), h⟩

end AhlbergHoffman.A2.Faces
