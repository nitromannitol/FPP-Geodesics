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
public import AhlbergHoffman.A2.Faces.Obligations.Colors.TieNullAux

/-!
# Tie offsets are negligible
Part II, Section 5.1 (tie lines are null; the null offsets of eq:face-area).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Tie offsets are negligible** (Part II, Section 5.1). For three potentials and a
finite list of vertices, the set of offsets `(s, t)` at which some vertex of the list has no strict winning colour
has Lebesgue measure zero. -/
theorem volume_offsetTies_eq_zero (φa φb φd : ℤ × ℤ → ℝ) (W : List (ℤ × ℤ)) :
    volume {p : ℝ × ℝ | ∃ w ∈ W,
      ¬ ∃ i : Fin 3, IsStrictColor (offsetScores φa φb φd p.1 p.2) i w} = 0 := by
  refine measure_mono_null (t := ⋃ w ∈ W, ({p : ℝ × ℝ | p.1 = φb w - φa w} ∪
      {p : ℝ × ℝ | p.2 = φa w - φd w} ∪ {p : ℝ × ℝ | p.1 + p.2 = φb w - φd w})) ?_ ?_
  · rintro p ⟨w, hw, hno⟩
    refine Set.mem_iUnion₂.2 ⟨w, hw, ?_⟩
    by_contra hnot
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq] at hnot
    obtain ⟨⟨h1, h2⟩, h3⟩ := hnot
    refine hno (tieNull_exists_strict_of_ne _ w ?_ ?_ ?_)
    · simp only [offsetScores_zero_apply, offsetScores_one_apply]
      intro h; exact h1 (by linarith)
    · simp only [offsetScores_one_apply, offsetScores_two_apply]
      intro h; exact h3 (by linarith)
    · simp only [offsetScores_zero_apply, offsetScores_two_apply]
      intro h; exact h2 (by linarith)
  · refine (measure_biUnion_null_iff (List.finite_toSet W).countable).2 fun w _ => ?_
    exact measure_union_null (measure_union_null (tieNull_volume_fst_eq _)
      (tieNull_volume_snd_eq _)) (tieNull_volume_add_eq _)

end AhlbergHoffman.A2.Faces
