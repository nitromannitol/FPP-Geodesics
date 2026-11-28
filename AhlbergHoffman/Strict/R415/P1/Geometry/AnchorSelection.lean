/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P1.Coding.RebaseRecord
public import AhlbergHoffman.Strict.R415.P1.Selection.FirstPair
import AhlbergHoffman.R418.Basic.Plane

/-! # Canonical selection of common vertex occurrences in bounded windows

This module proves the selection
and coding facts. The geometric nonemptiness is a separate step.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace AhlbergHoffman.Strict.R415.P1

def windowMeeting (a b c d : ℝ) (x : ParametrizedWalk × ParametrizedWalk) (i j : ℤ) : Prop :=
  a ≤ x.1.1.2 i ∧ x.1.1.2 i ≤ b ∧ c ≤ x.2.1.2 j ∧ x.2.1.2 j ≤ d ∧
    x.1.1.1 i = x.2.1.1 j

theorem finite_window_vertices (R : ParametrizedWalk) (a b : ℝ) :
    {i : ℤ | a ≤ R.1.2 i ∧ R.1.2 i ≤ b}.Finite := by
  apply (R.2.2.2.2.2.1 a b).subset
  intro i hi
  exact ⟨hi.2, hi.1.trans (clock_monotone R (by linarith : (i : ℝ) ≤ i + 1))⟩

theorem finite_windowMeeting (a b c d : ℝ) (x : ParametrizedWalk × ParametrizedWalk) :
    {p : ℤ × ℤ | windowMeeting a b c d x p.1 p.2}.Finite :=
  ((finite_window_vertices x.1 a b).prod (finite_window_vertices x.2 c d)).subset
    (fun _ h => ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2.1⟩⟩)

abbrev WindowPair (a b c d : ℝ) :=
  {x : ParametrizedWalk × ParametrizedWalk // ∃ i j, windowMeeting a b c d x i j}

/-- This selector is defined on compatible inputs, with no made-up value in the empty case. -/
def canonicalWindowPair (a b c d : ℝ) : WindowPair a b c d → ℤ × ℤ :=
  firstPair (fun x i j => windowMeeting a b c d x.1 i j)
    (fun x => finite_windowMeeting a b c d x.1) (fun x => x.2)

theorem canonicalWindowPair_spec (a b c d : ℝ) (x : WindowPair a b c d) :
    FirstPair (windowMeeting a b c d x.1)
      (canonicalWindowPair a b c d x).1 (canonicalWindowPair a b c d x).2 :=
  firstPair_spec _ _ _ x

theorem canonicalWindowPair_eq_iff (a b c d : ℝ) (x : WindowPair a b c d) (p : ℤ × ℤ) :
    canonicalWindowPair a b c d x = p ↔ FirstPair (windowMeeting a b c d x.1) p.1 p.2 :=
  firstPair_eq_iff _ _ _ x p

end AhlbergHoffman.Strict.R415.P1
