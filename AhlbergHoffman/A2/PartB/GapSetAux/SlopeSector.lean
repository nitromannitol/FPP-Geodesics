/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAux
public import AhlbergHoffman.A2.Surface.IsGap

/-!
# Slope localization of a complementary interval
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartB

/-- If a rotated reference slope belongs to `D`, a gap starting at a supporting slope ends no later
than that reference in counterclockwise order. -/
theorem gap_endpoint_before_reference {D : Set (Plane →L[ℝ] ℝ)}
    {a b u : Plane →L[ℝ] ℝ} (hab : IsGap D a b) (hu : u ∈ D)
    {μ : PlaneNorm} (ha : IsSupporting μ a) (hb : IsSupporting μ b)
    (huS : IsSupporting μ u) (hau : a ≠ u) :
    b = u ∨ SlopeCCW a b u := by
  rcases hab with ⟨_, _, habne, hno⟩
  by_cases hbu : b = u
  · exact Or.inl hbu
  · have horder := AhlbergHoffman.A2.PartA.slopeCCW_or_slopeCCW_of_supporting
      ha hb huS habne hbu hau
    rcases horder with h | h
    · exact Or.inr h
    · exact (hno u hu h).elim

end AhlbergHoffman.A2.PartB
