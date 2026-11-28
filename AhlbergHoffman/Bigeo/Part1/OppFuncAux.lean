/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core

/-!
# Part 1 opposite-functional helpers

Passage times add along a bigeodesic through its base point.
-/

@[expose] public section

namespace AhlbergHoffman.Bigeo.Part1

/-- On a bigeodesic, `T(g(-j), g 0) + T(g 0, g i) = T(g(-j), g i)`. -/
theorem passageTime_bigeodesic_add {ω : Config} {g : ℤ → ℤ × ℤ} (hg : IsBigeodesic ω g)
    (i j : ℕ) :
    (passageTime ω (g (-(j : ℤ))) (g i) : ℝ) =
      passageTime ω (g (-(j : ℤ))) (g 0) + passageTime ω (g 0) (g i) := by
  have hr : (fun k : ℕ => g (-(j : ℤ) + k)) ∈ rays ω (g (-(j : ℤ))) :=
    ⟨by simp, hg _⟩
  have h := R418.passageTime_ray_add hr (i := 0) (j := j) (k := j + i) (Nat.zero_le _)
    (Nat.le_add_right _ _)
  have e1 : (-(j : ℤ) + ((j : ℕ) : ℤ)) = 0 := by simp
  have e2 : (-(j : ℤ) + ((j + i : ℕ) : ℤ)) = (i : ℤ) := by push_cast; ring
  simpa [e1, e2] using h

end AhlbergHoffman.Bigeo.Part1
