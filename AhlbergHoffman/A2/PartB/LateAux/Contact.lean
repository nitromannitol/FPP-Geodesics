/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.Sector
public import AhlbergHoffman.A2.Core.Metric

/-!
# Witness suffixes at actual contacts

The suffix operations in the late-witness lemma.
These statements do not assert the geometric existence of a contact. They
extract a class witness from an actual contact, and handle the separate case
where the witness coalesces with a reference.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartB.Late

/-- A witness avoiding a box containing a reference prefix cannot meet that prefix. -/
theorem contact_index_ge_of_avoids_prefix {H g : ℕ → ℤ × ℤ} {B M i k : ℕ}
    (hB : ∀ j < M, max |(H j).1| |(H j).2| ≤ (B : ℤ))
    (havoid : ∀ j, (B : ℤ) < max |(g j).1| |(g j).2|)
    (hcontact : g i = H k) : M ≤ k := by
  by_contra h
  have hb := hB k (Nat.lt_of_not_ge h)
  have ha := havoid i
  rw [hcontact] at ha
  exact (not_lt_of_ge hb) ha

end AhlbergHoffman.A2.PartB.Late
