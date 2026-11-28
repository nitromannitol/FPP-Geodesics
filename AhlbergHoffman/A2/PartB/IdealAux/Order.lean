/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.Selection
public import AhlbergHoffman.A2.PartB.TransferAux.CodeOrder

/-!
# The infimum in a refined cylinder cut at an exterior end

A lower bound for a set of rays remains a lower bound for any ray in its prefix closure.
Inside a cylinder avoiding the exterior ray, lexicographic order is exactly the exterior-cut
order. Consequently the measurable selection constructed in `Selection` is the infimum in
that cut order inside the fixed cylinder. This does not identify the first cylinder of a
whole canonical sector or prove compatibility between roots.
-/

@[expose] public section

open MeasureTheory Set
open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartB.Ideal

/-- Lexicographic lower bounds persist under approximation of every finite prefix. -/
theorem rayCode_le_of_prefix_lower_bounds {a h : ℕ → ℤ × ℤ}
    (C : Set (ℕ → ℤ × ℤ))
    (happrox : ∀ n, ∃ b ∈ C, AgreeUpTo b a n)
    (hlower : ∀ b ∈ C, rayCode h ≤ rayCode b) : rayCode h ≤ rayCode a := by
  by_contra hnot
  obtain ⟨k, hsame, hlt⟩ := (rayCode_lt_iff a h).mp (lt_of_not_ge hnot)
  obtain ⟨b, hbC, hba⟩ := happrox (k + 1)
  have hbh : rayCode b < rayCode h := by
    apply (rayCode_lt_iff b h).mpr
    refine ⟨k, fun j hj => ?_, ?_⟩
    · exact (turnDigit_eq_of_agree hba (by omega)).trans (hsame j hj)
    · rw [turnDigit_eq_of_agree hba (by omega)]
      exact hlt
  exact not_lt_of_ge (hlower b hbC) hbh

/-- The non-strict exterior-cut order of two rays in a refined cylinder is their code order. -/
theorem eq_or_endsCCW_iff_rayCode_le {ω : Config} (hω : IsMetricConfig ω)
    {x : ℤ × ℤ} {E a b : ℕ → ℤ × ℤ} {m : ℕ}
    (hE : E ∈ rays ω x) (ha : a ∈ rays ω x) (hb : b ∈ rays ω x)
    (hab : AgreeUpTo a b m) (hcut : ¬ AgreeUpTo a E m) :
    (a = b ∨ EndsCCW E a b) ↔ rayCode a ≤ rayCode b := by
  rw [Transfer.endsCCW_cylinder_iff_rayCode_lt hω hE ha hb hab hcut]
  constructor
  · rintro (rfl | hlt)
    · exact le_rfl
    · exact hlt.le
  · intro hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact Or.inl (eq_of_rayCode_eq (Glue.isRay_planar hω.1 ha.2).adj
        (Glue.isRay_planar hω.1 hb.2).adj (ha.1.trans hb.1.symm) heq)
    · exact Or.inr hlt

end AhlbergHoffman.A2.PartB.Ideal
