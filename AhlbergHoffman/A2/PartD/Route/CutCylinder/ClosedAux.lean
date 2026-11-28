/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.CutCylinder.OrderAux

/-!
# Comparing the cut order with cut ray codes

The code convention puts the reference ray last, while the end order
puts it first. The comparisons below exclude it explicitly; a rooted interval
with both endpoints distinct from the reference excludes it in either convention.
-/

@[expose] public section

open Set
open AhlbergHoffman.Planar
open AhlbergHoffman.A2.PartB.GapSetAux

namespace AhlbergHoffman.A2.PartD

/-- The cut ray is not above any different rooted ray in the end order. -/
theorem cutCylinder_not_endsLE_cut {ω : Config} (hω : IsMetricConfig ω) {v : ℤ × ℤ}
    {E a : ℕ → ℤ × ℤ} (hE : E ∈ rays ω v) (ha : a ∈ rays ω v) (haE : a ≠ E) :
    ¬ EndsLE E a E := by
  rw [EndsLE, PartB.Ideal.coalesce_iff_eq_of_mem_rays hω ha hE]
  rintro (he | he | he)
  · exact haE he
  · exact haE he
  · exact PartA.not_endsCCW_same he

/-- The reference has the greatest cut code, strictly above every other code. -/
theorem cutCylinder_cutRayCode_lt_reference {E g : ℕ → ℤ × ℤ}
    (hEg : rayCode E ≠ rayCode g) : cutRayCode E g < cutRayCode E E := by
  have hee : ¬ rayCode E < rayCode E := lt_irrefl _
  by_cases heg : rayCode E < rayCode g
  · simp [cutRayCode, heg, hee, Prod.Lex.toLex_lt_toLex]
  · have hge : rayCode g < rayCode E :=
      lt_of_le_of_ne (le_of_not_gt heg) hEg.symm
    simp [cutRayCode, heg, hee, Prod.Lex.toLex_lt_toLex, hge]

/-- Away from the reference ray, the two conventions for the cut order coincide. -/
theorem cutCylinder_endsLE_iff_cutRayCode_le {ω : Config} (hω : IsMetricConfig ω)
    {v : ℤ × ℤ} {E a b : ℕ → ℤ × ℤ} (hE : E ∈ rays ω v)
    (ha : a ∈ rays ω v) (hb : b ∈ rays ω v) (haE : a ≠ E) (hbE : b ≠ E) :
    EndsLE E a b ↔ cutRayCode E a ≤ cutRayCode E b := by
  rw [EndsLE, PartB.Ideal.coalesce_iff_eq_of_mem_rays hω ha hb,
    PartB.Ideal.coalesce_iff_eq_of_mem_rays hω ha hE]
  simp only [haE, false_or]
  by_cases hab : a = b
  · subst b
    simp only [true_or, le_refl]
  · have hEa := cutCylinder_rayCode_ne hω hE ha haE.symm
    have hEb := cutCylinder_rayCode_ne hω hE hb hbE.symm
    have hAb := cutCylinder_rayCode_ne hω ha hb hab
    rw [endsCCW_iff_cutRayCode_lt hω hE ha hb hEa hEb hAb]
    simp only [hab, false_or]
    constructor
    · exact le_of_lt
    · intro hle
      exact lt_of_le_of_ne hle (fun he => hAb (cutRayCode_eq_iff.mp he))

/-- A rooted interval away from the cut is precisely the corresponding code interval. -/
theorem cutCylinder_rootedInterval_eq_codeIcc {ω : Config} (hω : IsMetricConfig ω)
    {v : ℤ × ℤ} {E a b : ℕ → ℤ × ℤ} (hE : E ∈ rays ω v)
    (ha : a ∈ rays ω v) (hb : b ∈ rays ω v) (haE : a ≠ E) (hbE : b ≠ E) :
    {g | g ∈ rays ω v ∧ EndsLE E a g ∧ EndsLE E g b} =
      rays ω v ∩ cutRayCodeIcc E a b := by
  ext g
  by_cases hg : g ∈ rays ω v
  · by_cases hgE : g = E
    · subst g
      have hleft := cutCylinder_not_endsLE_cut hω hE ha haE
      have hright : ¬ cutRayCode E E ≤ cutRayCode E b :=
        not_le_of_gt (cutCylinder_cutRayCode_lt_reference
          (cutCylinder_rayCode_ne hω hE hb hbE.symm))
      simp only [mem_ofPred_eq, mem_inter_iff, hg, hleft, false_and,
        cutRayCodeIcc, hright, and_false]
    · simp only [mem_ofPred_eq, mem_inter_iff, cutRayCodeIcc, hg, true_and,
        cutCylinder_endsLE_iff_cutRayCode_le hω hE ha hg haE hgE,
        cutCylinder_endsLE_iff_cutRayCode_le hω hE hg hb hgE hbE]
  · simp only [mem_ofPred_eq, mem_inter_iff, hg, false_and]

end AhlbergHoffman.A2.PartD
