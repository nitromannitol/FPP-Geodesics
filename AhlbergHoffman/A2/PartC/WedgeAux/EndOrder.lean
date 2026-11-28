/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.PartC.WedgeAux.EndOrder.LastVisits

/-! # The end order agrees with the planar order of the rooted geodesic tree -/

@[expose] public section

open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartC

/-- On the metric event, three distinct rays from a common root have their ends in counterclockwise order exactly
when they are in counterclockwise order in the plane tree they form. -/
theorem endsCCW_iff_treeSBtw {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {g₁ g₂ g₃ : ℕ → ℤ × ℤ} (h₁ : g₁ ∈ rays ω x) (h₂ : g₂ ∈ rays ω x) (h₃ : g₃ ∈ rays ω x)
    (h₁₂ : g₁ ≠ g₂) (h₂₃ : g₂ ≠ g₃) (h₁₃ : g₁ ≠ g₃) :
    EndsCCW g₁ g₂ g₃ ↔ TreeSBtw g₁ g₂ g₃ := by
  have hr₁ := Glue.isRay_planar hω.1 h₁.2
  have hr₂ := Glue.isRay_planar hω.1 h₂.2
  have hr₃ := Glue.isRay_planar hω.1 h₃.2
  have ht₁₂ := Glue.treeLike_of_mem_rays hω.2.2 h₁ h₂
  have ht₂₃ := Glue.treeLike_of_mem_rays hω.2.2 h₂ h₃
  have ht₁₃ := Glue.treeLike_of_mem_rays hω.2.2 h₁ h₃
  have h₂₀ : g₂ 0 = g₁ 0 := h₂.1.trans h₁.1.symm
  have h₃₀ : g₃ 0 = g₁ 0 := h₃.1.trans h₁.1.symm
  constructor
  · intro h
    rcases treeSBtw_or_swap hr₁ hr₂ hr₃ h₂₀ h₃₀ h₁₂ h₂₃ h₁₃ with ht | ht
    · exact ht
    · exact False.elim (h.not_swap (endsCCW_of_treeSBtw hr₁ hr₃ hr₂ h₃₀ h₂₀ ht₁₃
        (treeLike_symm ht₂₃) ht₁₂ h₁₂ h₁₃ h₂₃.symm ht))
  · exact endsCCW_of_treeSBtw hr₁ hr₂ hr₃ h₂₀ h₃₀ ht₁₂ ht₂₃ ht₁₃ h₁₃ h₁₂ h₂₃

end AhlbergHoffman.A2.PartC
