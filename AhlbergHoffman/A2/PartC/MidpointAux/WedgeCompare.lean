/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Wedge
public import AhlbergHoffman.A2.PartC.WedgeAux.Sides
public import AhlbergHoffman.A2.PartC.WedgeAux.Additivity

/-! # Comparing rooted wedges with common boundary rays -/

@[expose] public section

namespace AhlbergHoffman.A2.PartC

/-- Once the two boundary rays and their counterclockwise order are fixed, wedge membership does not
depend on which valid exterior ray is used. -/
theorem mem_wedge_iff_of_exterior_change {ω : Config} {x : ℤ × ℤ}
    {Rm Rp E₁ E₂ : ℕ → ℤ × ℤ} (hω : IsMetricConfig ω)
    (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x)
    (hE₁ : E₁ ∈ rays ω x) (hE₂ : E₂ ∈ rays ω x)
    (hext₁ : EndsCCW Rp E₁ Rm) (hext₂ : EndsCCW Rp E₂ Rm) (z : ℤ × ℤ) :
    z ∈ wedge Rm Rp E₁ hω hRm hRp hE₁ (Or.inr hext₁) ↔
      z ∈ wedge Rm Rp E₂ hω hRm hRp hE₂ (Or.inr hext₂) := by
  rw [mem_wedge_iff_of_endsCCW hω hRm hRp hE₁ hext₁,
    mem_wedge_iff_of_endsCCW hω hRm hRp hE₂ hext₂]

/-- A wedge between two intermediate rays lies in the wedge between the outer rays, when all
four rays have a common exterior reference and are in counterclockwise order. -/
theorem wedge_subset_of_two_intermediate_rays {ω : Config} {x : ℤ × ℤ}
    {R₀ R₁ R₂ R₃ E : ℕ → ℤ × ℤ} (hω : IsMetricConfig ω)
    (hR₀ : R₀ ∈ rays ω x) (hR₁ : R₁ ∈ rays ω x)
    (hR₂ : R₂ ∈ rays ω x) (hR₃ : R₃ ∈ rays ω x) (hE : E ∈ rays ω x)
    (h₀₁ : R₀ = R₁ ∨ EndsCCW R₁ E R₀)
    (h₁₂ : R₁ = R₂ ∨ EndsCCW R₂ E R₁)
    (h₂₃ : R₂ = R₃ ∨ EndsCCW R₃ E R₂)
    (h₁₃ : R₁ = R₃ ∨ EndsCCW R₃ E R₁)
    (h₀₃ : R₀ = R₃ ∨ EndsCCW R₃ E R₀) :
    wedge R₁ R₂ E hω hR₁ hR₂ hE h₁₂ ⊆ wedge R₀ R₃ E hω hR₀ hR₃ hE h₀₃ := by
  have houter := wedge_eq_union hω hR₀ hR₁ hR₃ hE h₀₁ h₁₃ h₀₃
  have hright := wedge_eq_union hω hR₁ hR₂ hR₃ hE h₁₂ h₂₃ h₁₃
  intro z hz
  rw [houter]
  right
  rw [hright]
  exact Or.inl hz

end AhlbergHoffman.A2.PartC
