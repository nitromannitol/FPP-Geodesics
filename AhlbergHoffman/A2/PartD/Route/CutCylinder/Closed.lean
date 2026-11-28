/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.CutCylinder.ClosedAux

/-!
# Closed rooted intervals away from the reference end

The final assertion of the order-convexity lemma for cut-avoiding cylinders. On the rooted ray space the interval
is the closed code interval of the ray-code order. Equal endpoints give a singleton, and the
reference ray is excluded explicitly before applying the code comparison.
-/

@[expose] public section

open Set
open AhlbergHoffman.Planar
open AhlbergHoffman.A2.PartB.GapSetAux

namespace AhlbergHoffman.A2.PartD

theorem isClosed_rootedInterval_proof {ω : Config} (hω : IsMetricConfig ω) {v : ℤ × ℤ}
    {E : ℕ → ℤ × ℤ} (hE : E ∈ rays ω v) {g₁ g₂ : ℕ → ℤ × ℤ}
    (h₁ : g₁ ∈ rays ω v) (h₂ : g₂ ∈ rays ω v) (h₁₂ : EndsLE E g₁ g₂)
    (hne : g₁ ≠ E) :
    IsClosed {g | g ∈ rays ω v ∧ EndsLE E g₁ g ∧ EndsLE E g g₂} := by
  have h₂E : g₂ ≠ E := fun he =>
    cutCylinder_not_endsLE_cut hω hE h₁ hne (he ▸ h₁₂)
  rw [cutCylinder_rootedInterval_eq_codeIcc hω hE h₁ h₂ hne h₂E]
  by_cases heq : g₁ = g₂
  · subst g₂
    have hsingle : rays ω v ∩ cutRayCodeIcc E g₁ g₁ = {g₁} := by
      ext g
      constructor
      · rintro ⟨hg, hIcc⟩
        have hcode : rayCode g = rayCode g₁ :=
          cutRayCode_eq_iff.mp (le_antisymm hIcc.2 hIcc.1)
        exact mem_singleton_iff.mpr (eq_of_rayCode_eq
          (Glue.isRay_planar hω.1 hg.2).adj (Glue.isRay_planar hω.1 h₁.2).adj
          (hg.1.trans h₁.1.symm) hcode)
      · intro hg
        have he : g = g₁ := mem_singleton_iff.mp hg
        subst g
        exact ⟨h₁, le_rfl, le_rfl⟩
    rw [hsingle]
    exact isClosed_singleton
  · have hcodele := (cutCylinder_endsLE_iff_cutRayCode_le hω hE h₁ h₂ hne h₂E).1 h₁₂
    have hcodene : cutRayCode E g₁ ≠ cutRayCode E g₂ := fun he =>
      cutCylinder_rayCode_ne hω h₁ h₂ heq (cutRayCode_eq_iff.mp he)
    exact (PartA.isCompact_rays ω v).isClosed.inter
      (isClosed_cutRayCodeIcc (cutCylinder_rayCode_ne hω hE h₁ hne.symm)
        (cutCylinder_rayCode_ne hω hE h₂ h₂E.symm) (lt_of_le_of_ne hcodele hcodene))

end AhlbergHoffman.A2.PartD
