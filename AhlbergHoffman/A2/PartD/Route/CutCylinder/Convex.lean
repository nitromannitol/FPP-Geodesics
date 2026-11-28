/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.CutCylinder.OrderAux
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Order

/-!
# Convexity of cylinders avoiding the cut

The order-convexity of cut-avoiding cylinders, used in the endpoint-flow lemma. The rooted tree-code interval property
supplies the common prefix directly, including all equality cases of the end order.
-/

@[expose] public section

open Set
open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartD

theorem mem_cyl_of_endsLE_proof {ω : Config} (hω : IsMetricConfig ω) {v : ℤ × ℤ}
    {E : ℕ → ℤ × ℤ} (hE : E ∈ rays ω v) {P : List (ℤ × ℤ)}
    (hP : P ≠ pathPrefix E P.length) {g₁ g₂ g : ℕ → ℤ × ℤ}
    (h₁ : g₁ ∈ cyl ω v P) (h₂ : g₂ ∈ cyl ω v P)
    (hg : g ∈ rays ω v) (h₁g : EndsLE E g₁ g) (hg₂ : EndsLE E g g₂) :
    g ∈ cyl ω v P := by
  rcases h₁g with hc | hc | hleft
  · have he := eq_of_coalesce_of_mem_rays hω h₁.1 hg hc
    exact he ▸ h₁
  · exact (cutCylinder_ne_cut hP h₁
      (eq_of_coalesce_of_mem_rays hω h₁.1 hE hc)).elim
  rcases hg₂ with hc | hc | hright
  · have he := eq_of_coalesce_of_mem_rays hω hg h₂.1 hc
    exact he.symm ▸ h₂
  · have he := eq_of_coalesce_of_mem_rays hω hg hE hc
    subst g
    exact (PartA.not_endsCCW_same hleft).elim
  have h₁₂ : EndsCCW E g₁ g₂ := PartB.GapSetAux.endsCCW_cut_trans hω hE h₁.1 hg h₂.1
    hleft hright
  have hcode₁₂ : rayCode g₁ < rayCode g₂ :=
    (PartB.Transfer.endsCCW_cylinder_iff_rayCode_lt hω hE h₁.1 h₂.1
      (cutCylinder_agreeUpTo h₁ h₂) (cutCylinder_not_agreeUpTo hP h₁)).1 h₁₂
  have hbetween := (PartB.Ideal.endsCCW_iff_treeSBtw_of_mem_rays hω h₁.1 hg h₂.1).1
    (PartB.Transfer.endsCCW_trans_at_cut hleft hright)
  have hcodes : rayCode g₁ ≤ rayCode g ∧ rayCode g ≤ rayCode g₂ := by
    rcases hbetween with ⟨hl, hr⟩ | ⟨_, hrev⟩ | ⟨hrev, _⟩
    · exact ⟨hl.le, hr.le⟩
    · exact (lt_asymm hcode₁₂ hrev).elim
    · exact (lt_asymm hcode₁₂ hrev).elim
  have hpref := eq_of_rayCode_mem_Icc (Glue.isRay_planar hω.1 h₁.1.2).adj
    (Glue.isRay_planar hω.1 hg.2).adj
    (hg.1.trans h₁.1.1.symm) (cutCylinder_agreeUpTo h₁ h₂) hcodes.1 hcodes.2
  exact ⟨hg, fun i hi => (hpref (i + 1) (by omega)).trans (h₁.2 i hi)⟩

end AhlbergHoffman.A2.PartD
