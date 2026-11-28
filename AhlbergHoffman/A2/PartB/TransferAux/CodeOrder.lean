/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.WedgeAux.EndOrder
public import AhlbergHoffman.A2.Core.Wedge
public import AhlbergHoffman.Infra.Planar.TreeSides

/-!
# The end order inside a rooted ray cylinder

A reference ray which leaves a common finite prefix before the cylinder cannot lie between two
rays in that cylinder in the lexicographic ray-code order.
-/

@[expose] public section

open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartB.Transfer

theorem endsCCW_cylinder_iff_rayCode_lt
    {ω : Config} (hω : IsMetricConfig ω) {v : ℤ × ℤ}
    {E a b : ℕ → ℤ × ℤ} {m : ℕ}
    (hE : E ∈ rays ω v) (ha : a ∈ rays ω v) (hb : b ∈ rays ω v)
    (hab : AgreeUpTo a b m) (hcut : ¬ AgreeUpTo a E m) :
    EndsCCW E a b ↔ rayCode a < rayCode b := by
  by_cases heq : a = b
  · subst b
    constructor
    · intro h
      exact False.elim (h.not_swap h)
    · intro h
      exact (lt_irrefl _ h).elim
  · have hneEA : E ≠ a := by
      intro h
      subst E
      exact hcut (fun _ _ => rfl)
    have hneEB : E ≠ b := by
      intro h
      subst b
      exact hcut (fun i hi => hab i hi)
    have hcodeE : rayCode E ≠ rayCode a := by
      intro h
      apply hneEA
      exact eq_of_rayCode_eq (Glue.isRay_planar hω.1 hE.2).adj
        (Glue.isRay_planar hω.1 ha.2).adj (hE.1.trans ha.1.symm) h
    have hcodeEB : rayCode E ≠ rayCode b := by
      intro h
      apply hneEB
      exact eq_of_rayCode_eq (Glue.isRay_planar hω.1 hE.2).adj
        (Glue.isRay_planar hω.1 hb.2).adj (hE.1.trans hb.1.symm) h
    have hsameSide : rayCode E < rayCode a ↔ rayCode E < rayCode b := by
      constructor
      · intro hEa
        by_contra hEb
        have hbE : rayCode b < rayCode E :=
          lt_of_le_of_ne (le_of_not_gt hEb) (Ne.symm hcodeEB)
        have hprefix : ∀ i ≤ m, E i = b i :=
          eq_of_rayCode_mem_Icc
            (Glue.isRay_planar hω.1 hb.2).adj
            (Glue.isRay_planar hω.1 hE.2).adj
            (hE.1.trans hb.1.symm)
            (fun i hi => (hab i hi).symm)
            hbE.le hEa.le
        exact hcut (fun i hi => (hab i hi).trans (hprefix i hi).symm)
      · intro hEb
        by_contra hEa
        have haE : rayCode a < rayCode E :=
          lt_of_le_of_ne (le_of_not_gt hEa) (Ne.symm hcodeE)
        have hprefix : ∀ i ≤ m, E i = a i :=
          eq_of_rayCode_mem_Icc
            (Glue.isRay_planar hω.1 ha.2).adj
            (Glue.isRay_planar hω.1 hE.2).adj
            (hE.1.trans ha.1.symm)
            hab
            haE.le hEb.le
        exact hcut (fun i hi => (hprefix i hi).symm)
    rw [AhlbergHoffman.A2.PartC.endsCCW_iff_treeSBtw hω hE ha hb hneEA heq hneEB]
    rw [treeSBtw_iff_cyc, cyc_rotate]
    exact cyc_iff_lt_of hsameSide hcodeE hcodeEB

end AhlbergHoffman.A2.PartB.Transfer
