/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartB.TransferAux.CodeOrder
public import AhlbergHoffman.A2.PartB.IdealAux.Covariance
public import AhlbergHoffman.A2.PartB.GapSetAux.CutOrder
public import AhlbergHoffman.A2.PartA.Obligations.RayBasics

/-!
# Prefix cylinders and the rooted end order

These proved bridges use finite geodesic uniqueness and the planar order already established
in Parts A--C. A cylinder avoiding the reference ray has its ordinary lexicographic order.
-/

@[expose] public section

open Set
open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartD

/-- Two members of one prefix cylinder agree through its last prescribed vertex. -/
theorem cutCylinder_agreeUpTo {ω : Config} {v : ℤ × ℤ} {P : List (ℤ × ℤ)}
    {a b : ℕ → ℤ × ℤ} (ha : a ∈ cyl ω v P) (hb : b ∈ cyl ω v P) :
    AgreeUpTo a b P.length := by
  intro i hi
  cases i with
  | zero => exact ha.1.1.trans hb.1.1.symm
  | succ i => exact (ha.2 i (by omega)).trans (hb.2 i (by omega)).symm

/-- Avoiding the reference prefix is exactly the prefix exclusion needed by the tree order. -/
theorem cutCylinder_not_agreeUpTo {ω : Config} {v : ℤ × ℤ} {P : List (ℤ × ℤ)}
    {E a : ℕ → ℤ × ℤ} (hP : P ≠ pathPrefix E P.length)
    (ha : a ∈ cyl ω v P) : ¬ AgreeUpTo a E P.length := by
  intro hag
  apply hP
  apply List.ext_getElem
  · simp only [pathPrefix, List.length_map, List.length_range]
  · intro i hi hi'
    simp only [pathPrefix, List.getElem_map, List.getElem_range]
    exact (ha.2 i hi).symm.trans (hag (i + 1) (by omega))

/-- The reference ray cannot belong to a cylinder whose prefix differs from its prefix. -/
theorem cutCylinder_ne_cut {ω : Config} {v : ℤ × ℤ} {P : List (ℤ × ℤ)}
    {E a : ℕ → ℤ × ℤ} (hP : P ≠ pathPrefix E P.length)
    (ha : a ∈ cyl ω v P) : a ≠ E := by
  rintro rfl
  exact cutCylinder_not_agreeUpTo hP ha (fun _ _ => rfl)

/-- At a fixed root distinct metric geodesic rays have distinct planar codes. -/
theorem cutCylinder_rayCode_ne {ω : Config} (hω : IsMetricConfig ω) {v : ℤ × ℤ}
    {a b : ℕ → ℤ × ℤ} (ha : a ∈ rays ω v) (hb : b ∈ rays ω v) (hne : a ≠ b) :
    rayCode a ≠ rayCode b := by
  intro he
  exact hne (eq_of_rayCode_eq (Glue.isRay_planar hω.1 ha.2).adj
    (Glue.isRay_planar hω.1 hb.2).adj (ha.1.trans hb.1.symm) he)

/-- On a cylinder avoiding the cut, the end order is the ordinary code order. -/
theorem cutCylinder_endsLE_iff_rayCode_le {ω : Config} (hω : IsMetricConfig ω)
    {v : ℤ × ℤ} {E : ℕ → ℤ × ℤ} (hE : E ∈ rays ω v) {P : List (ℤ × ℤ)}
    (hP : P ≠ pathPrefix E P.length) {a b : ℕ → ℤ × ℤ}
    (ha : a ∈ cyl ω v P) (hb : b ∈ cyl ω v P) :
    EndsLE E a b ↔ rayCode a ≤ rayCode b := by
  rw [EndsLE, PartB.Ideal.coalesce_iff_eq_of_mem_rays hω ha.1 hb.1,
    PartB.Ideal.coalesce_iff_eq_of_mem_rays hω ha.1 hE,
    PartB.Transfer.endsCCW_cylinder_iff_rayCode_lt hω hE ha.1 hb.1
      (cutCylinder_agreeUpTo ha hb) (cutCylinder_not_agreeUpTo hP ha)]
  simp only [cutCylinder_ne_cut hP ha, false_or]
  constructor
  · rintro (rfl | h)
    · exact le_rfl
    · exact h.le
  · intro h
    rcases h.eq_or_lt with he | hlt
    · exact Or.inl (eq_of_rayCode_eq (Glue.isRay_planar hω.1 ha.1.2).adj
        (Glue.isRay_planar hω.1 hb.1.2).adj (ha.1.1.trans hb.1.1.symm) he)
    · exact Or.inr hlt

end AhlbergHoffman.A2.PartD
