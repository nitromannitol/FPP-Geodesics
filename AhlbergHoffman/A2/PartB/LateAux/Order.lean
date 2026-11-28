/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Wedge
public import AhlbergHoffman.A2.PartA.EndOrderAuxMain

/-!
# Comparing a reference to its rotated representative by cyclic order

A deterministic comparison step for the late-witness lemma. Given a third distinct end, two
rooted rays coincide if neither cyclic order is possible. Thus an application
of the cyclic-order statement to repeated slopes can compare the rotated reference without
assuming the uniqueness of canonical families.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartB.Late

theorem eq_of_no_cyclic_orders {ω : Config} (hω : IsMetricConfig ω)
    {x : ℤ × ℤ} {L U H : ℕ → ℤ × ℤ}
    (hL : L ∈ rays ω x) (hU : U ∈ rays ω x) (hH : H ∈ rays ω x)
    (hLU : ¬ Coalesce L U) (hLH : ¬ Coalesce L H)
    (horder : ¬ EndsCCW L U H) (horder' : ¬ EndsCCW L H U) : U = H := by
  by_contra hne
  have hUH : ¬ Coalesce U H := fun hc => hne (eq_of_coalesce_of_mem_rays hω hU hH hc)
  have hL' : L ∈ rays ω (L 0) := by rwa [hL.1]
  have hU' : U ∈ rays ω (U 0) := by rwa [hU.1]
  have hH' : H ∈ rays ω (H 0) := by rwa [hH.1]
  rcases PartA.endsCCW_or_endsCCW_of_finite_intersections
    (Glue.isRay_planar hω.1 hL.2) (Glue.isRay_planar hω.1 hU.2)
    (Glue.isRay_planar hω.1 hH.2)
    (PartA.finite_range_inter_of_not_coalesce hω hL' hU' hLU)
    (PartA.finite_range_inter_of_not_coalesce hω hU' hH' hUH)
    (PartA.finite_range_inter_of_not_coalesce hω hL' hH' hLH) with h | h
  · exact horder h
  · exact horder' h

end AhlbergHoffman.A2.PartB.Late
