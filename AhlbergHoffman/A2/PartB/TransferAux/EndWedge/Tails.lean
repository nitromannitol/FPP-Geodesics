/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Wedge
public import AhlbergHoffman.A2.PartA.EndOrderAux

/-!
# Tails of rays in the complement of a wedge curve

These pathwise results allow the root of the third ray to differ from the root
of the wedge. Finite intersections put its tail off the curve, and consecutive
unit edges keep that tail in one connected component of the complement.
No identification of that component with the circular order of ends is used.
-/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.A2.PartB.Transfer

/-- A ray eventually avoids every ray with which it does not coalesce, even
when the two roots differ. -/
theorem eventually_notMem_range_of_not_coalesce {ω : Config} (hω : IsMetricConfig ω)
    {v x : ℤ × ℤ} {a k : ℕ → ℤ × ℤ}
    (ha : a ∈ rays ω v) (hk : k ∈ rays ω x) (hnc : ¬ Coalesce k a) :
    ∀ᶠ j in atTop, k j ∉ range a := by
  have hfin := PartA.finite_range_inter_of_not_coalesce hω
    (show k ∈ rays ω (k 0) from hk.1.symm ▸ hk)
    (show a ∈ rays ω (a 0) from ha.1.symm ▸ ha) hnc
  have hinj := R418.isRay_injective_of_pos hω.1 hk.2
  have hindices : {j | k j ∈ range k ∩ range a}.Finite := hfin.preimage hinj.injOn
  obtain ⟨M, hM⟩ := hindices.bddAbove
  filter_upwards [eventually_gt_atTop M] with j hj hja
  exact (not_le_of_gt hj) (hM ⟨⟨j, rfl⟩, hja⟩)

end AhlbergHoffman.A2.PartB.Transfer
