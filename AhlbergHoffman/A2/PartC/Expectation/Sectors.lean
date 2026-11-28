/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Obligations.Wedge
public import AhlbergHoffman.A2.PartC.Barrier.EndIntervals

/-! # The six wedges in the expectation argument

The six ordered boundary rays are the outer lower, canonical lower, inner
lower, inner upper, canonical upper, and outer upper rays. The first five
wedges use one common exterior ray. The back wedge uses the inner lower
ray as its exterior reference. These are closed covers, so membership on
a shared boundary is allowed.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartC

theorem expectation_front_back_cover {ω : Config} (hω : IsMetricConfig ω)
    {x : ℤ × ℤ} {R : Fin 6 → ℕ → ℤ × ℤ} (hR : ∀ i, R i ∈ rays ω x)
    {E : ℕ → ℤ × ℤ} (hE : E ∈ rays ω x)
    (hord : ∀ i j : Fin 6, i < j → EndsCCW (R j) E (R i)) :
    wedge (R 0) (R 5) E hω (hR 0) (hR 5) hE (Or.inr (hord 0 5 (by decide))) ∪
      wedge (R 5) (R 0) (R 2) hω (hR 5) (hR 0) (hR 2)
        (Or.inr (Barrier.endsCCW_middle_of_chain hω hE (hR 0) (hR 2) (hR 5)
          (hord 0 2 (by decide)).rotate (hord 2 5 (by decide)).rotate)) = univ := by
  have hmid : EndsCCW (R 0) (R 2) (R 5) :=
    Barrier.endsCCW_middle_of_chain hω hE (hR 0) (hR 2) (hR 5)
      (hord 0 2 (by decide)).rotate (hord 2 5 (by decide)).rotate
  have hfront := wedge_eq_union hω (hR 0) (hR 2) (hR 5) hE
    (Or.inr (hord 0 2 (by decide))) (Or.inr (hord 2 5 (by decide)))
    (Or.inr (hord 0 5 (by decide)))
  have hleft := wedge_eq_of_exterior hω (hR 0) (hR 2) (hR 5) hE hmid.rotate
    (hord 0 2 (by decide))
  have hright := wedge_eq_of_exterior hω (hR 2) (hR 5) (hR 0) hE hmid.rotate.rotate
    (hord 2 5 (by decide))
  rw [hfront, ← hleft, ← hright]
  exact three_wedges_cover hω (hR 0) (hR 2) (hR 5) hmid

end AhlbergHoffman.A2.PartC
