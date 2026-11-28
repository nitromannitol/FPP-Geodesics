/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.Obligations.Variation

/-!
# Variation of Busemann values along a counterclockwise list of rays

A pathwise estimate on the metric event: for a finite list of rays in counterclockwise order of ends,
the sum of the absolute consecutive differences of their Busemann values at a pair `(x, y)` is at most
`4 T(x, y)`. It follows from the cyclic estimate `sum_abs_busemann_sub_le` by discarding the
nonnegative closing term.
-/

public section

open Finset

namespace AhlbergHoffman.A2.Prescribed

/-- The consecutive variation of the Busemann values along the list `q 0, …, q m` of rays is at most
`4 T(x, y)` once every three distinct list entries, in list order, are in counterclockwise order of ends
(the cyclic closing term of `sum_abs_busemann_sub_le` is dropped). -/
theorem monotoneVariation_sum_range_le {ω : Config} (hω : IsMetricConfig ω)
    {g : ℕ → ℕ → ℤ × ℤ} {B : ℕ → ℤ × ℤ → ℤ × ℤ → ℝ}
    (hg : ∀ n, g n ∈ rays ω (g n 0)) (hB : ∀ n, IsBusemann ω (g n) (B n))
    (m : ℕ) (q : ℕ → ℕ)
    (hccw : ∀ i j l : ℕ, i < j → j < l → l ≤ m → EndsCCW (g (q i)) (g (q j)) (g (q l)))
    (x y : ℤ × ℤ) :
    ∑ j ∈ range m, |B (q (j + 1)) x y - B (q j) x y| ≤ 4 * (passageTime ω x y : ℝ) := by
  have hmain := AhlbergHoffman.A2.PartA.sum_abs_busemann_sub_le hω (k := m + 1)
    (g := fun i : Fin (m + 1) => g (q i.val)) (B := fun i : Fin (m + 1) => B (q i.val))
    (fun i => hg _) (fun i j l hij hjl => hccw i.val j.val l.val hij hjl (by omega))
    (fun i => hB _) x y
  rw [Fin.sum_univ_castSucc] at hmain
  have hlast := abs_nonneg (B (q (finRotate (m + 1) (Fin.last m)).val) x y -
    B (q (Fin.last m).val) x y)
  have hrot : ∀ i : Fin m, finRotate (m + 1) (Fin.castSucc i) = i.succ := by
    intro i
    simp
  have hsum : ∑ j ∈ range m, |B (q (j + 1)) x y - B (q j) x y| =
      ∑ i : Fin m, |B (q (finRotate (m + 1) (Fin.castSucc i)).val) x y -
        B (q (Fin.castSucc i).val) x y| := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => |B (q (j + 1)) x y - B (q j) x y|) m]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hrot i]
    simp
  linarith

end AhlbergHoffman.A2.Prescribed
