/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Data.Fintype.Sort
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Helpers for the link charge (B2-link-charge): pair differences in a cyclic list

If the elements of a finite linear order are listed increasingly, a family of pairs without
other elements between them occupies distinct pairs of consecutive positions, so the sum of the
pair differences is bounded by the cyclic total variation of the list.
-/

@[expose] public section

namespace AhlbergHoffman.A2.EndBoundary

/-- In `Fin k`, two indices `i < j` with no index strictly between them are consecutive for the
rotation. -/
theorem linkCharge_finRotate_eq {k : ℕ} {i j : Fin k} (hij : i < j)
    (hbet : ∀ t : Fin k, ¬ (i < t ∧ t < j)) : finRotate k i = j := by
  cases k with
  | zero => exact i.elim0
  | succ m =>
    have hne : i ≠ Fin.last m := by
      intro h
      subst h
      exact absurd hij (not_lt.mpr (Fin.le_last j))
    have hv : (finRotate (m + 1) i : ℕ) = i + 1 := coe_finRotate_of_ne_last hne
    apply Fin.ext
    rw [hv]
    by_contra hneq
    have hlt : (i : ℕ) + 1 < j := by
      have := Fin.lt_def.mp hij
      omega
    refine hbet ⟨(i : ℕ) + 1, by omega⟩ ⟨?_, ?_⟩
    · rw [Fin.lt_def]
      simp
    · rw [Fin.lt_def]
      simpa using hlt

/-- **Pair differences are part of the cyclic variation.** Let `e` list a finite linear order
increasingly and let `l₁ p < l₂ p` be pairs with no element strictly between them, whose lower
members are distinct. Then the sum of the differences of `V` over the pairs is at most the cyclic
total variation of `V ∘ e`. -/
theorem linkCharge_sum_le_cyclic {L P : Type} [Fintype P] [LinearOrder L] {k : ℕ}
    (e : Fin k ≃o L) (V : L → ℝ) (l₁ l₂ : P → L) (hlt : ∀ p, l₁ p < l₂ p)
    (hbet : ∀ p d, ¬ (l₁ p < d ∧ d < l₂ p)) (hinj : Function.Injective l₁) :
    ∑ p, |V (l₂ p) - V (l₁ p)| ≤
      ∑ i : Fin k, |V (e (finRotate k i)) - V (e i)| := by
  classical
  let pos : P → Fin k := fun p => e.symm (l₁ p)
  have hpos_inj : Function.Injective pos := fun p q h => hinj (e.symm.injective h)
  have hrot : ∀ p, finRotate k (pos p) = e.symm (l₂ p) := by
    intro p
    refine linkCharge_finRotate_eq (e.symm.lt_iff_lt.mpr (hlt p)) ?_
    rintro t ⟨h1, h2⟩
    refine hbet p (e t) ⟨?_, ?_⟩
    · simpa [pos] using e.lt_iff_lt.mpr h1
    · simpa using e.lt_iff_lt.mpr h2
  calc ∑ p, |V (l₂ p) - V (l₁ p)|
      = ∑ p, |V (e (finRotate k (pos p))) - V (e (pos p))| := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hrot p]
        simp [pos]
    _ = ∑ i ∈ Finset.univ.image pos, |V (e (finRotate k i)) - V (e i)| :=
        (Finset.sum_image (f := fun i => |V (e (finRotate k i)) - V (e i)|) (s := Finset.univ)
          (fun p _ q _ h => hpos_inj h)).symm
    _ ≤ ∑ i : Fin k, |V (e (finRotate k i)) - V (e i)| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => abs_nonneg _

end AhlbergHoffman.A2.EndBoundary
