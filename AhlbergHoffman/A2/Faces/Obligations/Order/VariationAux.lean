/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Data.List.Rotate
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Cyclic sums over lists as sums over `Fin`

Part II, Lemma 4.1 and (4.1). The cyclic sum `Σ_i f(a_i, a_{i+1})` over a list, written with
`List.zip` and `List.rotate`, is the sum over `Fin l.length` along the cyclic shift `finRotate`:

* `variationAux_val_finRotate`: the value of `finRotate k i` is `(i + 1) % k`;
* `variationAux_zip_rotate_sum`: the zip/rotate sum equals the `Fin` sum.
-/

@[expose] public section

namespace AhlbergHoffman.A2.Faces

/-- The value of the cyclic shift of `Fin k` is `(i + 1) % k`. -/
theorem variationAux_val_finRotate {k : ℕ} (i : Fin k) : (finRotate k i : ℕ) = (i.val + 1) % k := by
  cases k with
  | zero => exact i.elim0
  | succ m =>
    rw [coe_finRotate]
    by_cases h : i = Fin.last m
    · subst h
      simp
    · have hlt : i.val < m := Fin.val_lt_last h
      simp only [h, ite_false]
      rw [Nat.mod_eq_of_lt (by omega)]

/-- The cyclic sum of a list written with `zip` and `rotate` is the sum over `Fin` along `finRotate`. -/
theorem variationAux_zip_rotate_sum {α : Type*} (l : List α) (f : α → α → ℝ) :
    ((l.zip (l.rotate 1)).map fun p => f p.1 p.2).sum =
      ∑ i : Fin l.length, f (l.get i) (l.get (finRotate l.length i)) := by
  have h : l.zip (l.rotate 1) =
      List.ofFn (fun i : Fin l.length => (l.get i, l.get (finRotate l.length i))) := by
    apply List.ext_getElem
    · simp
    · intro n h1 h2
      have hn : n < l.length := by simpa using h2
      simp only [List.getElem_zip, List.getElem_rotate, List.getElem_ofFn, List.get_eq_getElem,
        variationAux_val_finRotate]
  rw [h, List.map_ofFn, List.sum_ofFn]
  rfl

end AhlbergHoffman.A2.Faces
