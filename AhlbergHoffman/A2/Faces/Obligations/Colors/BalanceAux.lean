/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Core.Colors

/-!
# Auxiliary lemmas for `signedTransitions_balance`

Finite combinatorics on the cyclic list: the per-step identity for the signed transition values and the
vanishing of a coboundary summed over a closed walk.
-/

public section

namespace AhlbergHoffman.A2.Faces

/-- The value of one step `c → d` for the signed transition count of the colour pair `(i, j)`. -/
@[expose] def balanceStep (i j c d : Fin 3) : ℤ :=
  (if c = i ∧ d = j then 1 else 0) - (if c = j ∧ d = i then 1 else 0)

/-- The signed count is the sum of the step values over the closed walk. -/
theorem balance_signedTransitions_eq (col : ℤ × ℤ → Fin 3) (i j : Fin 3) (W : List (ℤ × ℤ)) :
    signedTransitions col i j W =
      ((W.zip (W.rotate 1)).map fun p => balanceStep i j (col p.1) (col p.2)).sum :=
  rfl

/-- The sum of a pointwise difference over a list. -/
theorem balance_sum_map_sub {α : Type*} (f g : α → ℤ) (l : List α) :
    (l.map fun a => f a - g a).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- A coboundary summed over the steps of a closed walk vanishes. -/
theorem balance_sum_coboundary (g : ℤ × ℤ → ℤ) (W : List (ℤ × ℤ)) :
    ((W.zip (W.rotate 1)).map fun p => g p.2 - g p.1).sum = 0 := by
  have hlen : W.length ≤ (W.rotate 1).length := by simp
  have hlen' : (W.rotate 1).length ≤ W.length := by simp
  have h1 : ((W.zip (W.rotate 1)).map fun p => g p.1).sum = (W.map g).sum := by
    have := List.map_fst_zip hlen
    rw [show (fun p : (ℤ × ℤ) × (ℤ × ℤ) => g p.1) = g ∘ Prod.fst from rfl, ← List.map_map, this]
  have h2 : ((W.zip (W.rotate 1)).map fun p => g p.2).sum = (W.map g).sum := by
    have := List.map_snd_zip hlen'
    rw [show (fun p : (ℤ × ℤ) × (ℤ × ℤ) => g p.2) = g ∘ Prod.snd from rfl, ← List.map_map, this]
    exact ((List.rotate_perm W 1).map g).sum_eq
  rw [balance_sum_map_sub, h2, h1, sub_self]

/-- Per step, the difference of the `(0,1)` and `(1,2)` step values is a coboundary. -/
theorem balanceStep_zero_one_sub_one_two (c d : Fin 3) :
    balanceStep 0 1 c d - balanceStep 1 2 c d
      = (if d = 1 then 1 else 0) - (if c = 1 then 1 else 0) := by
  unfold balanceStep
  fin_cases c <;> fin_cases d <;> simp

/-- Per step, the difference of the `(1,2)` and `(2,0)` step values is a coboundary. -/
theorem balanceStep_one_two_sub_two_zero (c d : Fin 3) :
    balanceStep 1 2 c d - balanceStep 2 0 c d
      = (if d = 2 then 1 else 0) - (if c = 2 then 1 else 0) := by
  unfold balanceStep
  fin_cases c <;> fin_cases d <;> simp

/-- A difference of signed counts is a coboundary, hence zero on a closed walk. -/
theorem balance_signedTransitions_sub (col : ℤ × ℤ → Fin 3) (i j k : Fin 3) (W : List (ℤ × ℤ))
    (c : Fin 3) (hc : ∀ a b : Fin 3, balanceStep i j a b - balanceStep j k a b =
      (if b = c then 1 else 0) - (if a = c then 1 else 0)) :
    signedTransitions col i j W = signedTransitions col j k W := by
  have h := balance_sum_coboundary (fun w => if col w = c then (1 : ℤ) else 0) W
  rw [← sub_eq_zero, balance_signedTransitions_eq, balance_signedTransitions_eq,
    ← balance_sum_map_sub, ← h]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  exact hc _ _

/-- If a colour `k ∈ {i, j}` is absent from `W`, the signed count for `(i, j)` is zero. -/
theorem balance_signedTransitions_eq_zero_of_absent (col : ℤ × ℤ → Fin 3) (i j k : Fin 3)
    (hk : k = i ∨ k = j) (W : List (ℤ × ℤ)) (h : ∀ w ∈ W, col w ≠ k) :
    signedTransitions col i j W = 0 := by
  rw [balance_signedTransitions_eq]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  have h1 : col p.1 ≠ k := h _ (List.of_mem_zip hp).1
  have h2 : col p.2 ≠ k :=
    h _ ((List.rotate_perm W 1).subset (List.of_mem_zip hp).2)
  unfold balanceStep
  rcases hk with rfl | rfl
  · simp [h1, h2]
  · simp [h1, h2]

end AhlbergHoffman.A2.Faces
