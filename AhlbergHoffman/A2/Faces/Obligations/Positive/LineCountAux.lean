/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fin.Basic
public import Mathlib.Tactic.Ring

/-!
# Helpers for the signed transition count along a line

A colour sequence `c : ℤ → Fin 3` with colours in `{0, 2}` on `n ≤ 0` and in `{1, 2}` on `n ≥ 1`
has signed `0 → 2` transition count equal to one as soon as one central vertex has colour `2`.
-/

public section

namespace AhlbergHoffman.A2.Faces

/-- The `a`-to-`d` minus `d`-to-`a` indicator at the edge `n → n + 1` of a colour sequence. -/
theorem lineCountAux_term_two_colour (c : ℤ → Fin 3) {n : ℤ} (h0 : c n ≠ 1) (h1 : c (n + 1) ≠ 1) :
    ((if c n = 0 ∧ c (n + 1) = 2 then 1 else 0) -
        (if c n = 2 ∧ c (n + 1) = 0 then 1 else 0) : ℤ) =
      (if c (n + 1) = 2 then 1 else 0) - (if c n = 2 then 1 else 0) := by
  generalize c n = a at *
  generalize c (n + 1) = b at *
  revert a b
  decide

/-- The sum of the edge terms over the window `[-m, 0]` telescopes on the `{0, 2}`-coloured part. -/
theorem lineCountAux_sum_Icc (c : ℤ → Fin 3) (hA : ∀ n : ℤ, n ≤ 0 → c n ≠ 1) (m : ℕ) :
    ∑ n ∈ Finset.Icc (-(m : ℤ)) 0,
        ((if c n = 0 ∧ c (n + 1) = 2 then 1 else 0) -
          (if c n = 2 ∧ c (n + 1) = 0 then 1 else 0) : ℤ) =
      ((if c 0 = 2 then 1 else 0) - (if c (-(m : ℤ)) = 2 then 1 else 0)) +
        ((if c 0 = 0 ∧ c (0 + 1) = 2 then 1 else 0) -
          (if c 0 = 2 ∧ c (0 + 1) = 0 then 1 else 0) : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hset : Finset.Icc (-((m + 1 : ℕ) : ℤ)) 0 =
        insert (-((m + 1 : ℕ) : ℤ)) (Finset.Icc (-(m : ℤ)) 0) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      push_cast
      omega
    have hnot : (-((m + 1 : ℕ) : ℤ)) ∉ Finset.Icc (-(m : ℤ)) 0 := by
      simp only [Finset.mem_Icc]
      push_cast
      omega
    rw [hset, Finset.sum_insert hnot, ih]
    have hn : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by push_cast; ring
    have h0 : c (-((m + 1 : ℕ) : ℤ)) ≠ 1 := hA _ (by omega)
    have h1 : c (-((m + 1 : ℕ) : ℤ) + 1) ≠ 1 := hA _ (by omega)
    rw [lineCountAux_term_two_colour c h0 h1, hn]
    ring

/-- The signed count along the line is one (colour-sequence form). -/
theorem lineCountAux_finsum_eq_one (c : ℤ → Fin 3)
    (hA : ∀ n : ℤ, n ≤ 0 → c n ≠ 1) (hB : ∀ n : ℤ, 1 ≤ n → c n ≠ 0)
    (hAt : ∃ K : ℤ, ∀ n : ℤ, n ≤ -K → c n = 0)
    (hBt : ∃ K : ℤ, ∀ n : ℤ, K ≤ n → c n = 1)
    (hd : c 0 = 2 ∨ c 1 = 2) :
    ∑ᶠ n : ℤ, ((if c n = 0 ∧ c (n + 1) = 2 then 1 else 0) -
      (if c n = 2 ∧ c (n + 1) = 0 then 1 else 0) : ℤ) = 1 := by
  obtain ⟨K, hK⟩ := hAt
  have _ := hBt
  have hsupp : (Function.support fun n : ℤ =>
      ((if c n = 0 ∧ c (n + 1) = 2 then 1 else 0) -
        (if c n = 2 ∧ c (n + 1) = 0 then 1 else 0) : ℤ)) ⊆
      ↑(Finset.Icc (-(K.toNat : ℤ)) 0) := by
    intro n hn
    simp only [Function.mem_support, ne_eq] at hn
    simp only [Finset.coe_Icc, Set.mem_Icc]
    by_contra hcon
    apply hn
    rcases not_and_or.1 hcon with h | h
    · have hn0 : c n = 0 := hK n (by omega)
      have hn1 : c (n + 1) = 0 := hK (n + 1) (by omega)
      simp [hn0, hn1]
    · have hn0 : c n ≠ 0 := hB n (by omega)
      have hn1 : c (n + 1) ≠ 0 := hB (n + 1) (by omega)
      simp [hn0, hn1]
  rw [finsum_eq_sum_of_support_subset _ hsupp, lineCountAux_sum_Icc c hA,
    hK _ (by omega : -(K.toNat : ℤ) ≤ -K)]
  have h0 := hA 0 le_rfl
  have h1 := hB 1 le_rfl
  rw [zero_add]
  generalize c 0 = a at *
  generalize c 1 = b at *
  revert a b
  decide

end AhlbergHoffman.A2.Faces
