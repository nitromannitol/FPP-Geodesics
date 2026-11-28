/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Grid
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.PNat.Defs

/-!
# Helper lemmas: signed permutations bringing a lattice direction to `(a, b)`, `0 ≤ b ≤ a`

Source: Part I, Section 7 ("After a signed permutation write a prescribed rational
direction as that of `q = (a, b)`, `a ≥ 1`, `0 ≤ b ≤ a`").

The sign changes `(x, y) ↦ (±x, ±y)` and the swap `(x, y) ↦ (y, x)` are additive automorphisms of `ℤ²` preserving
adjacency; for every nonzero `q` one of their composites sends `(a, b)` to `q` with `a = max |q_i|`,
`b = min |q_i|`.
-/

@[expose] public section

namespace AhlbergHoffman.Ordinary.OriginExcessAux

open AhlbergHoffman

/-- Change the signs of the two coordinates (the Boolean flags say which coordinates are negated). -/
def signAdd (c₁ c₂ : Bool) : ℤ × ℤ ≃+ ℤ × ℤ where
  toFun z := (if c₁ then -z.1 else z.1, if c₂ then -z.2 else z.2)
  invFun z := (if c₁ then -z.1 else z.1, if c₂ then -z.2 else z.2)
  left_inv z := by cases c₁ <;> cases c₂ <;> simp
  right_inv z := by cases c₁ <;> cases c₂ <;> simp
  map_add' x y := Prod.ext (by cases c₁ <;> simp [add_comm]) (by cases c₂ <;> simp [add_comm])

/-- The grid adjacency in coordinates. -/
theorem grid_adj_iff' {x y : ℤ × ℤ} :
    grid.Adj x y ↔ (y.1 - x.1 = 1 ∧ y.2 = x.2) ∨ (y.1 - x.1 = -1 ∧ y.2 = x.2) ∨ (y.1 = x.1 ∧ y.2 - x.2 = 1) ∨
      (y.1 = x.1 ∧ y.2 - x.2 = -1) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp only [grid, SimpleGraph.fromRel_adj, ne_eq, Prod.mk.injEq, Prod.mk_add_mk]
  omega

/-- Sign changes preserve the adjacency of the grid. -/
theorem signAdd_adj_iff (c₁ c₂ : Bool) (x y : ℤ × ℤ) : grid.Adj (signAdd c₁ c₂ x) (signAdd c₁ c₂ y) ↔ grid.Adj x y := by
  rw [grid_adj_iff', grid_adj_iff']
  cases c₁ <;> cases c₂ <;> simp [signAdd] <;> omega

/-- The swap of the two coordinates preserves the adjacency of the grid. -/
theorem prodComm_adj_iff (x y : ℤ × ℤ) :
    grid.Adj ((AddEquiv.prodComm : ℤ × ℤ ≃+ ℤ × ℤ) x) ((AddEquiv.prodComm : ℤ × ℤ ≃+ ℤ × ℤ) y) ↔ grid.Adj x y := by
  rw [grid_adj_iff', grid_adj_iff']
  simp only [AddEquiv.coe_prodComm, Prod.fst_swap, Prod.snd_swap]
  omega

/-- Undo the sign change on the absolute value of an integer. -/
theorem ite_natAbs (x : ℤ) : (if decide (x < 0) = true then -(x.natAbs : ℤ) else (x.natAbs : ℤ)) = x := by
  by_cases h : x < 0
  · simp only [h, decide_true, ite_true]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]; omega

/-- **A prescribed lattice direction after a signed permutation.** For every nonzero lattice point `q` there are a
lattice symmetry `σ` (an additive automorphism of `ℤ²` preserving adjacency), a positive integer `a` and `0 ≤ b ≤ a`
with `σ (a, b) = q`. -/
theorem exists_symm_stair (q : ℤ × ℤ) (hq : q ≠ 0) :
    ∃ (σ : ℤ × ℤ ≃+ ℤ × ℤ) (a : ℕ+) (b : ℕ), (∀ x y, grid.Adj (σ x) (σ y) ↔ grid.Adj x y) ∧ b ≤ (a : ℕ) ∧
      σ ((a : ℕ), (b : ℕ)) = q := by
  obtain ⟨x, y⟩ := q
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    simp only [not_or, not_not] at h
    exact hq (by rw [h.1, h.2]; rfl)
  rcases le_total y.natAbs x.natAbs with h | h
  · refine ⟨signAdd (decide (x < 0)) (decide (y < 0)), ⟨x.natAbs, by omega⟩, y.natAbs, signAdd_adj_iff _ _, h, ?_⟩
    simp only [signAdd, AddEquiv.coe_mk, Equiv.coe_fn_mk, PNat.mk_coe, ite_natAbs]
  · refine ⟨(AddEquiv.prodComm : ℤ × ℤ ≃+ ℤ × ℤ).trans (signAdd (decide (x < 0)) (decide (y < 0))),
      ⟨y.natAbs, by omega⟩, x.natAbs, fun a b => ?_, h, ?_⟩
    · rw [AddEquiv.trans_apply, AddEquiv.trans_apply, signAdd_adj_iff, prodComm_adj_iff]
    · simp only [AddEquiv.trans_apply, signAdd, AddEquiv.coe_mk, Equiv.coe_fn_mk, PNat.mk_coe,
        AddEquiv.coe_prodComm, Prod.swap_prod_mk, ite_natAbs]

end AhlbergHoffman.Ordinary.OriginExcessAux
