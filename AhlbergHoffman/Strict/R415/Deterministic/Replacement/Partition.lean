/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Deterministic.Replacement.Blocks
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith

/-! # Enumerating the replacement blocks in both directions

A `SlotPartition` is a partition of the old slots into finite half-open intervals. The
replacement rule gives one (`replacementPartition`). Starting at the block containing slot
zero, successive endpoints are read from the same finite rule: `boundary` is strictly
increasing and tends to both infinities, `index i` locates the block of every slot, and a
translated input has the same enumeration after **one integer rebase** (`boundary_rebase`,
`index_rebase`), rather than an assumed invariant root.
-/

@[expose] public noncomputable section

open Set Filter

namespace AhlbergHoffman.Strict.R415.Deterministic.Replacement

/-- A partition of the integer slots into finite half-open intervals. -/
structure SlotPartition where
  block : ℤ → ℤ × ℤ
  contains : ∀ i, (block i).1 ≤ i ∧ i < (block i).2
  same_block : ∀ i j, (block i).1 ≤ j → j < (block i).2 → block j = block i
  next_left : ∀ i, (block (block i).2).1 = (block i).2
  prev_right : ∀ i, (block ((block i).1 - 1)).2 = (block i).1

/-- The partition selected by the finite replacement rule. -/
def replacementPartition (F Um Up : ℤ → Prop) (G L B : ℤ)
    (hG : 2 * B ≤ G) (hB : 0 ≤ B) (hL : 0 ≤ L) : SlotPartition where
  block := replacementBlock F Um Up G L B
  contains i := ⟨(replacementBlock_bounds F Um Up G L B i hG hB hL).1,
    (replacementBlock_bounds F Um Up G L B i hG hB hL).2.1⟩
  same_block _ _ hl hr := replacementBlock_eq_of_mem hG ⟨hl, hr⟩
  next_left i := replacementBlock_next_left F Um Up G L B i hG hB hL
  prev_right i := replacementBlock_prev_right F Um Up G L B i hG hB hL

namespace SlotPartition

/-- The right endpoint of the block of `i`. -/
def next (P : SlotPartition) (i : ℤ) : ℤ := (P.block i).2

/-- The left endpoint of the block of `i - 1`. -/
def prev (P : SlotPartition) (i : ℤ) : ℤ := (P.block (i - 1)).1

/-- The two-sided enumeration of block endpoints, starting at the block of slot `0`. -/
def boundary (P : SlotPartition) : ℤ → ℤ
  | .ofNat n => P.next^[n] (P.block 0).1
  | .negSucc n => P.prev^[n + 1] (P.block 0).1

theorem left_fixed (P : SlotPartition) (i : ℤ) : (P.block (P.block i).1).1 = (P.block i).1 :=
  congrArg Prod.fst (P.same_block i _ le_rfl ((P.contains i).1.trans_lt (P.contains i).2))

theorem iterate_next_left (P : SlotPartition) (n : ℕ) :
    (P.block (P.next^[n] (P.block 0).1)).1 = P.next^[n] (P.block 0).1 := by
  cases n with
  | zero => exact P.left_fixed 0
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact P.next_left _

theorem iterate_prev_left (P : SlotPartition) (n : ℕ) :
    (P.block (P.prev^[n] (P.block 0).1)).1 = P.prev^[n] (P.block 0).1 := by
  cases n with
  | zero => exact P.left_fixed 0
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact P.left_fixed _

theorem boundary_left (P : SlotPartition) (i : ℤ) :
    (P.block (P.boundary i)).1 = P.boundary i := by
  cases i with
  | ofNat n => exact P.iterate_next_left n
  | negSucc n => exact P.iterate_prev_left (n + 1)

theorem boundary_add_one (P : SlotPartition) (i : ℤ) :
    P.boundary (i + 1) = P.next (P.boundary i) := by
  cases i with
  | ofNat n => exact Function.iterate_succ_apply' _ _ _
  | negSucc n =>
    have hp : P.next (P.prev (P.prev^[n] (P.block 0).1)) = P.prev^[n] (P.block 0).1 := by
      have hh := P.prev_right (P.prev^[n] (P.block 0).1)
      rw [P.iterate_prev_left n] at hh
      have he := P.same_block (P.prev^[n] (P.block 0).1 - 1) _ le_rfl
        ((P.contains _).1.trans_lt (P.contains _).2)
      exact (congrArg Prod.snd he).trans hh
    cases n with
    | zero => exact hp.symm
    | succ n =>
      change P.prev^[n + 1] (P.block 0).1 = P.next (P.prev^[n + 2] (P.block 0).1)
      rw [Function.iterate_succ_apply' P.prev (n + 1)]
      exact hp.symm

theorem boundary_strictMono (P : SlotPartition) : StrictMono P.boundary := by
  apply strictMono_int_of_lt_succ
  intro i
  rw [P.boundary_add_one]
  exact (P.contains _).2

theorem boundary_nat_lower (P : SlotPartition) (n : ℕ) :
    P.boundary 0 + (n : ℤ) ≤ P.boundary (n : ℤ) := by
  induction n with
  | zero => simp only [Nat.cast_zero, add_zero, le_refl]
  | succ n ih =>
    have hh := P.boundary_strictMono (show (n : ℤ) < (n : ℤ) + 1 by omega)
    rw [Nat.cast_succ]
    omega

theorem boundary_neg_upper (P : SlotPartition) (n : ℕ) :
    P.boundary (-(n : ℤ)) ≤ P.boundary 0 - (n : ℤ) := by
  induction n with
  | zero => simp only [Nat.cast_zero, neg_zero, sub_zero, le_refl]
  | succ n ih =>
    have hh := P.boundary_strictMono (show -((n : ℤ) + 1) < -(n : ℤ) by omega)
    rw [Nat.cast_succ]
    omega

theorem boundary_atTop (P : SlotPartition) : Tendsto P.boundary atTop atTop := by
  apply P.boundary_strictMono.monotone.tendsto_atTop_atTop
  intro b
  refine ⟨((b - P.boundary 0).toNat : ℤ), ?_⟩
  have hh := P.boundary_nat_lower (b - P.boundary 0).toNat
  have hb : b - P.boundary 0 ≤ ((b - P.boundary 0).toNat : ℤ) := by omega
  omega

theorem boundary_atBot (P : SlotPartition) : Tendsto P.boundary atBot atBot := by
  apply P.boundary_strictMono.monotone.tendsto_atBot_atBot
  intro b
  refine ⟨-((P.boundary 0 - b).toNat : ℤ), ?_⟩
  have hh := P.boundary_neg_upper (P.boundary 0 - b).toNat
  have hb : P.boundary 0 - b ≤ ((P.boundary 0 - b).toNat : ℤ) := by omega
  omega

/-- The `k`-th enumerated block is `[boundary k, boundary (k+1))`. -/
theorem boundary_block (P : SlotPartition) (i : ℤ) :
    P.block (P.boundary i) = (P.boundary i, P.boundary (i + 1)) :=
  Prod.ext (P.boundary_left i) (P.boundary_add_one i).symm

/-! ### Locating the block of every slot -/

theorem exists_boundary_le (P : SlotPartition) (i : ℤ) : ∃ k, P.boundary k ≤ i :=
  (P.boundary_atBot.eventually (eventually_le_atBot i)).exists

theorem bddAbove_boundary_le (P : SlotPartition) (i : ℤ) :
    BddAbove {k | P.boundary k ≤ i} := by
  obtain ⟨k, hk⟩ := (P.boundary_atTop.eventually (eventually_gt_atTop i)).exists
  refine ⟨k, fun j hj => ?_⟩
  exact ((P.boundary_strictMono.lt_iff_lt).mp (hj.trans_lt hk)).le

/-- The enumeration index of the block containing slot `i`. -/
def index (P : SlotPartition) (i : ℤ) : ℤ := sSup {k | P.boundary k ≤ i}

theorem boundary_index_le (P : SlotPartition) (i : ℤ) : P.boundary (P.index i) ≤ i :=
  Int.csSup_mem (P.exists_boundary_le i) (P.bddAbove_boundary_le i)

theorem lt_boundary_index_add_one (P : SlotPartition) (i : ℤ) :
    i < P.boundary (P.index i + 1) := by
  by_contra hh
  have hi := le_csSup (P.bddAbove_boundary_le i) (le_of_not_gt hh)
  change P.index i + 1 ≤ P.index i at hi
  omega

theorem index_eq_iff (P : SlotPartition) (i k : ℤ) :
    P.index i = k ↔ P.boundary k ≤ i ∧ i < P.boundary (k + 1) := by
  constructor
  · rintro rfl
    exact ⟨P.boundary_index_le i, P.lt_boundary_index_add_one i⟩
  · rintro ⟨hl, hr⟩
    apply le_antisymm
    · have hh := P.boundary_strictMono.lt_iff_lt.mp ((P.boundary_index_le i).trans_lt hr)
      omega
    · exact le_csSup (P.bddAbove_boundary_le i) hl

theorem block_index (P : SlotPartition) (i : ℤ) :
    P.block i = (P.boundary (P.index i), P.boundary (P.index i + 1)) := by
  have he := P.same_block (P.boundary (P.index i)) i
    (by simpa only [P.boundary_left] using P.boundary_index_le i)
    (by rw [P.boundary_block]; exact P.lt_boundary_index_add_one i)
  exact he.trans (P.boundary_block _)

theorem boundary_index_eq_left (P : SlotPartition) (i : ℤ) :
    P.boundary (P.index i) = (P.block i).1 :=
  (congrArg Prod.fst (P.block_index i)).symm

/-! ### Rebasing the enumeration -/

theorem boundary_zero (P : SlotPartition) : P.boundary 0 = (P.block 0).1 := rfl

theorem boundary_pred (P : SlotPartition) (i : ℤ) :
    P.boundary (i - 1) = P.prev (P.boundary i) := by
  have hs := P.boundary_add_one (i - 1)
  rw [sub_add_cancel] at hs
  have hleft := P.boundary_left (i - 1)
  have hh : P.prev (P.boundary i) = P.boundary (i - 1) := by
    have hr : P.boundary i - 1 < (P.block (P.boundary (i - 1))).2 := by
      change P.boundary i - 1 < P.next (P.boundary (i - 1))
      rw [← hs]
      omega
    have hl : (P.block (P.boundary (i - 1))).1 ≤ P.boundary i - 1 := by
      rw [P.boundary_left]
      have hh := P.boundary_strictMono (show i - 1 < i by omega)
      omega
    exact (congrArg Prod.fst (P.same_block _ _ hl hr)).trans hleft
  exact hh.symm

/-- If `Q`'s blocks are `P`'s blocks translated by `-k`, the enumerations agree after
the integer rebase `P.index k`. -/
theorem boundary_rebase (P Q : SlotPartition) (k : ℤ)
    (hblock : ∀ i, Q.block i = ((P.block (i + k)).1 - k, (P.block (i + k)).2 - k)) (i : ℤ) :
    Q.boundary i = P.boundary (i + P.index k) - k := by
  have hnext (j : ℤ) : Q.next j = P.next (j + k) - k := congrArg Prod.snd (hblock j)
  have hprev (j : ℤ) : Q.prev j = P.prev (j + k) - k := by
    have hh := congrArg Prod.fst (hblock (j - 1))
    simpa only [prev, show j - 1 + k = j + k - 1 by omega] using hh
  induction i using Int.induction_on with
  | zero =>
    rw [zero_add, boundary_zero, hblock 0, zero_add, P.boundary_index_eq_left]
  | succ i ih =>
    rw [Q.boundary_add_one, ih, hnext, sub_add_cancel, ← P.boundary_add_one]
    exact congrArg (fun j : ℤ => P.boundary j - k) (by omega)
  | pred n ih =>
    rw [Q.boundary_pred, ih, hprev, sub_add_cancel, ← P.boundary_pred]
    exact congrArg (fun j : ℤ => P.boundary j - k) (by omega)

theorem index_rebase (P Q : SlotPartition) (k : ℤ)
    (hblock : ∀ i, Q.block i = ((P.block (i + k)).1 - k, (P.block (i + k)).2 - k)) (i : ℤ) :
    Q.index i = P.index (i + k) - P.index k := by
  apply (Q.index_eq_iff i _).mpr
  rw [P.boundary_rebase Q k hblock, P.boundary_rebase Q k hblock]
  have h0 := P.boundary_index_le (i + k)
  have h1 := P.lt_boundary_index_add_one (i + k)
  rw [sub_add_cancel,
    show P.index (i + k) - P.index k + 1 + P.index k = P.index (i + k) + 1 by omega]
  omega

end SlotPartition

/-- The replacement partition of the translated flags/tests is the original partition
translated by `-k`; this is the `hblock` hypothesis of the rebase lemmas. -/
theorem replacementPartition_translate_block (F Um Up : ℤ → Prop) (G L B k : ℤ)
    (hG : 2 * B ≤ G) (hB : 0 ≤ B) (hL : 0 ≤ L) (i : ℤ) :
    (replacementPartition (fun j => F (j + k)) (fun j => Um (j + k)) (fun j => Up (j + k))
        G L B hG hB hL).block i =
      (((replacementPartition F Um Up G L B hG hB hL).block (i + k)).1 - k,
        ((replacementPartition F Um Up G L B hG hB hL).block (i + k)).2 - k) :=
  replacementBlock_translate F Um Up G L B i k hG

/-- Rebased enumeration of the translated replacement partition. -/
theorem replacementPartition_translate_boundary (F Um Up : ℤ → Prop) (G L B k : ℤ)
    (hG : 2 * B ≤ G) (hB : 0 ≤ B) (hL : 0 ≤ L) (i : ℤ) :
    (replacementPartition (fun j => F (j + k)) (fun j => Um (j + k)) (fun j => Up (j + k))
        G L B hG hB hL).boundary i =
      (replacementPartition F Um Up G L B hG hB hL).boundary
        (i + (replacementPartition F Um Up G L B hG hB hL).index k) - k :=
  SlotPartition.boundary_rebase _ _ k
    (replacementPartition_translate_block F Um Up G L B k hG hB hL) i

end AhlbergHoffman.Strict.R415.Deterministic.Replacement
