/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Access.Collection.Template
import Mathlib.Tactic

/-! # Ports along directed chains

The assumed `2S` separations make both coordinates of each latter displacement nonnegative.
The total ordinary-corridor length is `O(L+S)`, by telescoping the two positive coordinate
increments. A chain has at most `C(L/S+1)` sites.

Bookkeeping for the connectors of a chain: if every exit port index lies below every later
entry port index, every consecutive pair of `chainPairs` is monotone (`chainPairs_le`); the
index increments telescope (`sum_chainPairs_diff`). The directed order of a collection chain
(`chainOrder`) is a list of its sites along which both coordinates increase by at least the
gap, and a chain in a square of half-width `L` has at most `chainBound L x ≤ 2L + 1` sites.
-/

@[expose] public noncomputable section

open Set
open scoped Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Access

section Ports

variable {ι : Type*}

/-- Monotone ports: every consecutive pair of a chain route goes up. -/
theorem chainPairs_le {α : Type*} [Preorder α] (outI inI : Option ι → α) (a : Option ι)
    (l : List ι) (hstart : ∀ w ∈ l, outI a ≤ inI (some w)) (hend : outI a ≤ inI none)
    (hlast : ∀ w ∈ l, outI (some w) ≤ inI none)
    (hpair : l.Pairwise fun w w' => outI (some w) ≤ inI (some w')) :
    ∀ pr ∈ chainPairs a l, outI pr.1 ≤ inI pr.2 := by
  induction l generalizing a with
  | nil =>
    intro pr hpr
    simp only [chainPairs, List.mem_singleton] at hpr
    subst hpr
    exact hend
  | cons w l ih =>
    intro pr hpr
    simp only [chainPairs, List.mem_cons] at hpr
    rcases hpr with rfl | hpr
    · exact hstart w List.mem_cons_self
    · have hp := List.pairwise_cons.1 hpair
      exact ih (some w) (fun w' hw' => hp.1 w' hw') (hlast w List.mem_cons_self)
        (fun w' hw' => hlast w' (List.mem_cons_of_mem _ hw')) hp.2 pr hpr

/-- The index increments of a chain route telescope. -/
theorem sum_chainPairs_diff (outI inI : Option ι → ℤ) (a : Option ι) (l : List ι) :
    ((chainPairs a l).map fun pr => inI pr.2 - outI pr.1).sum =
      inI none - outI a - (l.map fun w => outI (some w) - inI (some w)).sum := by
  induction l generalizing a with
  | nil => simp only [chainPairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  | cons w l ih =>
    simp only [chainPairs, List.map_cons, List.sum_cons]
    rw [ih (some w)]
    ring

theorem length_chainPairs (a : Option ι) (l : List ι) : (chainPairs a l).length = l.length + 1 := by
  induction l generalizing a with
  | nil => rfl
  | cons w l ih => simp only [chainPairs, List.length_cons, ih]

end Ports

/-! ### The directed order of a collection chain -/

/-- The step relation of collection chains in the positive quadrant with gap `r₀`. -/
def ChainStep (r₀ : ℝ) (z w : Site) : Prop :=
  (w : P4.Plane) - z ∈ quadrant ∧ ∀ i, r₀ ≤ (w : P4.Plane) i - (z : P4.Plane) i

/-- The directed order of a collection chain (any listing for other sets). -/
def chainOrder (r₀ : ℝ) (Γ : Finset Site) : List Site :=
  if h : P4.IsCollectionChain siteLattice quadrant r₀ Γ then Classical.choose h else Γ.toList

theorem chainOrder_nodup (r₀ : ℝ) (Γ : Finset Site) : (chainOrder r₀ Γ).Nodup := by
  unfold chainOrder
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact Γ.nodup_toList

theorem chainOrder_toFinset (r₀ : ℝ) (Γ : Finset Site) : (chainOrder r₀ Γ).toFinset = Γ := by
  unfold chainOrder
  split_ifs with h
  · exact (Classical.choose_spec h).2.1
  · exact Γ.toList_toFinset

theorem mem_chainOrder {r₀ : ℝ} {Γ : Finset Site} {w : Site} :
    w ∈ chainOrder r₀ Γ ↔ w ∈ Γ := by
  rw [← List.mem_toFinset, chainOrder_toFinset]

/-- Along the directed order of a chain, both coordinates increase by at least the gap. -/
theorem pairwise_chainOrder {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {Γ : Finset Site}
    (hΓ : P4.IsCollectionChain siteLattice quadrant r₀ Γ) :
    (chainOrder r₀ Γ).Pairwise (ChainStep r₀) := by
  have htrans : IsTrans Site (ChainStep r₀) := ⟨fun z w y h1 h2 => by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have a1 := h1.1 i
      have a2 := h2.1 i
      simp only [Pi.sub_apply] at a1 a2 ⊢
      linarith
    · linarith [h1.2 i, h2.2 i]⟩
  have hch : (chainOrder r₀ Γ).IsChain (ChainStep r₀) := by
    unfold chainOrder
    simp only [hΓ, ↓reduceDIte]
    exact (Classical.choose_spec hΓ).2.2
  exact List.isChain_iff_pairwise.1 hch

/-- A chain step with gap `r₀ ≥ 1` raises both integer coordinates by at least one. -/
theorem siteCoord_succ_le_of_step {r₀ : ℝ} (hr₀ : 1 ≤ r₀) {z w : Site} (h : ChainStep r₀ z w)
    (i : Fin 2) : siteCoord z i + 1 ≤ siteCoord w i := by
  have hi := h.2 i
  rw [← siteCoord_cast, ← siteCoord_cast] at hi
  have : (siteCoord z i : ℝ) + 1 ≤ siteCoord w i := by linarith
  exact_mod_cast this

/-- The number of integers within `L` of `x 0`. -/
def chainBound (L : ℝ) (x : P4.Plane) : ℕ := (⌊x 0 + L⌋ + 1 - ⌈x 0 - L⌉).toNat

theorem chainBound_le (L : ℝ) (x : P4.Plane) (hL : 0 ≤ L) : (chainBound L x : ℝ) ≤ 2 * L + 2 := by
  unfold chainBound
  have h1 := Int.floor_le (x 0 + L)
  have h2 := Int.le_ceil (x 0 - L)
  rcases le_or_gt 0 (⌊x 0 + L⌋ + 1 - ⌈x 0 - L⌉) with h | h
  · have hc := congrArg (fun q : ℤ => (q : ℝ)) (Int.toNat_of_nonneg h)
    simp only [Int.cast_natCast] at hc
    rw [hc]
    push_cast
    linarith
  · rw [Int.toNat_of_nonpos h.le]
    simp only [CharP.cast_eq_zero]
    linarith

/-- **A chain in a square has at most `chainBound L x` sites**: its sites have distinct first
coordinates within `L` of `x 0`. -/
theorem card_le_chainBound {r₀ L : ℝ} (hr₀ : 0 < r₀) {x : P4.Plane} {Γ : Finset Site}
    (hΓ : Γ ∈ P4.collectionFamily siteLattice quadrant r₀ L x) : Γ.card ≤ chainBound L x := by
  rw [P4.mem_collectionFamily] at hΓ
  set l := chainOrder r₀ Γ with hl
  have hpw := pairwise_chainOrder hr₀.le hΓ.2
  have hmono : (l.map fun w : Site => siteCoord w 0).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine hpw.imp fun {z w} h => ?_
    have := h.2 0
    rw [← siteCoord_cast, ← siteCoord_cast] at this
    have : (siteCoord z 0 : ℝ) < siteCoord w 0 := by linarith
    exact_mod_cast this
  have hnd : (l.map fun w : Site => siteCoord w 0).Nodup := hmono.imp ne_of_lt
  have hsub : (l.map fun w : Site => siteCoord w 0).toFinset ⊆ Finset.Icc ⌈x 0 - L⌉ ⌊x 0 + L⌋ := by
    intro k hk
    rw [List.mem_toFinset, List.mem_map] at hk
    obtain ⟨w, hw, rfl⟩ := hk
    have hb := ((P4.mem_squareVertices_iff siteLattice L x w).1
      (hΓ.1 (mem_chainOrder.1 hw))) 0
    rw [← siteCoord_cast] at hb
    rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor]
    constructor <;> linarith [(abs_le.1 hb).1, (abs_le.1 hb).2]
  calc Γ.card = l.length := by
        rw [← List.toFinset_card_of_nodup (chainOrder_nodup r₀ Γ), chainOrder_toFinset]
    _ = (l.map fun w : Site => siteCoord w 0).toFinset.card := by
        rw [List.toFinset_card_of_nodup hnd, List.length_map]
    _ ≤ (Finset.Icc ⌈x 0 - L⌉ ⌊x 0 + L⌋).card := Finset.card_le_card hsub
    _ = chainBound L x := by
        rw [Int.card_Icc]
        unfold chainBound
        congr 1

end AhlbergHoffman.Strict.R415.Recipes.Access
