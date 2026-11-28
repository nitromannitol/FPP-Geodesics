/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.BranchAux

/-!
# Counting marked vertices using two rays directed away from the root

At each marked vertex choose two rays with distinct first steps and increasing
depth. A marked vertex is counted in `T` if one chosen ray avoids every marked
vertex after its root. These rays are pairwise disjoint. At every other marked
vertex, each ray has a first later marked vertex. All these first visits have
distinct targets, giving twice the size of the complement of `T` at most the
number of marked vertices.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartC.Branch

open SimpleGraph Set

variable {V α : Type*} {H : SimpleGraph V}

/-- Equal first later marked vertices determine both the starting vertex and
the chosen first edge. -/
theorem first_hit_unique (hf : H.IsAcyclic) (r : α → V) (hrinj : Function.Injective r)
    (g : α → Fin 2 → ℕ → V) (hr : ∀ a i, g a i 0 = r a)
    (ha : ∀ a i k, H.Adj (g a i k) (g a i (k + 1)))
    (hd : ∀ a i k, depth H (g a i (k + 1)) = depth H (g a i k) + 1)
    (hfirst : ∀ a, Function.Injective (fun i => g a i 1))
    {a b : α} {i j : Fin 2} {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hkg : ∀ p, 0 < p → p < k → ∀ c, g a i p ≠ r c)
    (hlg : ∀ p, 0 < p → p < l → ∀ c, g b j p ≠ r c)
    (he : g a i k = g b j l) : a = b ∧ i = j := by
  have hnotkl : ¬ k < l := by
    intro hlt
    have e := eq_of_upward_meet hf (ha a i) (ha b j) (hd a i) (hd b j)
      0 (l - k) k (by simpa only [Nat.zero_add, Nat.sub_add_cancel hlt.le] using he)
    rw [hr a i] at e
    exact hlg (l - k) (by omega) (by omega) a e.symm
  have hnotlk : ¬ l < k := by
    intro hlt
    have e := eq_of_upward_meet hf (ha b j) (ha a i) (hd b j) (hd a i)
      0 (k - l) l (by simpa only [Nat.zero_add, Nat.sub_add_cancel hlt.le] using he.symm)
    rw [hr b j] at e
    exact hkg (k - l) (by omega) (by omega) b e.symm
  have hkl : k = l := by omega
  subst l
  have e := eq_of_upward_meet hf (ha a i) (ha b j) (hd a i) (hd b j)
    0 0 k (by simpa only [Nat.zero_add] using he)
  have hab := hrinj (by simpa only [hr] using e)
  subst b
  refine ⟨rfl, hfirst a ?_⟩
  apply eq_of_upward_meet hf (ha a i) (ha a j) (hd a i) (hd a j) 1 1 (k - 1)
  simpa only [show 1 + (k - 1) = k by omega] using he

/-- Rays directed away from a root, each avoiding all other marked vertices,
have disjoint ranges when their marked roots differ. -/
theorem disjoint_of_no_later_marked (hf : H.IsAcyclic) (r : α → V)
    (hrinj : Function.Injective r) {a b : α} (hab : a ≠ b) {g h : ℕ → V}
    (hg0 : g 0 = r a) (hh0 : h 0 = r b)
    (hg : ∀ k, H.Adj (g k) (g (k + 1))) (hh : ∀ k, H.Adj (h k) (h (k + 1)))
    (hdg : ∀ k, depth H (g (k + 1)) = depth H (g k) + 1)
    (hdh : ∀ k, depth H (h (k + 1)) = depth H (h k) + 1)
    (havoidg : ∀ k, 0 < k → ∀ c, g k ≠ r c)
    (havoidh : ∀ k, 0 < k → ∀ c, h k ≠ r c) : Disjoint (range g) (range h) := by
  rw [Set.disjoint_left]
  rintro v ⟨k, rfl⟩ ⟨l, he⟩
  rcases le_total k l with hkl | hlk
  · have e := eq_of_upward_meet hf hg hh hdg hdh 0 (l - k) k
      (by simpa only [Nat.zero_add, Nat.sub_add_cancel hkl] using he.symm)
    rw [hg0] at e
    by_cases hzero : l - k = 0
    · rw [hzero, hh0] at e
      exact hab (hrinj e)
    · exact havoidh (l - k) (Nat.pos_of_ne_zero hzero) a e.symm
  · have e := eq_of_upward_meet hf hh hg hdh hdg 0 (k - l) l
      (by simpa only [Nat.zero_add, Nat.sub_add_cancel hlk] using he)
    rw [hh0] at e
    by_cases hzero : k - l = 0
    · rw [hzero, hg0] at e
      exact hab (hrinj e.symm)
    · exact havoidg (k - l) (Nat.pos_of_ne_zero hzero) b e.symm

/-- From two rays directed away from the root at every marked vertex, extract
pairwise disjoint rays whose number is at least half the number of marks. -/
theorem exists_disjoint_family [Fintype α] (hf : H.IsAcyclic)
    (r : α → V) (hrinj : Function.Injective r) (g : α → Fin 2 → ℕ → V)
    (hr : ∀ a i, g a i 0 = r a)
    (ha : ∀ a i k, H.Adj (g a i k) (g a i (k + 1)))
    (hd : ∀ a i k, depth H (g a i (k + 1)) = depth H (g a i k) + 1)
    (hfirst : ∀ a, Function.Injective (fun i => g a i 1)) :
    ∃ (T : Finset α) (pick : T → Fin 2), Fintype.card α ≤ 2 * T.card ∧
      Pairwise (fun a b : T => Disjoint (range (g a (pick a))) (range (g b (pick b)))) := by
  classical
  let good : α → Prop := fun a => ∃ i, ∀ k, 0 < k → ∀ b, g a i k ≠ r b
  let T := Finset.univ.filter good
  let B := Finset.univ.filter (fun a => ¬ good a)
  have hex (a : B) (i : Fin 2) : ∃ k, 0 < k ∧ ∃ b, g a i k = r b := by
    by_contra hn
    apply (Finset.mem_filter.mp a.property).2
    exact ⟨i, fun k hk b he => hn ⟨k, hk, b, he⟩⟩
  let hit (a : B) (i : Fin 2) := Nat.find (hex a i)
  have hhit (a : B) (i : Fin 2) : 0 < hit a i ∧ ∃ b, g a i (hit a i) = r b :=
    Nat.find_spec (hex a i)
  let target (a : B) (i : Fin 2) : α := Classical.choose (hhit a i).2
  have htarget (a : B) (i : Fin 2) : g a i (hit a i) = r (target a i) :=
    Classical.choose_spec (hhit a i).2
  have havoid (a : B) (i : Fin 2) :
      ∀ p, 0 < p → p < hit a i → ∀ b, g a i p ≠ r b := by
    intro p hp hplt b he
    exact Nat.find_min (hex a i) hplt ⟨hp, b, he⟩
  have hinj : Function.Injective (fun p : B × Fin 2 => target p.1 p.2) := by
    rintro ⟨a, i⟩ ⟨b, j⟩ he
    have hab := first_hit_unique hf r hrinj g hr ha hd hfirst
      (hhit a i).1 (hhit b j).1 (havoid a i) (havoid b j)
      ((htarget a i).trans ((congrArg r he).trans (htarget b j).symm))
    exact Prod.ext (Subtype.ext hab.1) hab.2
  have hcard := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at hcard
  have hsum : T.card + B.card = Fintype.card α := by
    simpa only [T, B, Finset.card_univ] using
      (Finset.card_filter_add_card_filter_not (s := Finset.univ) good)
  have hchoose (a : T) : ∃ i, ∀ k, 0 < k → ∀ b, g a i k ≠ r b :=
    (Finset.mem_filter.mp a.property).2
  let pick (a : T) := Classical.choose (hchoose a)
  refine ⟨T, pick, by omega, ?_⟩
  intro a b hab
  exact disjoint_of_no_later_marked hf r hrinj (fun he => hab (Subtype.ext he))
    (hr a (pick a)) (hr b (pick b)) (ha a (pick a)) (ha b (pick b))
    (hd a (pick a)) (hd b (pick b))
    (Classical.choose_spec (hchoose a)) (Classical.choose_spec (hchoose b))

end AhlbergHoffman.A2.PartC.Branch
