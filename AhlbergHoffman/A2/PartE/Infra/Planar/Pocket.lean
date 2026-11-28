/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Infra.Planar.PocketDefs
public import AhlbergHoffman.A2.PartB.LateAux.Curve.LatticeSides
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.Dir

/-!
# The pocket line of two rays

Deterministic planar facts used for the pocket argument in the crossing system. For two disjoint rays
`gp`, `gm` with adjacent roots:

* `pocketRay_facts`: `pocketRay gp gm` is a ray tree-like with `gp`, splitting from it at index `0`,
  and coalescing with `gm`;
* `pocketLineOfRays_facts`: `pocketLineOfRays gp gm` is a line running in along `gp` and out along
  `gm`;
* `not_isLeftOf_and_isRightOf_pocketLineOfRays`: no vertex is on both sides of it;
* `dir_pocketRay`: the ray `pocketRay gp gm` has the directions of `gm`.
-/

@[expose] public section

open Filter Set SimpleGraph

namespace AhlbergHoffman.A2.PartE

open AhlbergHoffman.Planar

variable {gp gm : ℕ → ℤ × ℤ}

private theorem pocket_pocketRay_zero (gp gm : ℕ → ℤ × ℤ) : pocketRay gp gm 0 = gp 0 := by
  simp [pocketRay]

private theorem pocket_pocketRay_succ (gp gm : ℕ → ℤ × ℤ) (k : ℕ) :
    pocketRay gp gm (k + 1) = gm k := by
  simp [pocketRay]

private theorem pocket_ne_of_disjoint (hdisj : Disjoint (Set.range gp) (Set.range gm))
    (i j : ℕ) : gp i ≠ gm j := fun h =>
  Set.disjoint_left.1 hdisj ⟨i, rfl⟩ ⟨j, h.symm⟩

private theorem pocket_treeLike (hgp : Planar.IsRay squareLattice gp)
    (hdisj : Disjoint (Set.range gp) (Set.range gm)) :
    TreeLike gp (pocketRay gp gm) := by
  intro i j h
  cases j with
  | zero =>
    rw [pocket_pocketRay_zero] at h
    have hi : i = 0 := hgp.injective (by simpa using h)
    subst hi
    refine ⟨rfl, fun k hk => ?_⟩
    obtain rfl : k = 0 := by omega
    exact (pocket_pocketRay_zero gp gm).symm
  | succ j =>
    rw [pocket_pocketRay_succ] at h
    exact absurd h (pocket_ne_of_disjoint hdisj i j)

private theorem pocket_ne (hdisj : Disjoint (Set.range gp) (Set.range gm)) :
    gp ≠ pocketRay gp gm := fun h => by
  have := congrFun h 1
  rw [pocket_pocketRay_succ] at this
  exact pocket_ne_of_disjoint hdisj 1 0 this

private theorem pocket_splitIndex (hdisj : Disjoint (Set.range gp) (Set.range gm)) :
    splitIndex gp (pocketRay gp gm) = 0 := by
  apply splitIndex_eq
  · intro k hk
    obtain rfl : k = 0 := by omega
    exact (pocket_pocketRay_zero gp gm).symm
  · rw [zero_add, pocket_pocketRay_succ]
    exact pocket_ne_of_disjoint hdisj 1 0

private theorem pocket_isRay (hgm : Planar.IsRay squareLattice gm)
    (hadj : squareLattice.Adj (gp 0) (gm 0)) (hdisj : Disjoint (Set.range gp) (Set.range gm)) :
    Planar.IsRay squareLattice (pocketRay gp gm) where
  adj n := by
    cases n with
    | zero => rw [zero_add, pocket_pocketRay_zero, pocket_pocketRay_succ]; exact hadj
    | succ n => rw [pocket_pocketRay_succ, pocket_pocketRay_succ]; exact hgm.adj n
  injective a b h := by
    cases a with
    | zero =>
      cases b with
      | zero => rfl
      | succ b =>
        rw [pocket_pocketRay_zero, pocket_pocketRay_succ] at h
        exact absurd h (pocket_ne_of_disjoint hdisj 0 b)
    | succ a =>
      cases b with
      | zero =>
        rw [pocket_pocketRay_zero, pocket_pocketRay_succ] at h
        exact absurd h.symm (pocket_ne_of_disjoint hdisj 0 a)
      | succ b =>
        rw [pocket_pocketRay_succ, pocket_pocketRay_succ] at h
        exact congrArg Nat.succ (hgm.injective h)

/-- The ray `gp 0, gm 0, gm 1, …` is a ray, tree-like with `gp`, different from `gp`, split from it
at index `0`, and coalescing with `gm`. -/
theorem pocketRay_facts (hgp : Planar.IsRay squareLattice gp) (hgm : Planar.IsRay squareLattice gm)
    (hadj : squareLattice.Adj (gp 0) (gm 0)) (hdisj : Disjoint (Set.range gp) (Set.range gm)) :
    Planar.IsRay squareLattice (pocketRay gp gm) ∧ TreeLike gp (pocketRay gp gm) ∧
      gp ≠ pocketRay gp gm ∧ splitIndex gp (pocketRay gp gm) = 0 ∧
      Coalesce (pocketRay gp gm) gm :=
  ⟨pocket_isRay hgm hadj hdisj, pocket_treeLike hgp hdisj, pocket_ne hdisj,
    pocket_splitIndex hdisj, 1, 0, fun k => by
      rw [add_comm, pocket_pocketRay_succ, zero_add]⟩

/-- The pocket line is a line, running in along `gp` and out along `gm`, with the range of the two
rays. -/
theorem pocketLineOfRays_facts (hgp : Planar.IsRay squareLattice gp)
    (hgm : Planar.IsRay squareLattice gm)
    (hadj : squareLattice.Adj (gp 0) (gm 0)) (hdisj : Disjoint (Set.range gp) (Set.range gm)) :
    IsLine squareLattice (pocketLineOfRays gp gm) ∧
      (∀ k : ℕ, pocketLineOfRays gp gm (-(k : ℤ)) = gp k) ∧
      (∀ k : ℕ, pocketLineOfRays gp gm ((k : ℤ) + 1) = gm k) ∧
      Set.range (pocketLineOfRays gp gm) = Set.range gp ∪ Set.range gm := by
  have h0 : gp 0 = pocketRay gp gm 0 := (pocket_pocketRay_zero gp gm).symm
  have hneg : ∀ k : ℕ, pocketLineOfRays gp gm (-(k : ℤ)) = gp k := fun k => by
    rw [pocketLineOfRays, lineOfRays_neg' h0 (pocket_ne hdisj), pocket_splitIndex hdisj, zero_add]
  have hpos : ∀ k : ℕ, pocketLineOfRays gp gm ((k : ℤ) + 1) = gm k := fun k => by
    have := lineOfRays_natCast gp (pocketRay gp gm) (k + 1)
    rw [pocket_splitIndex hdisj, zero_add, pocket_pocketRay_succ] at this
    rw [pocketLineOfRays]
    exact_mod_cast this
  refine ⟨isLine_lineOfRays hgp (pocket_isRay hgm hadj hdisj) h0 (pocket_treeLike hgp hdisj)
    (pocket_ne hdisj), hneg, hpos, ?_⟩
  apply Set.Subset.antisymm
  · intro z hz
    have := range_lineOfRays_subset gp (pocketRay gp gm) hz
    rcases this with hz | ⟨n, rfl⟩
    · exact Or.inl hz
    · cases n with
      | zero => exact Or.inl ⟨0, (pocket_pocketRay_zero gp gm).symm⟩
      | succ n => exact Or.inr ⟨n, (pocket_pocketRay_succ gp gm n).symm⟩
  · rintro z (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨-(k : ℤ), hneg k⟩
    · exact ⟨(k : ℤ) + 1, hpos k⟩

/-- No vertex lies on both sides of the pocket line. -/
theorem not_isLeftOf_and_isRightOf_pocketLineOfRays (hgp : Planar.IsRay squareLattice gp)
    (hgm : Planar.IsRay squareLattice gm) (hadj : squareLattice.Adj (gp 0) (gm 0))
    (hdisj : Disjoint (Set.range gp) (Set.range gm)) (z : ℤ × ℤ) :
    ¬ (IsLeftOf (pocketLineOfRays gp gm) z ∧ IsRightOf (pocketLineOfRays gp gm) z) :=
  AhlbergHoffman.A2.PartB.Late.not_isLeftOf_and_isRightOf_lineOfRays_of_treeLike hgp
    (pocket_isRay hgm hadj hdisj) (pocket_pocketRay_zero gp gm).symm (pocket_treeLike hgp hdisj)
    (pocket_ne hdisj) z

/-- The directions of `pocketRay gp gm` are those of `gm`, since the two agree after a shift. -/
theorem dir_pocketRay (gp gm : ℕ → ℤ × ℤ) : dir (pocketRay gp gm) = dir gm := by
  ext u
  simp only [dir, Set.mem_ofPred_eq, and_congr_right_iff]
  intro _
  have hshift : (fun k => unitDir (pocketRay gp gm (k + 1))) = fun k => unitDir (gm k) := by
    funext k
    rw [pocket_pocketRay_succ]
  have hmap : Filter.map (fun k => unitDir (pocketRay gp gm (k + 1))) atTop =
      Filter.map (fun k => unitDir (pocketRay gp gm k)) atTop := by
    have := Filter.map_map (f := atTop) (m := fun k : ℕ => k + 1)
      (m' := fun k => unitDir (pocketRay gp gm k))
    rw [Filter.map_add_atTop_eq_nat] at this
    exact this.symm
  rw [← hshift]
  unfold MapClusterPt
  rw [hmap]

end AhlbergHoffman.A2.PartE
