/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartB.IdealAux.SectorOrder

/-!
# Cylinders inside a strict interval of ends

A prefix differing from both boundary prefixes extends beyond both splitting indices. The rooted
tree order is therefore constant throughout its cylinder. This uses the direct prefix comparison,
without the order-convexity of cut-avoiding cylinders.
-/

@[expose] public section

open AhlbergHoffman.Planar Set

namespace AhlbergHoffman.A2.PartD

private theorem fusionRoute_prefix_length (g : ℕ → ℤ × ℤ) (k : ℕ) :
    (pathPrefix g k).length = k := by
  simp only [pathPrefix, List.length_map, List.length_range]

private theorem fusionRoute_prefix_get (g : ℕ → ℤ × ℤ) (k i : ℕ)
    (hi : i < (pathPrefix g k).length) : (pathPrefix g k)[i] = g (i + 1) := by
  simp only [pathPrefix, List.getElem_map, List.getElem_range]

/-- An interior path has a finite prefix different from both boundary prefixes. -/
theorem exists_pathPrefix_ne_of_endsCCW {L g U : ℕ → ℤ × ℤ} (hL0 : L 0 = g 0) (hU0 : U 0 = g 0)
    (hLgU : EndsCCW L g U) :
    ∃ k, pathPrefix g k ≠ pathPrefix L k ∧ pathPrefix g k ≠ pathPrefix U k := by
  let k := max (splitIndex L g) (splitIndex U g) + 1
  have hLk : splitIndex L g < k := by dsimp only [k]; omega
  have hUk : splitIndex U g < k := by dsimp only [k]; omega
  refine ⟨k, ?_, ?_⟩
  · intro heq
    have hget := congrArg (fun l : List (ℤ × ℤ) => l[splitIndex L g]?) heq
    have hi : splitIndex L g < (pathPrefix g k).length := by rw [fusionRoute_prefix_length]; exact hLk
    have hi' : splitIndex L g < (pathPrefix L k).length := by rw [fusionRoute_prefix_length]; exact hLk
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', fusionRoute_prefix_get,
      fusionRoute_prefix_get, Option.some.injEq] at hget
    exact (splitIndex_spec hL0 hLgU.distinct.1).2 hget.symm
  · intro heq
    have hget := congrArg (fun l : List (ℤ × ℤ) => l[splitIndex U g]?) heq
    have hi : splitIndex U g < (pathPrefix g k).length := by rw [fusionRoute_prefix_length]; exact hUk
    have hi' : splitIndex U g < (pathPrefix U k).length := by rw [fusionRoute_prefix_length]; exact hUk
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', fusionRoute_prefix_get,
      fusionRoute_prefix_get, Option.some.injEq] at hget
    exact (splitIndex_spec hU0 hLgU.distinct.2.1.symm).2 hget.symm

private theorem fusionRoute_split_lt_of_prefix_ne {ω : Config} {v : ℤ × ℤ}
    {E g : ℕ → ℤ × ℤ} (hE0 : E 0 = g 0) (hEg : E ≠ g) {Q : List (ℤ × ℤ)}
    (hg : g ∈ cyl ω v Q) (hQ : Q ≠ pathPrefix E Q.length) : splitIndex E g < Q.length := by
  by_contra hnot
  have hsp := (splitIndex_spec hE0 hEg).1
  apply hQ
  apply List.ext_getElem
  · exact (fusionRoute_prefix_length E Q.length).symm
  · intro i hi hi'
    rw [fusionRoute_prefix_get]
    exact (hg.2 i hi).symm.trans (hsp (i + 1) (by omega)).symm

/-- Every path in a cylinder avoiding the two boundary prefixes has the same strict end comparison. -/
theorem forall_endsCCW_of_mem_cyl {ω : Config} (hω : IsMetricConfig ω) {v : ℤ × ℤ}
    {L U g : ℕ → ℤ × ℤ} (hL : L ∈ rays ω v) (hU : U ∈ rays ω v) (hLgU : EndsCCW L g U)
    {Q : List (ℤ × ℤ)} (hg : g ∈ cyl ω v Q) (hQL : Q ≠ pathPrefix L Q.length)
    (hQU : Q ≠ pathPrefix U Q.length) :
    ∀ g' ∈ cyl ω v Q, EndsCCW L g' U := by
  have hL0 := hL.1.trans hg.1.1.symm
  have hU0 := hU.1.trans hg.1.1.symm
  have hLsplit := fusionRoute_split_lt_of_prefix_ne hL0 hLgU.distinct.1 hg hQL
  have hUsplit := fusionRoute_split_lt_of_prefix_ne hU0 hLgU.distinct.2.1.symm hg hQU
  intro g' hg'
  have hag : AgreeUpTo g' g (max (splitIndex L g) (splitIndex U g) + 1) := by
    intro i hi
    cases i with
    | zero => exact hg'.1.1.trans hg.1.1.symm
    | succ i => exact (hg'.2 i (by omega)).trans (hg.2 i (by omega)).symm
  exact (PartB.Ideal.endsCCW_iff_of_agreeUpTo hω hL hU hg.1 hg'.1
    hLgU.distinct.1 hLgU.distinct.2.1.symm hag).2 hLgU

end AhlbergHoffman.A2.PartD
