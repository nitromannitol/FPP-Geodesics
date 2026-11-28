/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Route.RayArcs
public import AhlbergHoffman.R418.Trap.Walk

/-!
# The first-neighbour rule from closed levels and prefixes between two members

First step of the proof of the interior-graph proposition: the Borel measurability of the first-neighbour rule, by a compactness
argument.

* `measurable_firstNeighbour_of_levels_route`: for `a` in the Borel set `A` some level `Lv m` contains `a`, the
  levels increase, the sets `S a m` decrease, consist of nearest-neighbour paths from `x` and are closed once
  `a ∈ Lv m`. Then some ray of `⋂ m, S a m` has first vertex `y` iff every `S a m` with `a ∈ Lv m` has one: the sets
  `S a m ∩ {γ_1 = y}` beyond a ready level are closed subsets of the compact box `pathBox x`, decreasing and
  nonempty, so their intersection is nonempty. The first neighbour is a function of the four first-step predicates,
  which are Borel in `a`.
* `pathPrefix_ne_cut_of_endsLE_between_route`: a ray `γ` with `lo ⪯ γ ⪯ hi` (cut at `E`, `lo ≁ E`) whose
  `m`-prefix is that of `E`, while those of `lo` and `hi` are not, is impossible: `γ ≁ E`, `γ ≠ lo, hi`; in the cut
  order at `lo`, `γ ⪯ hi ⪯ E` with `γ, E` in the cylinder of the prefix of `E`, which avoids the prefix of `lo`;
  cylinders are order-convex, so `hi` would be in it.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

open scoped Classical in
/-- The first neighbour as a function of the four first-step predicates. -/
noncomputable def t2GraphFirstOfPreds (Q : Fin 4 → Prop) : Fin 4 :=
  if h : ∃ i, Q i then
    (Finset.univ.filter Q).min' (by obtain ⟨i, hi⟩ := h; exact ⟨i, by simpa using hi⟩)
  else 0

theorem t2Graph_firstNeighbour_eq (S : Set Ray) (x : Vertex) :
    firstNeighbour S x = t2GraphFirstOfPreds fun i => ∃ γ ∈ S, γ 1 = x + unitStep i :=
  rfl

/-- A ray in the cylinder of `Q` has `Q` as its prefix. -/
theorem t2Graph_pathPrefix_eq_of_mem_cyl {ω : Config} {x : Vertex} {g : Ray} {Q : List Vertex}
    (hg : g ∈ cyl ω x Q) : pathPrefix g Q.length = Q :=
  List.ext_getElem (length_pathPrefix g Q.length) fun i _ h2 => by
    rw [getElem_pathPrefix]
    exact hg.2 i h2

open scoped Classical in
/-- The first-neighbour rule of the intersection of closed levels is Borel. -/
theorem measurable_firstNeighbour_of_levels_route {α : Type*} [MeasurableSpace α] (A : Set α)
    (hA : MeasurableSet A) (x : Vertex) (S : α → ℕ → Set Ray) (Lv : ℕ → Set α)
    (hLv : ∀ m, MeasurableSet (Lv m)) (hLvmono : ∀ m, Lv m ⊆ Lv (m + 1))
    (hanti : ∀ a m, S a (m + 1) ⊆ S a m)
    (hpath : ∀ a m, ∀ γ ∈ S a m, γ 0 = x ∧ ∀ k, grid.Adj (γ k) (γ (k + 1)))
    (hready : ∀ a ∈ A, ∃ m, a ∈ Lv m)
    (hclosed : ∀ a ∈ A, ∀ m, a ∈ Lv m → IsClosed (S a m))
    (hmeas : ∀ (m : ℕ) (y : Vertex),
      MeasurableSet {a | a ∈ A ∧ a ∈ Lv m ∧ (S a m ∩ {γ | γ 1 = y}).Nonempty}) :
    Measurable fun a => if a ∈ A then firstNeighbour (⋂ m, S a m) x else 0 := by
  have hSanti : ∀ a {m n : ℕ}, m ≤ n → S a n ⊆ S a m := by
    intro a m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact Subset.rfl
    | succ n _ ih => exact (hanti a n).trans ih
  have hLvmono' : ∀ {m n : ℕ}, m ≤ n → Lv m ⊆ Lv n := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact Subset.rfl
    | succ n _ ih => exact ih.trans (hLvmono n)
  have hcl1 : ∀ y : Vertex, IsClosed {γ : Ray | γ 1 = y} := fun y =>
    isClosed_eq (continuous_apply 1) continuous_const
  have hkey : ∀ a ∈ A, ∀ y : Vertex,
      (∃ γ ∈ ⋂ m, S a m, γ 1 = y) ↔ ∀ m, a ∈ Lv m → (S a m ∩ {γ | γ 1 = y}).Nonempty := by
    intro a ha y
    constructor
    · rintro ⟨γ, hγ, hγy⟩ m _
      exact ⟨γ, mem_iInter.1 hγ m, hγy⟩
    · intro h
      obtain ⟨m₀, hm₀⟩ := hready a ha
      have hLm : ∀ j, a ∈ Lv (m₀ + j) := fun j => hLvmono' (Nat.le_add_right m₀ j) hm₀
      have hsub : S a m₀ ∩ {γ : Ray | γ 1 = y} ⊆ R418.Trap.pathBox x := fun γ hγ =>
        R418.Trap.mem_pathBox (hpath a m₀ γ hγ.1).1 fun k => Or.inr ((hpath a m₀ γ hγ.1).2 k)
      obtain ⟨γ, hγ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        (fun j => S a (m₀ + j) ∩ {γ : Ray | γ 1 = y})
        (fun j => inter_subset_inter_left _ (hSanti a (by omega)))
        (fun j => h (m₀ + j) (hLm j))
        ((R418.Trap.isCompact_pathBox x).of_isClosed_subset ((hclosed a ha m₀ (hLm 0)).inter (hcl1 y))
          hsub)
        (fun j => (hclosed a ha (m₀ + j) (hLm j)).inter (hcl1 y))
      have hγ' := mem_iInter.1 hγ
      exact ⟨γ, mem_iInter.2 fun m => hSanti a (Nat.le_add_left m m₀) (hγ' m).1, (hγ' 0).2⟩
  have hE : ∀ y : Vertex, MeasurableSet {a | a ∈ A ∧ ∃ γ ∈ ⋂ m, S a m, γ 1 = y} := by
    intro y
    have heq : {a | a ∈ A ∧ ∃ γ ∈ ⋂ m, S a m, γ 1 = y} =
        A ∩ ⋂ m, ((Lv m)ᶜ ∪ {a | a ∈ A ∧ a ∈ Lv m ∧ (S a m ∩ {γ | γ 1 = y}).Nonempty}) := by
      ext a
      constructor
      · rintro ⟨ha, h⟩
        refine ⟨ha, mem_iInter.2 fun m => ?_⟩
        by_cases hm : a ∈ Lv m
        · exact Or.inr ⟨ha, hm, (hkey a ha y).1 h m hm⟩
        · exact Or.inl hm
      · rintro ⟨ha, h⟩
        refine ⟨ha, (hkey a ha y).2 fun m hm => ?_⟩
        rcases mem_iInter.1 h m with h | h
        · exact absurd hm h
        · exact h.2.2
    rw [heq]
    exact hA.inter (MeasurableSet.iInter fun m => (hLv m).compl.union (hmeas m y))
  have hvec : Measurable fun a => fun i : Fin 4 => a ∈ A ∧ ∃ γ ∈ ⋂ m, S a m, γ 1 = x + unitStep i :=
    measurable_pi_iff.2 fun i => measurableSet_setOfPred.1 (hE (x + unitStep i))
  have hfun : (fun a => if a ∈ A then firstNeighbour (⋂ m, S a m) x else 0) =
      fun a => if a ∈ A then
        t2GraphFirstOfPreds (fun i : Fin 4 => a ∈ A ∧ ∃ γ ∈ ⋂ m, S a m, γ 1 = x + unitStep i) else 0 := by
    funext a
    by_cases ha : a ∈ A
    · rw [ite_eq_left ha, ite_eq_left ha, t2Graph_firstNeighbour_eq]
      congr 1
      funext i
      exact propext ⟨fun h => ⟨ha, h⟩, fun h => h.2⟩
    · rw [ite_eq_right ha, ite_eq_right ha]
  rw [hfun]
  exact Measurable.ite hA ((measurable_of_finite t2GraphFirstOfPreds).comp hvec) measurable_const

/-- A ray between `lo` and `hi` in the cut order at `E` does not follow the `m`-prefix of `E` when `lo` and
`hi` do not. -/
theorem pathPrefix_ne_cut_of_endsLE_between_route {ω : Config} (hω : IsMetricConfig ω) {x : Vertex}
    {E lo hi γ : Ray} (hE : E ∈ rays ω x) (hlo : lo ∈ rays ω x) (hhi : hi ∈ rays ω x)
    (hγ : γ ∈ rays ω x) (hElo : ¬ Coalesce lo E) (h₁ : EndsLE E lo γ) (h₂ : EndsLE E γ hi) {m : ℕ}
    (hlo' : pathPrefix lo m ≠ pathPrefix E m) (hhi' : pathPrefix hi m ≠ pathPrefix E m) :
    pathPrefix γ m ≠ pathPrefix E m := by
  intro heq
  rcases h₁ with hc | hc | hccw1
  · have h := eq_of_coalesce_of_mem_rays hω hlo hγ hc
    exact hlo' (by rw [h]; exact heq)
  · exact hElo hc
  rcases h₂ with hc | hc | hccw2
  · have h := eq_of_coalesce_of_mem_rays hω hγ hhi hc
    exact hhi' (by rw [← h]; exact heq)
  · exact PartA.not_endsCCW_same (PartD.flowOrd_third hc hccw1)
  have hQ : pathPrefix E m ≠ pathPrefix lo (pathPrefix E m).length := by
    rw [length_pathPrefix]
    exact Ne.symm hlo'
  have hγc : γ ∈ cyl ω x (pathPrefix E m) := by
    rw [← heq]
    exact mem_cyl_pathPrefix hγ m
  have hEc : E ∈ cyl ω x (pathPrefix E m) := mem_cyl_pathPrefix hE m
  have h1 : EndsLE lo γ hi := Or.inr (Or.inr (rayArcs_ccw_mid hccw1 hccw2))
  have h2 : EndsLE lo hi E := Or.inr (Or.inr (PartA.endsCCW_trans hccw1 hccw2).rotate)
  have hhic := mem_cyl_of_endsLE hω hlo hQ hγc hEc hhi h1 h2
  have h3 := t2Graph_pathPrefix_eq_of_mem_cyl hhic
  rw [length_pathPrefix] at h3
  exact hhi' h3

end AhlbergHoffman.A2.PartE
