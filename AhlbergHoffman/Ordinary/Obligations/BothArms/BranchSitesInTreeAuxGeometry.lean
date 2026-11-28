/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Bigeo.Part2.ForkCountAux
public import AhlbergHoffman.R418.Trap.Walk

/-!
# Helpers for the count of branching sites

Source: Part I, Section 10 (the union of the finite geodesics from `a` to the
retained vertices is a finite tree; at most as many branching vertices as retained endpoints).

With unique finite geodesics, the geodesics `π i` from `a` to the points `b i` (`i` in a finite index type) form a
finite rooted tree (`treeData`): two geodesics from `a` through a common site have the same index there and the
same prefix (`prefix_eq_of_getVert_eq`). Continued past their ends by fresh points, they become rays satisfying
the hypotheses of `ForkCount.TreeData.leaf_count`, which bounds the number of sites with two distinct children by
the number of leaves minus one.
-/

@[expose] public section

namespace AhlbergHoffman.Ordinary.BranchSitesInTreeAux

open AhlbergHoffman AhlbergHoffman.Bigeo.Part2.ForkCount

variable {ω : Config}

/-- With unique finite geodesics, two geodesics from `a` through a common site reach it at the same index and
agree up to there. -/
theorem prefix_eq_of_getVert_eq (huniq : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    {a y z : ℤ × ℤ} {p : grid.Walk a y} {q : grid.Walk a z} (hp : IsGeodesic ω p) (hq : IsGeodesic ω q)
    {k m : ℕ} (hk : k ≤ p.length) (hm : m ≤ q.length) (h : p.getVert k = q.getVert m) :
    k = m ∧ ∀ t ≤ k, p.getVert t = q.getVert t := by
  have h1 : IsGeodesic ω ((p.take k).copy rfl h) := by
    have := R418.Trap.isGeodesic_take hp k
    unfold IsGeodesic at this ⊢
    rw [Glue.walkCost_copy, this, h]
  have heq := (huniq _ _).unique h1 (R418.Trap.isGeodesic_take hq m)
  have hl := congrArg SimpleGraph.Walk.length heq
  simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length] at hl
  have hkm : k = m := by omega
  refine ⟨hkm, fun t ht => ?_⟩
  have hv := congrArg (fun r => SimpleGraph.Walk.getVert r t) heq
  simp only [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.take_getVert, min_eq_right ht,
    min_eq_right (hkm ▸ ht)] at hv
  exact hv

section Rays

variable {ι : Type*} {a : ℤ × ℤ} {b : ι → ℤ × ℤ} (π : ∀ i, grid.Walk a (b i))

/-- The `k`-th vertex of the walk `π i`, continued after its end by fresh points `(i, k)`. -/
def ray (i : ι) (k : ℕ) : (ℤ × ℤ) ⊕ (ι × ℕ) :=
  if k ≤ (π i).length then Sum.inl ((π i).getVert k) else Sum.inr (i, k)

/-- The length of the walk `π i`: the index after which the ray `ray π i` consists of fresh points. -/
def len (i : ι) : ℕ := (π i).length

variable {π}

theorem ray_of_le {i : ι} {k : ℕ} (hk : k ≤ (π i).length) :
    ray π i k = Sum.inl ((π i).getVert k) := ite_eq_left hk

theorem ray_of_not_le {i : ι} {k : ℕ} (hk : ¬ k ≤ (π i).length) : ray π i k = Sum.inr (i, k) :=
  ite_eq_right hk

/-- With unique finite geodesics, the geodesics from `a`, continued by fresh points, form a tree of rays rooted
at `a`. -/
theorem treeData (huniq : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    (hπ : ∀ i, IsGeodesic ω (π i)) : TreeData (ray π) (Sum.inl a) := by
  refine ⟨fun i => ?_, fun i j k m h => ?_⟩
  · rw [ray_of_le (Nat.zero_le _)]
    simp
  · by_cases hk : k ≤ (π i).length <;> by_cases hm : m ≤ (π j).length
    · rw [ray_of_le hk, ray_of_le hm] at h
      obtain ⟨hkm, ht⟩ := prefix_eq_of_getVert_eq huniq (hπ i) (hπ j) hk hm (Sum.inl.inj h)
      refine ⟨hkm, fun t htk => ?_⟩
      rw [ray_of_le (htk.trans hk), ray_of_le (htk.trans (hkm ▸ hm))]
      exact congrArg Sum.inl (ht t htk)
    · rw [ray_of_le hk, ray_of_not_le hm] at h
      exact absurd h (by simp)
    · rw [ray_of_not_le hk, ray_of_le hm] at h
      exact absurd h (by simp)
    · rw [ray_of_not_le hk, ray_of_not_le hm] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj h)
      exact ⟨rfl, fun _ _ => rfl⟩

/-- A step `k → k + 1` of a geodesic from `a` to one of the points `b i` is an edge from a vertex to a child of
it in the tree. -/
theorem child_of_walk (huniq : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    (hπ : ∀ i, IsGeodesic ω (π i)) {i : ι} {p : grid.Walk a (b i)} (hp : IsGeodesic ω p) {k : ℕ}
    (hk : k + 1 ≤ p.length) :
    Child (ray π) (len π) (Sum.inl (p.getVert (k + 1))) (Sum.inl (p.getVert k)) := by
  obtain rfl : p = π i := (huniq a (b i)).unique hp (hπ i)
  refine ⟨i, k, hk, ?_, ?_⟩
  · rw [ray_of_le (by omega)]
  · rw [ray_of_le hk]

end Rays

/-- The sites at which two geodesic walks from `a` to points of `S` pass through `x` at the same index and leave
it by different steps. -/
def branchSites (ω : Config) (a : ℤ × ℤ) (S : Finset (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  {x : ℤ × ℤ | ∃ b₁ ∈ S, ∃ b₂ ∈ S, ∃ (p₁ : grid.Walk a b₁) (p₂ : grid.Walk a b₂),
    IsGeodesic ω p₁ ∧ IsGeodesic ω p₂ ∧ ∃ i : ℕ, i + 1 ≤ p₁.length ∧ i + 1 ≤ p₂.length ∧
      p₁.getVert i = x ∧ p₂.getVert i = x ∧ p₁.getVert (i + 1) ≠ p₂.getVert (i + 1)}

/-- **At most as many branching sites as endpoints, minus one**: the tree of geodesics from `a` to the points of
`S` has at most `|S|` leaves, and at least one more leaf than branching sites. -/
theorem encard_branchSites_le (huniq : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    (a : ℤ × ℤ) (S : Finset (ℤ × ℤ)) :
    (branchSites ω a S).encard ≤ ((S.card - 1 : ℕ) : ℕ∞) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · have : branchSites ω a ∅ = ∅ := by
      ext x
      simp [branchSites]
    simp [this]
  have : Nonempty S := hne.to_subtype
  let π : ∀ i : S, grid.Walk a i.1 := fun i => (huniq a i.1).choose
  have hπ : ∀ i, IsGeodesic ω (π i) := fun i => (huniq a i.1).choose_spec.1
  have htree := treeData huniq hπ
  have hchild : ∀ x ∈ branchSites ω a S, ∃ u u', u ≠ u' ∧ Child (ray π) (len π) u (Sum.inl x) ∧
      Child (ray π) (len π) u' (Sum.inl x) := by
    rintro x ⟨b₁, hb₁, b₂, hb₂, p₁, p₂, hp₁, hp₂, i, hi₁, hi₂, hx₁, hx₂, hne⟩
    refine ⟨Sum.inl (p₁.getVert (i + 1)), Sum.inl (p₂.getVert (i + 1)), fun h => hne (Sum.inl.inj h),
      ?_, ?_⟩
    · have := child_of_walk huniq hπ (i := ⟨b₁, hb₁⟩) hp₁ hi₁
      rwa [hx₁] at this
    · have := child_of_walk huniq hπ (i := ⟨b₂, hb₂⟩) hp₂ hi₂
      rwa [hx₂] at this
  have hfin : (branchSites ω a S).Finite := by
    refine ((verts (ray π) (len π)).finite_toSet.preimage Sum.inl_injective.injOn).subset ?_
    intro x hx
    obtain ⟨u, u', -, h1, -⟩ := hchild x hx
    exact (htree.child_mem h1).2.2
  let S' : Finset ((ℤ × ℤ) ⊕ (S × ℕ)) := hfin.toFinset.map ⟨Sum.inl, Sum.inl_injective⟩
  have hS : ∀ s ∈ S', s ∈ verts (ray π) (len π) ∧ ∃ u u', u ≠ u' ∧ Child (ray π) (len π) u s ∧
      Child (ray π) (len π) u' s := by
    intro s hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hs
    obtain ⟨u, u', hne, h1, h2⟩ := hchild x (hfin.mem_toFinset.1 hx)
    exact ⟨(htree.child_mem h1).2.2, u, u', hne, h1, h2⟩
  have h1 := htree.leaf_count S' hS
  have h2 : (leaves (ray π) (len π)).card ≤ S.card := by
    calc (leaves (ray π) (len π)).card
        ≤ (Finset.univ.image fun i : S => ray π i (len π i)).card := by
          refine Finset.card_le_card fun v hv => ?_
          obtain ⟨i, hi⟩ := exists_of_mem_leaves hv
          exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩
      _ ≤ (Finset.univ : Finset S).card := Finset.card_image_le
      _ = S.card := by simp
  have h3 : S'.card = hfin.toFinset.card := Finset.card_map _
  rw [hfin.encard_eq_coe_toFinset_card]
  exact_mod_cast (by omega : hfin.toFinset.card ≤ S.card - 1)

end AhlbergHoffman.Ordinary.BranchSitesInTreeAux
