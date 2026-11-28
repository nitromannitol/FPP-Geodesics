/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Infra.RayGlue
public import AhlbergHoffman.Infra.Shape.Lattice

/-!
# Helpers: a branching site of two bigeodesics lies in a tree rooted on the boundary

For two injective bigeodesics `p, q` that agree up to the branching site `x = p 0 = q 0` and leave it by
different steps, the first visit `a = p (-m)` of the common past to the boundary of a box, and the first visits
`p s`, `q t` of the two forward paths to the same boundary, give two geodesic walks from `a` that agree up to
`x` at index `m` and separate there.
-/

@[expose] public section

open SimpleGraph

namespace AhlbergHoffman.Ordinary.BranchCountOnBoundaryAux

/-! ### Finite segments of a bigeodesic -/

theorem adj_of_isBigeodesic {ω : Config} {g : ℤ → ℤ × ℤ} (hg : IsBigeodesic ω g) (i : ℤ) :
    grid.Adj (g i) (g (i + 1)) := by
  simpa only [Nat.cast_zero, Nat.cast_one, add_zero, zero_add] using (hg i).choose 0

theorem isGeodesic_copy {ω : Config} {u v u' v' : ℤ × ℤ} {p : grid.Walk u v}
    (hu : u = u') (hv : v = v') (hp : IsGeodesic ω p) : IsGeodesic ω (p.copy hu hv) := by
  cases hu
  cases hv
  exact hp

theorem getVert_raySegment (g : ℕ → ℤ × ℤ) (hg : ∀ k, grid.Adj (g k) (g (k + 1)))
    (a n k : ℕ) (hk : k ≤ n) : (raySegment g hg a n).getVert k = g (a + k) := by
  rw [Walk.getVert_eq_support_getElem _ (by rw [Glue.length_raySegment]; exact hk)]
  simp only [Glue.support_raySegment, List.getElem_map, List.getElem_range]

/-- The segment of a bigeodesic from index `i` of length `n` is a geodesic walk with the expected vertices. -/
theorem exists_segment {ω : Config} {g : ℤ → ℤ × ℤ} (hg : IsBigeodesic ω g) (i : ℤ) (n : ℕ) :
    ∃ w : grid.Walk (g i) (g (i + n)), IsGeodesic ω w ∧ w.length = n ∧
      ∀ k : ℕ, k ≤ n → w.getVert k = g (i + k) := by
  obtain ⟨hadj, hgeo⟩ := hg i
  refine ⟨(raySegment (fun k : ℕ => g (i + k)) hadj 0 n).copy (by simp) (by simp), ?_, ?_, ?_⟩
  · exact isGeodesic_copy _ _ (by simpa using hgeo 0 n)
  · simp [Glue.length_raySegment]
  · intro k hk
    rw [Walk.getVert_copy, getVert_raySegment _ _ _ _ _ hk]
    simp

theorem exists_segment_between {ω : Config} {g : ℤ → ℤ × ℤ} (hg : IsBigeodesic ω g) (i j : ℤ)
    (hij : i ≤ j) :
    ∃ w : grid.Walk (g i) (g j), IsGeodesic ω w ∧ w.length = (j - i).toNat ∧
      ∀ k : ℕ, k ≤ (j - i).toNat → w.getVert k = g (i + k) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, j = i + n := ⟨(j - i).toNat, by omega⟩
  subst hn
  obtain ⟨w, h1, h2, h3⟩ := exists_segment hg i n
  refine ⟨w, h1, ?_, ?_⟩
  · simpa using h2
  · simpa using h3

/-! ### Two geodesic walks from the boundary that separate at the branching site -/

theorem branch_walks {ω : Config} {p q : ℤ → ℤ × ℤ} (hp : IsBigeodesic ω p) (hq : IsBigeodesic ω q)
    (hpq : ∀ i : ℤ, i ≤ 0 → p i = q i) (hne : p 1 ≠ q 1) (m s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∃ (w₁ : grid.Walk (p (-m)) (p s)) (w₂ : grid.Walk (p (-m)) (q t)),
      IsGeodesic ω w₁ ∧ IsGeodesic ω w₂ ∧ ∃ i : ℕ, i + 1 ≤ w₁.length ∧ i + 1 ≤ w₂.length ∧
        w₁.getVert i = p 0 ∧ w₂.getVert i = p 0 ∧ w₁.getVert (i + 1) ≠ w₂.getVert (i + 1) := by
  obtain ⟨w₁, g1, l1, v1⟩ := exists_segment_between hp (-(m : ℤ)) s (by omega)
  obtain ⟨w₀, g2, l2, v2⟩ := exists_segment_between hq (-(m : ℤ)) t (by omega)
  have e : p (-(m : ℤ)) = q (-(m : ℤ)) := hpq _ (by omega)
  have e0 : p 0 = q 0 := hpq 0 le_rfl
  have h0 : (-(m : ℤ) + ((m : ℕ) : ℤ)) = 0 := by ring
  have h1 : (-(m : ℤ) + ((m + 1 : ℕ) : ℤ)) = 1 := by push_cast; ring
  refine ⟨w₁, w₀.copy e.symm rfl, g1, isGeodesic_copy _ _ g2, m, ?_, ?_, ?_, ?_, ?_⟩
  · rw [l1]; omega
  · rw [Walk.length_copy, l2]; omega
  · rw [v1 m (by omega), h0]
  · rw [Walk.getVert_copy, v2 m (by omega), h0, e0]
  · rw [Walk.getVert_copy, v1 (m + 1) (by omega), v2 (m + 1) (by omega), h1]
    simpa [h1] using hne

/-! ### First visits to the boundary -/

theorem supNorm_le_succ_of_adj {x y : ℤ × ℤ} (h : grid.Adj x y) :
    Shape.supNorm y ≤ Shape.supNorm x + 1 := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  simp only [grid, SimpleGraph.fromRel_adj, Prod.mk.injEq, Prod.mk_add_mk] at h
  simp only [Shape.supNorm]
  omega

/-- An injective nearest-neighbour path starting inside the box of radius `N` has a first visit
to the sphere of radius `N`. -/
theorem exists_first_hit (f : ℕ → ℤ × ℤ) (hinj : Function.Injective f)
    (hadj : ∀ k, grid.Adj (f k) (f (k + 1))) (N : ℕ) (h0 : Shape.supNorm (f 0) < N) :
    ∃ m : ℕ, 1 ≤ m ∧ Shape.supNorm (f m) = N := by
  classical
  have hex : ∃ m : ℕ, N ≤ Shape.supNorm (f m) := by
    by_contra hcon
    push Not at hcon
    have hsub : Set.range f ⊆ (Shape.box N : Set (ℤ × ℤ)) := by
      rintro _ ⟨k, rfl⟩
      exact Finset.mem_coe.2 (Shape.mem_box (hcon k).le)
    exact (Set.infinite_range_of_injective hinj) ((Shape.box N).finite_toSet.subset hsub)
  have hne : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h] at this
    omega
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hlt : Shape.supNorm (f k) < N := by
    have := Nat.find_min hex (show k < Nat.find hex by omega)
    omega
  have hge : N ≤ Shape.supNorm (f (k + 1)) := by
    have := Nat.find_spec hex
    rwa [hk] at this
  have := supNorm_le_succ_of_adj (hadj k)
  exact ⟨k + 1, by omega, by omega⟩

theorem exists_forward_hit {ω : Config} {p : ℤ → ℤ × ℤ} (hp : IsBigeodesic ω p)
    (hinj : Function.Injective p) (N : ℕ) (h0 : Shape.supNorm (p 0) < N) :
    ∃ s : ℕ, 1 ≤ s ∧ Shape.supNorm (p s) = N := by
  refine exists_first_hit (fun k : ℕ => p k) ?_ ?_ N (by simpa using h0)
  · intro a b hab
    exact_mod_cast hinj hab
  · intro k
    simpa using adj_of_isBigeodesic hp (k : ℤ)

theorem exists_backward_hit {ω : Config} {p : ℤ → ℤ × ℤ} (hp : IsBigeodesic ω p)
    (hinj : Function.Injective p) (N : ℕ) (h0 : Shape.supNorm (p 0) < N) :
    ∃ m : ℕ, 1 ≤ m ∧ Shape.supNorm (p (-(m : ℤ))) = N := by
  refine exists_first_hit (fun k : ℕ => p (-(k : ℤ))) ?_ ?_ N (by simpa using h0)
  · intro a b hab
    have := hinj hab
    omega
  · intro k
    have h := (adj_of_isBigeodesic hp (-((k + 1 : ℕ) : ℤ))).symm
    have e : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by push_cast; ring
    rw [e] at h
    exact h

/-! ### The retained endpoints and the branching sites of a tree -/

/-- The endpoints on the sphere of radius `N` retained for `a`: those reached after `a` by an injective
bigeodesic through `a`. -/
def ret (ω : Config) (N : ℕ) (a : ℤ × ℤ) : Set (ℤ × ℤ) :=
  {b : ℤ × ℤ | Shape.supNorm b = N ∧ ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g ∧
    ∃ i j : ℤ, i < j ∧ g i = a ∧ g j = b}

theorem ret_finite (ω : Config) (N : ℕ) (a : ℤ × ℤ) : (ret ω N a).Finite :=
  (Shape.box N).finite_toSet.subset fun _ hb => Finset.mem_coe.2 (Shape.mem_box (le_of_eq hb.1))

/-- The retained endpoints as a finset. -/
noncomputable def retFinset (ω : Config) (N : ℕ) (a : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (ret_finite ω N a).toFinset

theorem retFinset_card (ω : Config) (N : ℕ) (a : ℤ × ℤ) :
    (retFinset ω N a).card = (ret ω N a).ncard :=
  (Set.ncard_eq_toFinset_card (ret ω N a) (ret_finite ω N a)).symm

theorem mem_retFinset {ω : Config} {N : ℕ} {a b : ℤ × ℤ} :
    b ∈ retFinset ω N a ↔ b ∈ ret ω N a :=
  (ret_finite ω N a).mem_toFinset

/-- The sites at which two geodesic walks from `a` to points of `S` pass through the same site at the same
index and leave it by different steps. -/
def branchSet (ω : Config) (a : ℤ × ℤ) (S : Finset (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  {x : ℤ × ℤ | ∃ b₁ ∈ S, ∃ b₂ ∈ S, ∃ (p₁ : grid.Walk a b₁) (p₂ : grid.Walk a b₂),
    IsGeodesic ω p₁ ∧ IsGeodesic ω p₂ ∧ ∃ i : ℕ, i + 1 ≤ p₁.length ∧ i + 1 ≤ p₂.length ∧
      p₁.getVert i = x ∧ p₂.getVert i = x ∧ p₁.getVert (i + 1) ≠ p₂.getVert (i + 1)}

/-- A branching site of two bigeodesics in the box of radius `n` is a branching site of the tree rooted at the
first visit of the common past to the boundary of the box of radius `2 n`, with both forward endpoints
retained. -/
theorem exists_boundary_root {ω : Config} {n : ℕ} (hn : 1 ≤ n) {x : ℤ × ℤ}
    (hx : Shape.supNorm x ≤ n)
    (hX : ∃ p q : ℤ → ℤ × ℤ, Function.Injective p ∧ IsBigeodesic ω p ∧ Function.Injective q ∧
      IsBigeodesic ω q ∧ p 0 = x ∧ q 0 = x ∧ (∀ i : ℤ, i ≤ 0 → p i = q i) ∧ p 1 ≠ q 1) :
    ∃ a : ℤ × ℤ, Shape.supNorm a = 2 * n ∧ x ∈ branchSet ω a (retFinset ω (2 * n) a) := by
  obtain ⟨p, q, hpi, hp, hqi, hq, hp0, hq0, hpq, hne⟩ := hX
  have hxp : Shape.supNorm (p 0) < 2 * n := by rw [hp0]; omega
  have hxq : Shape.supNorm (q 0) < 2 * n := by rw [hq0]; omega
  obtain ⟨m, hm1, hm⟩ := exists_backward_hit hp hpi (2 * n) hxp
  obtain ⟨s, hs1, hs⟩ := exists_forward_hit hp hpi (2 * n) hxp
  obtain ⟨t, ht1, ht⟩ := exists_forward_hit hq hqi (2 * n) hxq
  obtain ⟨w₁, w₂, g1, g2, i, hl1, hl2, hv1, hv2, hne'⟩ := branch_walks hp hq hpq hne m s t hs1 ht1
  refine ⟨p (-(m : ℤ)), hm, p s, mem_retFinset.2 ⟨hs, p, hpi, hp, -(m : ℤ), s, by omega, rfl, rfl⟩,
    q t, mem_retFinset.2 ⟨ht, q, hqi, hq, -(m : ℤ), t, by omega, (hpq _ (by omega)).symm, rfl⟩,
    w₁, w₂, g1, g2, i, hl1, hl2, by rw [hv1, hp0], by rw [hv2, hp0], hne'⟩

end AhlbergHoffman.Ordinary.BranchCountOnBoundaryAux
