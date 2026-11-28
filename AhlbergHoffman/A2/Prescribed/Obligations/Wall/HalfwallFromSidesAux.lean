/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Prescribed.Core.Staircase
public import AhlbergHoffman.A2.PartA.NonAlternationAux
public import AhlbergHoffman.Infra.Planar.Line
public import AhlbergHoffman.Infra.RayGlue
public import AhlbergHoffman.Infra.Shape.Radial
public import AhlbergHoffman.R418.Trap.Walk

/-!
# Helpers for the half-wall inequality from the side bounds

Part II, Section 3.1. Deterministic walk facts about a geodesic walk `G` crossing a
line `ℓ` of the square lattice from a vertex of negative index to a vertex of nonnegative index:

* `halfwallAux_exists_cut`: the first vertex of `G` of nonnegative index, and the last vertex of `G` of
  negative index before it, with no vertex of `ℓ` strictly between them;
* `halfwallAux_side`: the walk between them lies in one closed side of `ℓ`;
* `halfwallAux_segment`: that walk is a geodesic segment;
* `halfwallAux_passageTime_split`: the passage time splits along the cut.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace AhlbergHoffman.A2.Prescribed

/-- A walk from a vertex of negative index to a vertex of nonnegative index of a line has a first
vertex `G.getVert j` of nonnegative index and a last vertex `G.getVert j'` of negative index before
it, and no vertex of the line strictly between them. -/
theorem halfwallAux_exists_cut {ℓ : ℤ → ℤ × ℤ} (hℓ : Planar.IsLine Planar.squareLattice ℓ)
    {p h : ℤ × ℤ} (G : grid.Walk p h) (i n : ℕ) (hi : 0 < i) (hp : p = ℓ (-(i : ℤ)))
    (hh : h = ℓ (n : ℤ)) :
    ∃ (j' j i' m : ℕ), j' < j ∧ j ≤ G.length ∧ 0 < i' ∧ G.getVert j' = ℓ (-(i' : ℤ)) ∧
      G.getVert j = ℓ (m : ℤ) ∧ ∀ t, j' < t → t < j → G.getVert t ∉ Set.range ℓ := by
  classical
  have hex : ∃ j, ∃ m : ℕ, G.getVert j = ℓ (m : ℤ) :=
    ⟨G.length, n, by rw [SimpleGraph.Walk.getVert_length, hh]⟩
  obtain ⟨⟨m, hm⟩, hmin⟩ : (∃ m : ℕ, G.getVert (Nat.find hex) = ℓ (m : ℤ)) ∧
      ∀ t < Nat.find hex, ¬ ∃ m : ℕ, G.getVert t = ℓ (m : ℤ) :=
    ⟨Nat.find_spec hex, fun t ht => Nat.find_min hex ht⟩
  have hjle : Nat.find hex ≤ G.length :=
    Nat.find_min' hex ⟨n, by rw [SimpleGraph.Walk.getVert_length, hh]⟩
  have hjpos : 0 < Nat.find hex := by
    by_contra h0
    have h0' : Nat.find hex = 0 := by omega
    rw [h0', SimpleGraph.Walk.getVert_zero, hp] at hm
    have := hℓ.injective hm
    omega
  set j := Nat.find hex with hjdef
  have hP0 : (G.getVert 0 ∈ Set.range ℓ) := by
    rw [SimpleGraph.Walk.getVert_zero, hp]
    exact ⟨_, rfl⟩
  have hspec := Nat.findGreatest_spec (P := fun t => G.getVert t ∈ Set.range ℓ) (n := j - 1)
    (Nat.zero_le _) hP0
  have hle := Nat.findGreatest_le (P := fun t => G.getVert t ∈ Set.range ℓ) (j - 1)
  set j' := Nat.findGreatest (fun t => G.getVert t ∈ Set.range ℓ) (j - 1) with hj'def
  obtain ⟨k'', hk''⟩ := hspec
  have hneg : k'' < 0 := by
    by_contra hk
    refine hmin j' (by omega) ⟨k''.toNat, ?_⟩
    rw [← hk'', Int.toNat_of_nonneg (by omega)]
  refine ⟨j', j, (-k'').toNat, m, by omega, hjle, by omega, ?_, hm, ?_⟩
  · rw [← hk'']
    congr 1
    omega
  · intro t ht1 ht2
    exact Nat.findGreatest_is_greatest (P := fun t => G.getVert t ∈ Set.range ℓ) (by omega)
      (by omega)

/-- The walk strictly between two consecutive visits of a line lies in one closed side of the line:
if no vertex of `G` at positions strictly between `j'` and `j` lies on `ℓ` while `G.getVert j'` and
`G.getVert j` do, all the vertices at positions `j' ≤ t ≤ j` lie in the closed left side, or all in the
closed right side. -/
theorem halfwallAux_side {ℓ : ℤ → ℤ × ℤ} (hℓ : Planar.IsLine Planar.squareLattice ℓ)
    {p h : ℤ × ℤ} (G : grid.Walk p h) {j' j : ℕ} {k' : ℤ} (hlt : j' < j) (hj : j ≤ G.length)
    (ha : G.getVert j' = ℓ k') (hb : G.getVert j ∈ Set.range ℓ)
    (hin : ∀ t, j' < t → t < j → G.getVert t ∉ Set.range ℓ) :
    (∀ t, j' ≤ t → t ≤ j → G.getVert t ∈ closedLeftSide ℓ) ∨
      (∀ t, j' ≤ t → t ≤ j → G.getVert t ∈ closedRightSide ℓ) := by
  have hg : grid = Planar.squareLattice := Glue.grid_eq_squareLattice
  have hadjAt : ∀ t, t < j → Planar.squareLattice.Adj (G.getVert t) (G.getVert (t + 1)) := by
    intro t ht
    rw [← hg]
    exact G.adj_getVert_succ (by omega)
  by_cases h1 : j' + 1 = j
  · left
    intro t ht1 ht2
    rcases (show t = j' ∨ t = j by omega) with rfl | rfl
    · exact range_subset_closedLeftSide ℓ ⟨k', ha.symm⟩
    · exact range_subset_closedLeftSide ℓ hb
  · have hy : G.getVert (j' + 1) ∉ Set.range ℓ := hin _ (by omega) (by omega)
    have hadj : Planar.squareLattice.Adj (ℓ k') (G.getVert (j' + 1)) := by
      rw [← ha]
      exact hadjAt j' hlt
    rcases Planar.isLeftNeighbor_or_isRightNeighbor hℓ hadj hy with hL | hR
    · left
      have key : ∀ t, j' + 1 ≤ t → t < j → Planar.IsLeftOf ℓ (G.getVert t) := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => intro _; exact hL.isLeftOf
        | succ t ht ih =>
          intro htj
          have ih' := ih (by omega)
          refine ih'.of_walk (hadjAt t (by omega)).toWalk ?_
          intro v hv
          simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.support_cons,
            SimpleGraph.Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl
          · exact ih'.notMem_range
          · exact hin _ (by omega) htj
      intro t ht1 ht2
      rcases (show t = j' ∨ t = j ∨ (j' + 1 ≤ t ∧ t < j) by omega) with rfl | rfl | ht
      · exact range_subset_closedLeftSide ℓ ⟨k', ha.symm⟩
      · exact range_subset_closedLeftSide ℓ hb
      · exact Or.inr (key t ht.1 ht.2)
    · right
      have key : ∀ t, j' + 1 ≤ t → t < j → Planar.IsRightOf ℓ (G.getVert t) := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => intro _; exact hR.isRightOf
        | succ t ht ih =>
          intro htj
          have ih' := ih (by omega)
          refine ih'.of_walk (hadjAt t (by omega)).toWalk ?_
          intro v hv
          simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.support_cons,
            SimpleGraph.Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl
          · exact ih'.notMem_range
          · exact hin _ (by omega) htj
      intro t ht1 ht2
      rcases (show t = j' ∨ t = j ∨ (j' + 1 ≤ t ∧ t < j) by omega) with rfl | rfl | ht
      · exact range_subset_closedRightSide ℓ ⟨k', ha.symm⟩
      · exact range_subset_closedRightSide ℓ hb
      · exact Or.inr (key t ht.1 ht.2)

/-- A segment of a geodesic walk between two of its vertices is a geodesic walk through vertices of
the original at positions between the two. -/
theorem halfwallAux_segment {ω : Config} {p h : ℤ × ℤ} {G : grid.Walk p h} (hG : IsGeodesic ω G)
    {j' j : ℕ} (hle : j' ≤ j) (hj : j ≤ G.length) :
    ∃ seg : grid.Walk (G.getVert j') (G.getVert j), IsGeodesic ω seg ∧
      ∀ z ∈ seg.support, ∃ t, j' ≤ t ∧ t ≤ j ∧ G.getVert t = z := by
  have e1 : (G.take j).getVert j' = G.getVert j' := by
    rw [SimpleGraph.Walk.take_getVert, inf_of_le_right hle]
  refine ⟨((G.take j).drop j').copy e1 rfl, ?_, ?_⟩
  · have hd := R418.Trap.isGeodesic_drop (R418.Trap.isGeodesic_take hG j) j'
    unfold IsGeodesic at hd ⊢
    rw [Glue.walkCost_copy, hd, e1]
  · intro z hz
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.mem_support_iff_exists_getVert] at hz
    obtain ⟨n, hn, hnl⟩ := hz
    rw [SimpleGraph.Walk.drop_length, SimpleGraph.Walk.take_length] at hnl
    rw [SimpleGraph.Walk.drop_getVert, SimpleGraph.Walk.take_getVert] at hn
    have hjmin : j ⊓ G.length = j := inf_of_le_left hj
    rw [hjmin] at hnl
    refine ⟨j' + n, by omega, by omega, ?_⟩
    rw [← hn, inf_of_le_right (by omega)]

/-- The passage time along a geodesic walk splits at two of its vertices. -/
theorem halfwallAux_passageTime_split {ω : Config} {p h : ℤ × ℤ} {G : grid.Walk p h}
    (hG : IsGeodesic ω G) {j' j : ℕ} (hle : j' ≤ j) (hj : j ≤ G.length) :
    (passageTime ω p (G.getVert j') : ℝ) + passageTime ω (G.getVert j') (G.getVert j) +
      passageTime ω (G.getVert j) h = passageTime ω p h := by
  have h1 := PartA.passageTime_add_of_mem_support G hG
    (SimpleGraph.Walk.getVert_mem_support G j)
  have hmem : G.getVert j' ∈ (G.take j).support := by
    rw [SimpleGraph.Walk.mem_support_iff_exists_getVert]
    refine ⟨j', ?_, ?_⟩
    · rw [SimpleGraph.Walk.take_getVert, inf_of_le_right hle]
    · rw [SimpleGraph.Walk.take_length, inf_of_le_left hj]
      exact hle
  have h2 := PartA.passageTime_add_of_mem_support (G.take j) (R418.Trap.isGeodesic_take hG j) hmem
  linarith only [h1, h2]

end AhlbergHoffman.A2.Prescribed
