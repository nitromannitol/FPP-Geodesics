/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Wedge
public import AhlbergHoffman.R418.Trap.Walk

/-! # Splicing a simple finite path to the first ray vertex it visits -/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartB.Transfer

open AhlbergHoffman.Planar

/-- A finite simple path ending on a ray can be spliced to that ray at its
first visit. A prefix avoiding the ray is retained. The resulting ray is
asserted to be simple and adjacent, without any minimizing assertion. -/
theorem exists_planar_ray_of_walk_to_ray {x y : ℤ × ℤ} (p : grid.Walk x y)
    (hp : p.IsPath) {b : ℕ → ℤ × ℤ} (hb : Planar.IsRay squareLattice b)
    (hy : y ∈ range b) (m : ℕ) (havoid : ∀ j ≤ m, p.getVert j ∉ range b) :
    ∃ (q : ℕ → ℤ × ℤ) (I J : ℕ), m < I ∧ I ≤ p.length ∧ q 0 = x ∧
      Planar.IsRay squareLattice q ∧ (∀ j < I, q j = p.getVert j) ∧
      ∀ n, q (I + n) = b (J + n) := by
  classical
  have hex : ∃ i, i ≤ p.length ∧ p.getVert i ∈ range b :=
    ⟨p.length, le_rfl, by simpa only [SimpleGraph.Walk.getVert_length] using hy⟩
  let I := Nat.find hex
  have hI := Nat.find_spec hex
  obtain ⟨J, hJ⟩ := hI.2
  have hcut : ∀ j < I, p.getVert j ∉ range b := by
    intro j hj hmem
    exact Nat.find_min hex hj ⟨by omega, hmem⟩
  have hmI : m < I := by
    by_contra h
    exact havoid I (by omega) hI.2
  let q : ℕ → ℤ × ℤ := fun j =>
    if j < I then p.getVert j else b (J + (j - I))
  have hpre : ∀ j < I, q j = p.getVert j := by
    intro j hj
    exact ite_eq_left hj
  have htail : ∀ j ≥ I, q j = b (J + (j - I)) := by
    intro j hj
    exact ite_eq_right (by omega)
  have hqadj : ∀ j, squareLattice.Adj (q j) (q (j + 1)) := by
    intro j
    by_cases hj : j < I
    · rw [hpre j hj]
      have hpstep : squareLattice.Adj (p.getVert j) (p.getVert (j + 1)) := by
        simpa only [← Glue.grid_eq_squareLattice] using p.adj_getVert_succ (by omega : j < p.length)
      by_cases hj1 : j + 1 < I
      · rwa [hpre (j + 1) hj1]
      · have heq : j + 1 = I := by omega
        rw [heq] at hpstep ⊢
        rw [htail I le_rfl, Nat.sub_self, Nat.add_zero, hJ]
        exact hpstep
    · rw [htail j (by omega), htail (j + 1) (by omega),
        show J + (j + 1 - I) = J + (j - I) + 1 by omega]
      exact hb.adj _
  have hqinj : Function.Injective q := by
    intro i j he
    by_cases hi : i < I <;> by_cases hj : j < I
    · rw [hpre i hi, hpre j hj] at he
      exact hp.getVert_injOn (by change i ≤ p.length; omega)
        (by change j ≤ p.length; omega) he
    · rw [hpre i hi, htail j (by omega)] at he
      exact False.elim (hcut i hi ⟨_, he.symm⟩)
    · rw [htail i (by omega), hpre j hj] at he
      exact False.elim (hcut j hj ⟨_, he⟩)
    · rw [htail i (by omega), htail j (by omega)] at he
      have := hb.injective he
      omega
  refine ⟨q, I, J, hmI, hI.1, ?_, ⟨hqadj, hqinj⟩, hpre, fun n => ?_⟩
  · rw [hpre 0 (by omega), SimpleGraph.Walk.getVert_zero]
  · rw [htail (I + n) (by omega), Nat.add_sub_cancel_left]

/-- A spliced path remains tree-like with a geodesic boundary ray if its
infinite part misses that boundary. Finite intersections are controlled by
uniqueness of the original finite geodesic. -/
theorem treeLike_of_geodesic_splice {ω : Config} (hω : IsMetricConfig ω)
    {x y : ℤ × ℤ} {p : grid.Walk x y} (hp : IsGeodesic ω p)
    {q h b : ℕ → ℤ × ℤ} (hh : h ∈ rays ω x) {I J : ℕ} (hI : I ≤ p.length)
    (hpre : ∀ j < I, q j = p.getVert j) (htail : ∀ n, q (I + n) = b (J + n))
    (hdisj : Disjoint (range b) (range h)) : TreeLike q h := by
  intro i j he
  by_cases hi : i < I
  · have hmeet : p.getVert i = h j := (hpre i hi).symm.trans he
    obtain ⟨hij, hagree⟩ := R418.Trap.walk_eq_ray_of_getVert_eq hω.2.2 hp hh
      (by omega : i ≤ p.length) hmeet
    exact ⟨hij, fun l hl => (hpre l (by omega)).trans (hagree l hl)⟩
  · have hqb : q i ∈ range b := by
      refine ⟨J + (i - I), ?_⟩
      rw [← htail (i - I), Nat.add_sub_of_le (by omega : I ≤ i)]
    exact False.elim (Set.disjoint_left.1 hdisj hqb ⟨j, he.symm⟩)

end AhlbergHoffman.A2.PartB.Transfer
