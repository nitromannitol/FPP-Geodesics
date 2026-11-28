/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Stability

/-!
# Planar facts for paths from the base line (the `three` lemma)

Paths start on the line `{s = 0}` and stay in the half-plane `{s ≥ 0}` (lattice coordinates):

* `exists_meet_of_between`: if the paths from `(0, a)` and `(0, c)` meet, a path from `(0, b)`,
  `a < b < c`, that goes to `s = +∞` meets one of their prefixes (coalescence classes are
  consecutive in the starting order): the two prefixes and the base interval enclose it;
* `firstHit_snd_le`: for paths that coalesce whenever they meet, first hits of `{s = N}` are
  nondecreasing in the starting order.

Both are the half-plane and strip crossing lemmas of `Infra/Planar/Strip`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.R418.Three

open Planar

/-- **Classes are consecutive.** -/
theorem exists_meet_of_between {A B C : ℕ → ℤ × ℤ}
    (hA : ∀ n, squareLattice.Adj (A n) (A (n + 1))) (hB : ∀ n, squareLattice.Adj (B n) (B (n + 1)))
    (hC : ∀ n, squareLattice.Adj (C n) (C (n + 1))) {a b c : ℤ} (hA0 : A 0 = (0, a))
    (hB0 : B 0 = (0, b)) (hC0 : C 0 = (0, c)) (hab : a < b) (hbc : b < c)
    (hAs : ∀ n, 0 ≤ (A n).1) (hBs : ∀ n, 0 ≤ (B n).1) (hCs : ∀ n, 0 ≤ (C n).1)
    (hBt : Tendsto (fun n => (B n).1) atTop atTop) {i j : ℕ} (hAC : A i = C j) :
    ∃ k, (∃ i' ≤ i, B k = A i') ∨ (∃ j' ≤ j, B k = C j') := by
  have hAC' : A (0 + i) = C (0 + j) := by simpa using hAC
  set P : squareLattice.Walk (A 0) (C 0) :=
    (seqWalk A hA 0 i).append ((seqWalk C hC 0 j).reverse.copy hAC'.symm rfl)
  have hPs : ∀ v ∈ P.support, (∃ i' ≤ i, A i' = v) ∨ (∃ j' ≤ j, C j' = v) := by
    intro v hv
    rw [SimpleGraph.Walk.mem_support_append_iff] at hv
    rcases hv with hv | hv
    · obtain ⟨i', hi', rfl⟩ := (mem_support_seqWalk_iff A hA 0 i).1 hv
      exact Or.inl ⟨i', hi', by simp⟩
    · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv
      obtain ⟨j', hj', rfl⟩ := (mem_support_seqWalk_iff C hC 0 j).1 hv
      exact Or.inr ⟨j', hj', by simp⟩
  obtain ⟨M, hM⟩ := exists_bound_list P.support fun v => v.1
  obtain ⟨m, hm⟩ := (hBt.eventually (eventually_ge_atTop M)).exists
  obtain ⟨v, hvP, hvQ⟩ := exists_mem_support_of_halfPlane P (seqWalk B hB 0 m) (N := 0)
    (fun v hv => by
      rcases hPs v hv with ⟨i', -, rfl⟩ | ⟨j', -, rfl⟩
      · exact hAs i'
      · exact hCs j')
    (fun v hv => by
      obtain ⟨k, -, rfl⟩ := (mem_support_seqWalk_iff B hB 0 m).1 hv
      exact hBs _)
    (by rw [hA0]) (by rw [hC0]) (by rw [hB0]) (by rw [hA0, hB0]; exact hab)
    (by rw [hB0, hC0]; exact hbc)
    (fun v hv => by have := hM v hv; simp only [zero_add]; omega)
  obtain ⟨k, -, hk⟩ := (mem_support_seqWalk_iff B hB 0 m).1 hvQ
  refine ⟨0 + k, ?_⟩
  rcases hPs v hvP with ⟨i', hi', hv⟩ | ⟨j', hj', hv⟩
  · exact Or.inl ⟨i', hi', hk.trans hv.symm⟩
  · exact Or.inr ⟨j', hj', hk.trans hv.symm⟩

/-- **First hits are monotone.** For two paths from `(0, p)` and `(0, q)` with `p < q`, in
`{s ≥ 0}`, going to `s = +∞`, and coalescing whenever they meet, the first hit of `{s = N}` by the
first is not above that of the second. -/
theorem firstHit_snd_le {P Q : ℕ → ℤ × ℤ} (hP : ∀ n, squareLattice.Adj (P n) (P (n + 1)))
    (hQ : ∀ n, squareLattice.Adj (Q n) (Q (n + 1))) {p q : ℤ} (hP0 : P 0 = (0, p))
    (hQ0 : Q 0 = (0, q)) (hpq : p < q) (hPs : ∀ n, 0 ≤ (P n).1) (hQs : ∀ n, 0 ≤ (Q n).1)
    (hPt : Tendsto (fun n => (P n).1) atTop atTop) (hQt : Tendsto (fun n => (Q n).1) atTop atTop)
    (hcoal : ∀ i k, P i = Q k → ∀ n, P (i + n) = Q (k + n)) {N : ℤ} (hN : 0 ≤ N) :
    (firstHit P N).2 ≤ (firstHit Q N).2 := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨μP, hμP, hμP1, hμP2⟩ := firstHit_spec hP hPt (M := N) (by rw [hP0]; exact hN)
  obtain ⟨μQ, hμQ, hμQ1, hμQ2⟩ := firstHit_spec hQ hQt (M := N) (by rw [hQ0]; exact hN)
  rw [hμP, hμQ] at hlt
  have hPstrip : ∀ v ∈ (seqWalk P hP 0 μP).support, 0 ≤ v.1 ∧ v.1 ≤ N := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := (mem_support_seqWalk_iff P hP 0 μP).1 hv
    refine ⟨hPs _, ?_⟩
    rcases hk.lt_or_eq with h | h
    · exact (hμP2 _ (by omega)).le
    · rw [zero_add, h, hμP1]
  have hQstrip : ∀ v ∈ (seqWalk Q hQ 0 μQ).support, 0 ≤ v.1 ∧ v.1 ≤ N := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := (mem_support_seqWalk_iff Q hQ 0 μQ).1 hv
    refine ⟨hQs _, ?_⟩
    rcases hk.lt_or_eq with h | h
    · exact (hμQ2 _ (by omega)).le
    · rw [zero_add, h, hμQ1]
  obtain ⟨v, hvP, hvQ⟩ := exists_mem_support_of_strip (seqWalk P hP 0 μP) (seqWalk Q hQ 0 μQ)
    hPstrip hQstrip (by rw [hP0]) (by rw [hQ0]) (by simpa using hμP1) (by simpa using hμQ1)
    (by rw [hP0, hQ0]; exact hpq) (by simpa using hlt)
  obtain ⟨i, hi, rfl⟩ := (mem_support_seqWalk_iff P hP 0 μP).1 hvP
  obtain ⟨k, hk, hk'⟩ := (mem_support_seqWalk_iff Q hQ 0 μQ).1 hvQ
  simp only [zero_add] at hk' hi
  have hc := hcoal i k (by simpa using hk'.symm)
  -- both first hits are reached after the meeting point, at the same offset
  have h1 : μQ ≤ k + (μP - i) := by
    by_contra h
    have := hμQ2 (k + (μP - i)) (by omega)
    rw [← hc (μP - i), show i + (μP - i) = μP by omega, hμP1] at this
    exact lt_irrefl _ this
  have h2 : μP ≤ i + (μQ - k) := by
    by_contra h
    have := hμP2 (i + (μQ - k)) (by omega)
    rw [hc (μQ - k), show k + (μQ - k) = μQ by omega, hμQ1] at this
    exact lt_irrefl _ this
  have : P μP = Q μQ := by
    rw [show μP = i + (μP - i) by omega, hc, show k + (μP - i) = μQ by omega]
  rw [this] at hlt
  exact lt_irrefl _ hlt

end AhlbergHoffman.R418.Three
