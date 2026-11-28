/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Count
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Deterministic and measurability helpers for the level resampling

Helpers for `exists_level_resampling_data` (Part III, Section 2): the length of a
Borel-selected finite path is measurable, a finite list of prescribed paths lies in a box, edges
outside that box avoid the prescribed paths, and the index of a lowered edge on the output ray is
bounded by the box length bound (A2 (vi)).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal

namespace AhlbergHoffman.A2.Prescribed

private instance levelResCountableWalk (u v : ℤ × ℤ) : Countable (grid.Walk u v) :=
  SimpleGraph.Walk.support_injective.countable

/-- The length of a Borel-selected finite path is a measurable function. -/
theorem measurable_levelRes_length {a : ℤ × ℤ} {W : Config → Σ a' : ℤ × ℤ, grid.Walk a a'}
    (hW : ∀ r, MeasurableSet {ω | W ω = r}) : Measurable fun ω => (W ω).2.length := by
  refine measurable_to_countable' fun j => ?_
  have h : (fun ω => (W ω).2.length) ⁻¹' {j} =
      ⋃ r ∈ {r : Σ a' : ℤ × ℤ, grid.Walk a a' | r.2.length = j}, {ω | W ω = r} := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · intro hω
      exact ⟨W ω, hω, rfl⟩
    · rintro ⟨r, hr, hωr⟩
      rw [hωr]
      exact hr
  rw [h]
  exact MeasurableSet.biUnion (Set.to_countable _) fun r _ => hW r

/-- A finite list of prescribed paths ending at `a` lies in a box. -/
theorem exists_levelRes_boxBound (a : ℤ × ℤ) (L : List (Σ u : ℤ × ℤ, grid.Walk u a)) :
    ∃ B : ℕ, max |a.1| |a.2| ≤ (B : ℤ) ∧
      ∀ x ∈ L, ∀ y ∈ x.2.support, max |y.1| |y.2| ≤ (B : ℤ) := by
  obtain ⟨f, hf⟩ : ∃ f : ℤ × ℤ → ℕ, ∀ y, max |y.1| |y.2| ≤ (f y : ℤ) :=
    ⟨fun y => (max |y.1| |y.2|).toNat, fun y => Int.self_le_toNat _⟩
  refine ⟨f a + (L.map fun x => (x.2.support.map f).sum).sum, ?_, ?_⟩
  · have := hf a
    omega
  · intro x hx y hy
    have h1 : (x.2.support.map f).sum ≤ (L.map fun x => (x.2.support.map f).sum).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hx)
    have h2 : f y ≤ (x.2.support.map f).sum := List.le_sum_of_mem (List.mem_map_of_mem hy)
    have := hf y
    omega

/-- An edge outside the box `E(K_n)` (with `n` at least the box bound of the prescribed paths)
lies on none of the prescribed paths. -/
theorem levelRes_not_mem_edges {a : ℤ × ℤ} {L : List (Σ u : ℤ × ℤ, grid.Walk u a)} {B : ℕ}
    (hB : ∀ x ∈ L, ∀ y ∈ x.2.support, max |y.1| |y.2| ≤ (B : ℤ)) {n : ℕ} (hn : B ≤ n)
    {e : Edge} (he : ¬ PartB.IsBoxEdge n e) :
    ∀ x ∈ L, (e : Sym2 (ℤ × ℤ)) ∉ x.2.edges := by
  intro x hx hmem
  apply he
  have key : ∀ q : Sym2 (ℤ × ℤ), q ∈ x.2.edges → ∀ y ∈ q, y ∈ x.2.support := by
    refine Sym2.ind (fun p q => ?_)
    intro hq y hy
    rcases Sym2.mem_iff.1 hy with rfl | rfl
    · exact x.2.fst_mem_support_of_mem_edges hq
    · exact x.2.snd_mem_support_of_mem_edges hq
  intro y hy
  exact (hB x hx y (key _ hmem y hy)).trans (by exact_mod_cast hn)

/-- The index of the lowered edge on the output ray is below `n * k`, by the box length bound. -/
theorem levelRes_index_lt {ω : Config} {e : Edge} {s : ℝ≥0} (hs : s ≤ ω e)
    (hω' : IsMetricConfig (Function.update ω e s)) {n : ℕ} (hn : 0 < n) {L : ℝ} (hL : 0 ≤ L)
    {k : ℕ} (hk : 4 * L + 1 ≤ (k : ℝ))
    (hbound : ∀ x y : ℤ × ℤ, max |x.1| |x.2| ≤ ((2 * n : ℕ) : ℤ) →
      max |y.1| |y.2| ≤ ((2 * n : ℕ) : ℤ) → ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p →
        (p.length : ℝ) ≤ L * ((2 * n : ℕ) : ℝ))
    (hebox : PartB.IsBoxEdge (2 * n) e) {a : ℤ × ℤ} (ha : max |a.1| |a.2| ≤ ((2 * n : ℕ) : ℤ))
    {g : ℕ → ℤ × ℤ} (hg : g ∈ rays (Function.update ω e s) a) {i : ℕ}
    (hi : s(g i, g (i + 1)) = (e : Sym2 (ℤ × ℤ))) : i < n * k := by
  have hlen := PartB.Transfer.edge_index_le_of_update hs hω' hbound hebox ha hg hi hL
  push_cast at hlen
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnk : ((i + 1 : ℕ) : ℝ) ≤ ((n * k : ℕ) : ℝ) := by
    push_cast
    nlinarith only [hlen, mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg n), hn']
  have : i + 1 ≤ n * k := by exact_mod_cast hnk
  omega

end AhlbergHoffman.A2.Prescribed
