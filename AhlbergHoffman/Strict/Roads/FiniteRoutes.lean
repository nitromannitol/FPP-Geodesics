/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.CornerSelection
public import AhlbergHoffman.Strict.Roads.WindowDefect
public import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-! # Finite side portions and the two corner-to-corner routes

These are actual directed walks, with
every retained traversal. A portion starts at the first occurrence of its
initial vertex and ends at the first subsequent occurrence of its terminal
vertex. The option records failure of that finite order condition.
-/

@[expose] public noncomputable section

open MeasureTheory SimpleGraph

namespace AhlbergHoffman.Strict.Roads

def sideSegment (p : SIPath) (x y : ℤ × ℤ) : Option (grid.Walk x y) :=
  if hx : x ∈ p.walk.support then
    let q := p.walk.dropUntil x hx
    if hy : y ∈ q.support then some (q.takeUntil y hy) else none
  else none

theorem sideSegment_isSubwalk {p : SIPath} {x y : ℤ × ℤ} {s : grid.Walk x y}
    (h : sideSegment p x y = some s) : s.IsSubwalk p.walk := by
  classical
  unfold sideSegment at h
  split at h
  · dsimp only at h
    split at h
    · have he := Option.some.inj h
      subst s
      exact (Walk.isSubwalk_takeUntil _ _).trans (Walk.isSubwalk_dropUntil _ _)
    · contradiction
  · contradiction

theorem mem_dropUntil_of_ordered {u v x y : ℤ × ℤ} (p : grid.Walk u v)
    (hx : x ∈ p.support) {i j : ℕ} (hij : i ≤ j) (hjp : j ≤ p.length)
    (hi : p.getVert i = x) (hj : p.getVert j = y) :
    y ∈ (p.dropUntil x hx).support := by
  classical
  have hfirst : (p.takeUntil x hx).length ≤ i := by
    apply le_of_not_gt
    intro hlt
    exact p.getVert_lt_length_takeUntil_ne hx hlt hi
  have hidx : p.support.idxOf x ≤ j := by
    rw [← Walk.length_takeUntil p hx]
    exact hfirst.trans hij
  rw [Walk.dropUntil_eq_drop, Walk.support_copy, Walk.drop_support_eq_support_drop_min,
    min_eq_left (hidx.trans hjp)]
  have hm : p.support[j]'(by rw [Walk.length_support]; omega) = y := by
    rwa [← Walk.getVert_eq_support_getElem p hjp]
  have hmem := List.getElem_mem (l := p.support.drop (p.support.idxOf x))
    (n := j - p.support.idxOf x) (by rw [List.length_drop, Walk.length_support]; omega)
  simpa only [List.getElem_drop, Nat.add_sub_of_le hidx, hm] using hmem

theorem sideSegment_exists_of_ordered (p : SIPath) {x y : ℤ × ℤ}
    {i j : ℕ} (hij : i ≤ j) (hjp : j ≤ p.walk.length)
    (hi : p.walk.getVert i = x) (hj : p.walk.getVert j = y) :
    ∃ s : grid.Walk x y, sideSegment p x y = some s := by
  classical
  have hx : x ∈ p.walk.support := hi ▸ p.walk.getVert_mem_support i
  have hy := mem_dropUntil_of_ordered p.walk hx hij hjp hi hj
  exact ⟨(p.walk.dropUntil x hx).takeUntil y hy,
    by simp only [sideSegment, dite_eq_left hx, dite_eq_left hy]⟩

def routeVia (p q : SIPath) (x y z : ℤ × ℤ) : Option (grid.Walk x z) :=
  (sideSegment p x y).bind (fun s => (sideSegment q y z).map (fun t => s.append t))

theorem routeVia_spec {p q : SIPath} {x y z : ℤ × ℤ} {r : grid.Walk x z}
    (h : routeVia p q x y z = some r) :
    ∃ (s : grid.Walk x y) (t : grid.Walk y z),
      sideSegment p x y = some s ∧ sideSegment q y z = some t ∧ r = s.append t := by
  change (sideSegment p x y).bind
    (fun s => (sideSegment q y z).map (fun t => s.append t)) = some r at h
  obtain ⟨s, hs, ht⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t, ht, he⟩ := Option.map_eq_some_iff.mp ht
  exact ⟨s, t, hs, ht, he.symm⟩

theorem routeVia_defect_le
    {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ} {ω : Config}
    (hB : ∀ u v (huv : grid.Adj u v), B ω 0 v - B ω 0 u ≤ (ω ⟨s(u, v), huv⟩ : ℝ))
    {p q : SIPath} {x y z : ℤ × ℤ} {r : grid.Walk x z}
    (h : routeVia p q x y z = some r) :
    walkDefect B ω r ≤ walkDefect B ω p.walk + walkDefect B ω q.walk := by
  obtain ⟨s, t, hs, ht, rfl⟩ := routeVia_spec h
  rw [walkDefect_append]
  exact add_le_add (walkDefect_le_of_isSubwalk hB (sideSegment_isSubwalk hs))
    (walkDefect_le_of_isSubwalk hB (sideSegment_isSubwalk ht))

end AhlbergHoffman.Strict.Roads
