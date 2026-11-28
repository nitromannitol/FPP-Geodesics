/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.ExistsPrefixOfForallIsGeodesicMemEdgesAux

/-!
# Orientation toward a terminal and agreement of geodesic suffixes
-/

public section

namespace AhlbergHoffman.Ordinary.ExistsGetVertEqOfForallIsGeodesicMemEdgesAux

/-- Distances to the terminal strictly decrease across a geodesic edge. -/
theorem distance_to_end_step {ω : Config} (hpos : ∀ e : Edge, 0 < ω e)
    {x z : ℤ × ℤ} {p : grid.Walk x z} (hp : IsGeodesic ω p)
    {m : ℕ} (hm : m < p.length) :
    (passageTime ω (p.getVert (m + 1)) z : ℝ) < passageTime ω (p.getVert m) z := by
  have hs := ExistsPrefixOfForallIsGeodesicMemEdgesAux.distance_step hpos hp hm
  have hsum (i : ℕ) :
      (passageTime ω x (p.getVert i) : ℝ) + passageTime ω (p.getVert i) z =
        passageTime ω x z := by
    have h := R418.Trap.walkCost_take_add_drop ω p i
    rw [R418.Trap.isGeodesic_take hp i, R418.Trap.isGeodesic_drop hp i, hp] at h
    exact_mod_cast h
  have h₀ := hsum m
  have h₁ := hsum (m + 1)
  linarith only [hs, h₀, h₁]

/-- Distinct consecutive vertices occur before the end of the walk. -/
theorem lt_length_of_ne {x z : ℤ × ℤ} (p : grid.Walk x z) {m : ℕ}
    (hne : p.getVert m ≠ p.getVert (m + 1)) : m < p.length := by
  by_contra hm
  exact hne (by rw [SimpleGraph.Walk.getVert_of_length_le p (by omega),
    SimpleGraph.Walk.getVert_of_length_le p (by omega)])

/-- Unique geodesic suffixes from a common vertex agree at every index. -/
theorem suffixes_agree {ω : Config}
    (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    {x y z : ℤ × ℤ} {p : grid.Walk x z} {q : grid.Walk y z}
    (hp : IsGeodesic ω p) (hq : IsGeodesic ω q)
    {i j : ℕ} (he : p.getVert i = q.getVert j) :
    ∀ k : ℕ, p.getVert (i + k) = q.getVert (j + k) := by
  let r := (p.drop i).copy he rfl
  have hr : IsGeodesic ω r := by
    have ht := R418.Trap.isGeodesic_drop hp i
    unfold IsGeodesic at ht ⊢
    rw [Glue.walkCost_copy, ht, he]
  have heq : r = q.drop j := (hu _ _).unique hr (R418.Trap.isGeodesic_drop hq j)
  intro k
  have hv := congrArg (fun s => SimpleGraph.Walk.getVert s k) heq
  simpa only [r, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.drop_getVert] using hv

end AhlbergHoffman.Ordinary.ExistsGetVertEqOfForallIsGeodesicMemEdgesAux
