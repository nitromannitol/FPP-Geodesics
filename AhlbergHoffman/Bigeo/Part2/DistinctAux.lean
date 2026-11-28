/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part1.OppFuncAux
public import AhlbergHoffman.Bigeo.Part2.ForkCountAux3
public import AhlbergHoffman.R418.Stability.Raise
public import AhlbergHoffman.R418.Rayb.Busemann
public import AhlbergHoffman.R413.Chunk.Corner

/-!
# Distinct labels: the deterministic core (`distinct_labels`)

If two bigeodesics `p`, `q` of `T` share their upper and lower Busemann functions, `p` is a bigeodesic of a
smaller configuration `E ≤ T` with the same weights on its edges, and `E` is lower than `T` by `Δ > 0`
on an edge of `q`, we reach a contradiction.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal

namespace AhlbergHoffman.Bigeo.Part2

theorem exists_walk_lt_add (ω : Config) (u v : ℤ × ℤ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : grid.Walk u v, (walkCost ω w : ℝ) < passageTime ω u v + δ := by
  have : Nonempty (grid.Walk u v) := R413.grid_connected.preconnected u v
  obtain ⟨w, hw⟩ := exists_lt_of_ciInf_lt (f := fun w : grid.Walk u v => walkCost ω w)
    (show passageTime ω u v < passageTime ω u v + δ.toNNReal from
      lt_add_of_pos_right _ (by simpa using hδ))
  refine ⟨w, ?_⟩
  have : (walkCost ω w : ℝ) < ((passageTime ω u v + δ.toNNReal : ℝ≥0) : ℝ) := by exact_mod_cast hw
  simpa [Real.coe_toNNReal _ hδ.le] using this

/-- Lowering one edge by `Δ` while not raising any: passage times drop through that edge. -/
theorem passageTime_le_via_edge (E T : Config) (hle : ∀ e, E e ≤ T e) (e : Edge) {u v : ℤ × ℤ}
    (he : (e : Sym2 (ℤ × ℤ)) = s(u, v)) (Δ : ℝ) (hΔ : (E e : ℝ) + Δ ≤ T e) (a b : ℤ × ℤ) :
    (passageTime E a b : ℝ) ≤ passageTime T a u + T e + passageTime T v b - Δ := by
  have hadj : grid.Adj u v := by
    have := e.2
    rw [he, SimpleGraph.mem_edgeSet] at this
    exact this
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨w1, h1⟩ := exists_walk_lt_add T a u (half_pos hδ)
  obtain ⟨w2, h2⟩ := exists_walk_lt_add T v b (half_pos hδ)
  let W := w1.append ((SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil).append w2)
  have hW : (passageTime E a b : ℝ) ≤ walkCost E W := by exact_mod_cast Glue.passageTime_le E W
  have hee : (⟨s(u, v), hadj⟩ : Edge) = e := Subtype.ext he.symm
  have hc : walkCost E W = walkCost E w1 + (E e + walkCost E w2) := by
    simp only [W, Glue.walkCost_append, Glue.walkCost_cons, hee]
    simp [walkCost]
  have m1 : walkCost E w1 ≤ walkCost T w1 := R418.Trap.walkCost_mono hle w1
  have m2 : walkCost E w2 ≤ walkCost T w2 := R418.Trap.walkCost_mono hle w2
  have m1' : (walkCost E w1 : ℝ) ≤ walkCost T w1 := by exact_mod_cast m1
  have m2' : (walkCost E w2 : ℝ) ≤ walkCost T w2 := by exact_mod_cast m2
  have hc' : (walkCost E W : ℝ) = walkCost E w1 + (E e + walkCost E w2) := by
    rw [hc]; push_cast; rfl
  linarith

/-- The single-step passage time along a ray is the weight of the edge. -/
theorem passageTime_ray_step {ω : Config} {g : ℕ → ℤ × ℤ} (hg : IsRay ω g) (i : ℕ) (e : Edge)
    (he : (e : Sym2 (ℤ × ℤ)) = s(g i, g (i + 1))) :
    (passageTime ω (g i) (g (i + 1)) : ℝ) = ω e := by
  obtain ⟨hadj, hgeo⟩ := hg
  have h := hgeo i 1
  have hee : (⟨s(g i, g (i + 1)), hadj i⟩ : Edge) = e := Subtype.ext he.symm
  unfold IsGeodesic at h
  have hc : walkCost ω (raySegment g hadj i 1) = ω e := by
    simp [raySegment, walkCost, hee]
  have : (passageTime ω (g i) (g (i + 1)) : ℝ) = walkCost ω (raySegment g hadj i 1) := by
    exact_mod_cast h.symm
  rw [this, hc]

/-- A geodesic segment of a ray keeps its cost in a configuration agreeing on its edges. -/
theorem passageTime_le_of_eq_on_ray {E T : Config} {g : ℕ → ℤ × ℤ} (hg : IsRay E g)
    (heq : ∀ (j : ℕ) (e : Edge), (e : Sym2 (ℤ × ℤ)) = s(g j, g (j + 1)) → T e = E e) (n : ℕ) :
    (passageTime T (g 0) (g n) : ℝ) ≤ passageTime E (g 0) (g n) := by
  obtain ⟨hadj, hgeo⟩ := hg
  have key : (passageTime T (g 0) (g (0 + n)) : ℝ) ≤ passageTime E (g 0) (g (0 + n)) := by
    have h := hgeo 0 n
    unfold IsGeodesic at h
    have hc : walkCost T (raySegment g hadj 0 n) = walkCost E (raySegment g hadj 0 n) := by
      unfold walkCost
      rw [ForkCount.darts_raySegment, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun j _ => ?_
      exact heq j _ (by simp)
    have h1 : (passageTime T (g 0) (g (0 + n)) : ℝ) ≤ walkCost T (raySegment g hadj 0 n) := by
      exact_mod_cast Glue.passageTime_le T _
    have h2 : (passageTime E (g 0) (g (0 + n)) : ℝ) = walkCost E (raySegment g hadj 0 n) := by
      exact_mod_cast h.symm
    rw [h2, ← hc]; exact h1
  simpa using key

end AhlbergHoffman.Bigeo.Part2
