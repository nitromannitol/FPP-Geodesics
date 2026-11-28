/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Shape.Moments
public import AhlbergHoffman.Bridge.Shift
public import AhlbergHoffman.R413.Chunk.Path

/-!
# Helpers for a run along a coordinate direction

Source: Part I, Section 5 (the four routes of (F) for each remaining step; each
detour stays within nine lattice steps of its base).

The cheapest of the four bypass walks of `Shape.hBypass` / `Shape.vBypass`, translated to a base site, is a walk of
cost `hCost` / `vCost` whose vertices stay within `ℓ¹`-distance `9` of the base (`exists_walk_hCost`,
`exists_walk_vCost`). For a unit coordinate vector `e` this gives a walk from `x` to `x + e` (reversed for the
negative directions, whose base is the other endpoint) of cost at most the corresponding cheapest bypass cost
(`exists_step`). Concatenating the `m` steps along the run gives a walk from `y` to `y + m e` (`exists_walk_run`),
and a walk is a vertex sequence (`segCost_getVert`).
-/

@[expose] public noncomputable section

open scoped NNReal

namespace AhlbergHoffman.Ordinary.RunAlongLineAux

open AhlbergHoffman

/-! ### Walk costs -/

theorem walkCost_append (ω : Config) {u v w : ℤ × ℤ} (p : grid.Walk u v) (q : grid.Walk v w) :
    walkCost ω (p.append q) = walkCost ω p + walkCost ω q := by
  simp [walkCost, SimpleGraph.Walk.darts_append]

theorem walkCost_copy (ω : Config) {u v u' v' : ℤ × ℤ} (p : grid.Walk u v) (hu : u = u')
    (hv : v = v') : walkCost ω (p.copy hu hv) = walkCost ω p := by
  subst hu hv
  rfl

theorem walkCost_reverse (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    walkCost ω p.reverse = walkCost ω p := by
  simp only [walkCost, SimpleGraph.Walk.darts_reverse, List.map_reverse, List.sum_reverse,
    List.map_map]
  congr 1
  refine List.map_congr_left fun d _ => ?_
  simp only [Function.comp_apply]
  congr 1
  exact Subtype.ext (SimpleGraph.Dart.edge_symm d)

/-- The cost of a walk is the segment cost of its vertex sequence. -/
theorem segCost_getVert (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    R413.segCost ω p.getVert 0 p.length = (walkCost ω p : ℝ) := by
  rw [R413.segCost, ← Finset.range_eq_Ico]
  induction p with
  | nil => simp [walkCost]
  | @cons a b c h p ih =>
    rw [SimpleGraph.Walk.length_cons, Finset.sum_range_succ']
    simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero]
    rw [ih, show R413.toEdge a b = ⟨s(a, b), h⟩ from Subtype.ext (R413.coe_toEdge h)]
    have : walkCost ω (SimpleGraph.Walk.cons h p) = ω ⟨s(a, b), h⟩ + walkCost ω p := by
      simp [walkCost, SimpleGraph.Walk.darts_cons]
    rw [this, NNReal.coe_add]
    ring

/-! ### The cheapest bypass, translated to a base site -/

theorem exists_eq_minCost4 {u v : ℤ × ℤ} (p : Fin 4 → grid.Walk u v) (ω : Config) :
    ∃ i, Shape.minCost4 p ω = walkCost ω (p i) := by
  unfold Shape.minCost4
  rcases min_choice (min (walkCost ω (p 0)) (walkCost ω (p 1)))
      (min (walkCost ω (p 2)) (walkCost ω (p 3))) with h | h
  · rw [h]
    rcases min_choice (walkCost ω (p 0)) (walkCost ω (p 1)) with h' | h'
    · exact ⟨0, h'⟩
    · exact ⟨1, h'⟩
  · rw [h]
    rcases min_choice (walkCost ω (p 2)) (walkCost ω (p 3)) with h' | h'
    · exact ⟨2, h'⟩
    · exact ⟨3, h'⟩

theorem support_hBypass_le (i : Fin 4) : ∀ v ∈ (Shape.hBypass i).support, |v.1| + |v.2| ≤ 9 := by
  revert i
  decide

theorem support_vBypass_le (i : Fin 4) : ∀ v ∈ (Shape.vBypass i).support, |v.1| + |v.2| ≤ 9 := by
  revert i
  decide

/-- Translating the cheapest of four walks from `0` to `t` to the base `b`. -/
theorem exists_walk_minCost4 (ω : Config) (b : ℤ × ℤ) {t : ℤ × ℤ} (p : Fin 4 → grid.Walk 0 t)
    (hp : ∀ i, ∀ v ∈ (p i).support, |v.1| + |v.2| ≤ 9) :
    ∃ w : grid.Walk b (b + t), (∀ v ∈ w.support, |v.1 - b.1| + |v.2 - b.2| ≤ 9) ∧
      walkCost ω w = Shape.minCost4 p (Shape.shift b ω) := by
  obtain ⟨i, hi⟩ := exists_eq_minCost4 p (Shape.shift b ω)
  refine ⟨((Bridge.walkEquivOfIso (Bridge.shiftIso b) 0 t) (p i)).copy
    (by rw [Bridge.shiftIso_apply, zero_add]) (by rw [Bridge.shiftIso_apply, add_comm]), ?_, ?_⟩
  · intro v hv
    rw [SimpleGraph.Walk.support_copy, Bridge.support_walkEquivOfIso, List.mem_map] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    simpa [Bridge.shiftIso_apply] using hp i u hu
  · rw [walkCost_copy, ← Bridge.walkCost_comp_edgeShift, ← Shape.shift_apply, hi]

theorem exists_walk_hCost (ω : Config) (b : ℤ × ℤ) :
    ∃ w : grid.Walk b (b + (1, 0)), (∀ v ∈ w.support, |v.1 - b.1| + |v.2 - b.2| ≤ 9) ∧
      walkCost ω w = Shape.hCost ω b :=
  exists_walk_minCost4 ω b Shape.hBypass support_hBypass_le

theorem exists_walk_vCost (ω : Config) (b : ℤ × ℤ) :
    ∃ w : grid.Walk b (b + (0, 1)), (∀ v ∈ w.support, |v.1 - b.1| + |v.2 - b.2| ≤ 9) ∧
      walkCost ω w = Shape.vCost ω b :=
  exists_walk_minCost4 ω b Shape.vBypass support_vBypass_le

/-! ### One unit step -/

/-- The cost bound for one unit step from `x` to `x + e`. -/
def stepCost (ω : Config) (x e : ℤ × ℤ) : ℝ :=
  if e.2 = 0 then (Shape.hCost ω (if 0 < e.1 + e.2 then x else x + e) : ℝ)
  else (Shape.vCost ω (if 0 < e.1 + e.2 then x else x + e) : ℝ)

/-- A unit step from `x` to `x + e` through the cheapest bypass of the step: its vertices lie within `ℓ¹`-distance
`9` of an endpoint, and its cost is at most the cost of the cheapest bypass. -/
theorem exists_step (ω : Config) (x e : ℤ × ℤ)
    (he : e = (1, 0) ∨ e = (-1, 0) ∨ e = (0, 1) ∨ e = (0, -1)) :
    ∃ s : grid.Walk x (x + e),
      (∀ v ∈ s.support, |v.1 - x.1| + |v.2 - x.2| ≤ 9 ∨
        |v.1 - (x + e).1| + |v.2 - (x + e).2| ≤ 9) ∧
      (walkCost ω s : ℝ) ≤ stepCost ω x e := by
  rcases he with rfl | rfl | rfl | rfl
  · obtain ⟨w, hw, hc⟩ := exists_walk_hCost ω x
    refine ⟨w, fun v hv => Or.inl (hw v hv), ?_⟩
    simp [stepCost, hc]
  · obtain ⟨w, hw, hc⟩ := exists_walk_hCost ω (x + (-1, 0))
    have h1 : x + (-1, 0) + (1, 0) = x := by ext <;> simp
    refine ⟨w.reverse.copy h1 rfl, fun v hv => Or.inr ?_, ?_⟩
    · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse,
        List.mem_reverse] at hv
      exact hw v hv
    · rw [walkCost_copy, walkCost_reverse, hc]
      simp [stepCost]
  · obtain ⟨w, hw, hc⟩ := exists_walk_vCost ω x
    refine ⟨w, fun v hv => Or.inl (hw v hv), ?_⟩
    simp [stepCost, hc]
  · obtain ⟨w, hw, hc⟩ := exists_walk_vCost ω (x + (0, -1))
    have h1 : x + (0, -1) + (0, 1) = x := by ext <;> simp
    refine ⟨w.reverse.copy h1 rfl, fun v hv => Or.inr ?_, ?_⟩
    · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse,
        List.mem_reverse] at hv
      exact hw v hv
    · rw [walkCost_copy, walkCost_reverse, hc]
      simp [stepCost]

/-! ### The run -/

theorem run_succ (y e : ℤ × ℤ) (m : ℕ) : y + (m + 1) • e = y + m • e + e := by
  rw [succ_nsmul, add_assoc]

/-- A walk along the run `y, y + e, …, y + m e` through cheapest bypasses. -/
theorem exists_walk_run (ω : Config) (y e : ℤ × ℤ)
    (he : e = (1, 0) ∨ e = (-1, 0) ∨ e = (0, 1) ∨ e = (0, -1)) (m : ℕ) :
    ∃ W : grid.Walk y (y + m • e),
      (∀ v ∈ W.support, ∃ k ≤ m, |v.1 - (y + k • e).1| + |v.2 - (y + k • e).2| ≤ 9) ∧
      (walkCost ω W : ℝ) ≤ ∑ k ∈ Finset.range m, stepCost ω (y + k • e) e := by
  induction m with
  | zero =>
    refine ⟨SimpleGraph.Walk.nil.copy rfl (by simp), ?_, ?_⟩
    · intro v hv
      rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil] at hv
      obtain rfl := List.mem_singleton.1 hv
      exact ⟨0, le_rfl, by simp⟩
    · rw [walkCost_copy]
      simp [walkCost]
  | succ m ih =>
    obtain ⟨W, hW, hc⟩ := ih
    obtain ⟨s, hs, hsc⟩ := exists_step ω (y + m • e) e he
    refine ⟨(W.append s).copy rfl (run_succ y e m).symm, ?_, ?_⟩
    · intro v hv
      rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_append, List.mem_append] at hv
      rcases hv with hv | hv
      · obtain ⟨k, hk, hd⟩ := hW v hv
        exact ⟨k, by omega, hd⟩
      · rcases hs v (List.mem_of_mem_tail hv) with hd | hd
        · exact ⟨m, by omega, hd⟩
        · refine ⟨m + 1, le_rfl, ?_⟩
          rwa [run_succ]
    · rw [walkCost_copy, walkCost_append, NNReal.coe_add, Finset.sum_range_succ]
      exact add_le_add hc hsc

/-- The run walk, with the bound written as the sum of the step costs at the lower-left end of each step. -/
theorem exists_walk_run_sum (ω : Config) (y e : ℤ × ℤ)
    (he : e = (1, 0) ∨ e = (-1, 0) ∨ e = (0, 1) ∨ e = (0, -1)) (m : ℕ) :
    ∃ W : grid.Walk y (y + m • e),
      (∀ v ∈ W.support, ∃ k ≤ m, |v.1 - (y + k • e).1| + |v.2 - (y + k • e).2| ≤ 9) ∧
      (walkCost ω W : ℝ) ≤ ∑ k ∈ Finset.range m,
        if e.2 = 0 then
          (Shape.hCost ω (if 0 < e.1 + e.2 then y + k • e else y + (k + 1) • e) : ℝ)
        else (Shape.vCost ω (if 0 < e.1 + e.2 then y + k • e else y + (k + 1) • e) : ℝ) := by
  obtain ⟨W, hW, hc⟩ := exists_walk_run ω y e he m
  refine ⟨W, hW, hc.trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))⟩
  rw [stepCost, ← run_succ]

end AhlbergHoffman.Ordinary.RunAlongLineAux
