/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part1.FiniteModAux

/-! # Walk estimates for a one-edge decrease -/

public section

open scoped NNReal

namespace AhlbergHoffman.Ordinary.OneEdgeFormulaAux

theorem passageTime_self (ω : Config) (x : ℤ × ℤ) : passageTime ω x x = 0 := by
  refine le_antisymm ?_ (show (0 : ℝ≥0) ≤ passageTime ω x x from bot_le)
  simpa only [walkCost, SimpleGraph.Walk.darts_nil, List.map_nil, List.sum_nil] using
    Glue.passageTime_le ω (SimpleGraph.Walk.nil : grid.Walk x x)

theorem passageTime_edge (ω : Config) {x y : ℤ × ℤ} (h : grid.Adj x y) :
    passageTime ω x y ≤ ω ⟨s(x, y), h⟩ := by
  calc
    _ ≤ walkCost ω (SimpleGraph.Walk.cons h .nil) := Glue.passageTime_le ω _
    _ = _ := by
      rw [Glue.walkCost_cons]
      simp only [walkCost, SimpleGraph.Walk.darts_nil, List.map_nil, List.sum_nil, add_zero]

theorem passageTime_step (ω : Config) {x y : ℤ × ℤ} (h : grid.Adj x y) (z : ℤ × ℤ) :
    (passageTime ω x z : ℝ) ≤ ω ⟨s(x, y), h⟩ + (passageTime ω y z : ℝ) := by
  exact_mod_cast (Shape.passageTime_triangle ω x y z).trans
    (add_le_add (passageTime_edge ω h) le_rfl)

theorem walkCost_update_of_not_mem (ω : Config) (e : Edge) (s : ℝ≥0)
    {x y : ℤ × ℤ} (p : grid.Walk x y) (hp : (e : Sym2 (ℤ × ℤ)) ∉ p.edges) :
    (walkCost (Function.update ω e s) p : ℝ) = walkCost ω p := by
  have h := R418.Trap.walkCost_raise (ω := ω) (ω' := Function.update ω e s)
    (e := e) (fun f hf => Function.update_of_ne hf s ω) p
  simpa only [List.count_eq_zero.mpr hp, Nat.cast_zero, mul_zero, add_zero] using h

/-- A trail meets the modified edge at most once. -/
theorem min_le_walkCost_update (ω : Config) (e : Edge) (u v : ℤ × ℤ)
    (he : (e : Sym2 (ℤ × ℤ)) = s(u, v)) (s : ℝ≥0)
    {x z : ℤ × ℤ} (p : grid.Walk x z) (hp : p.edges.Nodup) :
    min (passageTime ω x z : ℝ)
      (min ((passageTime ω x u : ℝ) + s + passageTime ω v z)
        ((passageTime ω x v : ℝ) + s + passageTime ω u z)) ≤
      walkCost (Function.update ω e s) p := by
  induction p with
  | nil =>
    simp only [passageTime_self, NNReal.coe_zero, walkCost, SimpleGraph.Walk.darts_nil,
      List.map_nil, List.sum_nil]
    exact min_le_left _ _
  | @cons x y z h q ih =>
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hp
    rw [Glue.walkCost_cons, NNReal.coe_add]
    by_cases hf : (⟨s(x, y), h⟩ : Edge) = e
    · have hxy : s(x, y) = s(u, v) := (congrArg Subtype.val hf).trans he
      have havoid : (e : Sym2 (ℤ × ℤ)) ∉ q.edges := by
        simpa only [← hf] using hp.1
      have hcost := walkCost_update_of_not_mem ω e s q havoid
      have hdist : (passageTime ω y z : ℝ) ≤ walkCost ω q := by
        exact_mod_cast Glue.passageTime_le ω q
      rw [hf, Function.update_self, hcost]
      rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · calc
          _ ≤ (passageTime ω x x : ℝ) + s + passageTime ω y z :=
            (min_le_right _ _).trans (min_le_left _ _)
          _ ≤ _ := by rw [passageTime_self, NNReal.coe_zero, zero_add]; exact add_le_add le_rfl hdist
      · calc
          _ ≤ (passageTime ω x x : ℝ) + s + passageTime ω y z :=
            (min_le_right _ _).trans (min_le_right _ _)
          _ ≤ _ := by rw [passageTime_self, NNReal.coe_zero, zero_add]; exact add_le_add le_rfl hdist
    · rw [Function.update_of_ne hf]
      have hz := passageTime_step ω h z
      have hu := passageTime_step ω h u
      have hv := passageTime_step ω h v
      rcases min_le_iff.mp (ih hp.2) with hq | hq
      · exact (min_le_left _ _).trans (by linarith only [hz, hq])
      · rcases min_le_iff.mp hq with hq | hq
        · exact ((min_le_right _ _).trans (min_le_left _ _)).trans
            (by linarith only [hu, hq])
        · exact ((min_le_right _ _).trans (min_le_right _ _)).trans
            (by linarith only [hv, hq])

end AhlbergHoffman.Ordinary.OneEdgeFormulaAux
