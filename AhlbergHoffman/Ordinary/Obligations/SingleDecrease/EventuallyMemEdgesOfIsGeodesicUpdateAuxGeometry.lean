/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsRay
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.R413.Chunk.Path
public import AhlbergHoffman.R418.Rayb.Busemann
public import AhlbergHoffman.R418.Stability.Raise
public import AhlbergHoffman.R418.Exist.Rays
public import AhlbergHoffman.Infra.RayGlue
public import AhlbergHoffman.Infra.Shape.Radial

/-!
# A strong decrease of a late edge of the Busemann ray: the deterministic pieces

Source: Part I, Section 9 ((9.2) and the use of (9.1a)).

* `weight_eq_passageTime`: the weight of an edge of a ray is the passage time between its endpoints;
* `excess_eq`: for the Busemann function `B` of a ray `g`, the limiting excess
  `T(b, g_i) + t_{e_i} + B(g_{i+1}, b)` equals `T(b, g_i) - T(g_0, g_i) - B(b, g_0)`;
* `mem_edges_of_lt`: if a path through the lowered edge is strictly shorter than the old distance, every geodesic of
  the lowered configuration uses the edge (only the upper bound of (9.1a) is needed).
-/

@[expose] public section

open scoped NNReal

namespace AhlbergHoffman.Ordinary.EventuallyMemEdgesOfIsGeodesicUpdateAux

/-- The weight of the `i`-th edge of a ray is the passage time between its endpoints. -/
theorem weight_eq_passageTime {ω : Config} {g : ℕ → ℤ × ℤ} (hg : IsRay ω g) (i : ℕ) :
    (ω (R413.toEdge (g i) (g (i + 1))) : ℝ) = passageTime ω (g i) (g (i + 1)) := by
  obtain ⟨hadj, hgeo⟩ := hg
  have h1 : walkCost ω (raySegment g hadj i 1) = passageTime ω (g i) (g (i + 1)) := hgeo i 1
  have h2 := R418.Exist.walkCost_raySegment ω g hadj i 1
  have h3 : R413.toEdge (g i) (g (i + 1)) = ⟨s(g i, g (i + 1)), hadj i⟩ :=
    Subtype.ext (R413.coe_toEdge (hadj i))
  simp only [Finset.sum_range_one, add_zero] at h2
  rw [h3, ← h2, h1]

/-- The limiting excess along a ray: `T(b, g_i) + t_{e_i} + B(g_{i+1}, b) = T(b, g_i) - T(g_0, g_i) - B(b, g_0)`. -/
theorem excess_eq {ω : Config} {g : ℕ → ℤ × ℤ} (hg : IsRay ω g) {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    (hB : IsBusemann ω g B) (i : ℕ) (b : ℤ × ℤ) :
    (passageTime ω b (g i) : ℝ) + ω (R413.toEdge (g i) (g (i + 1))) + B (g (i + 1)) b =
      passageTime ω b (g i) - passageTime ω (g 0) (g i) - B b (g 0) := by
  have h1 := R418.isBusemann_calibration hB hg (Nat.le_succ i)
  have h2 := R418.isBusemann_calibration hB hg (Nat.zero_le i)
  have h3 := weight_eq_passageTime hg i
  have h4 := R418.isBusemann_add hB (g i) (g (i + 1)) b
  have h5 := R418.isBusemann_add hB (g 0) (g i) b
  have h6 := R418.isBusemann_add hB b (g 0) b
  have h7 := R418.isBusemann_add hB b b b
  linarith

/-- If the walk through the lowered edge `uv` is strictly shorter than the old distance `T(b, z)`, then every
geodesic from `b` to `z` in the lowered configuration uses the edge. -/
theorem mem_edges_of_lt {ω : Config} {u v b z : ℤ × ℤ} (huv : grid.Adj u v) {s : ℝ≥0}
    (hs : s ≤ ω (R413.toEdge u v))
    (hlt : (passageTime ω b u : ℝ) + s + passageTime ω v z < passageTime ω b z)
    (p : grid.Walk b z) (hp : IsGeodesic (Function.update ω (R413.toEdge u v) s) p) :
    ((R413.toEdge u v : Edge) : Sym2 (ℤ × ℤ)) ∈ p.edges := by
  by_contra hn
  set e := R413.toEdge u v with he
  set ω' := Function.update ω e s with hω'
  have hheq : ∀ f, f ≠ e → ω' f = ω f := fun f hf => Function.update_of_ne hf _ _
  have hle : ∀ f, ω' f ≤ ω f := fun f => by
    by_cases hf : f = e
    · subst hf; simp [hω', hs]
    · rw [hheq f hf]
  have hc : walkCost ω' p = walkCost ω p := R418.Trap.walkCost_raise_eq hheq p hn
  have h1 : (passageTime ω b z : ℝ) ≤ passageTime ω' b z := by
    have h : passageTime ω b z ≤ walkCost ω p := Glue.passageTime_le ω p
    have h' : walkCost ω' p = passageTime ω' b z := hp
    rw [← h', hc]
    exact_mod_cast h
  have hedge : passageTime ω' u v ≤ s := by
    have h := Glue.passageTime_le ω' (SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil)
    have h3 : e = ⟨s(u, v), huv⟩ := Subtype.ext (R413.coe_toEdge huv)
    rw [Glue.walkCost_cons, ← h3] at h
    simpa [hω', walkCost] using h
  have h2 : (passageTime ω' b z : ℝ) ≤ passageTime ω' b u + passageTime ω' u v + passageTime ω' v z := by
    have a1 : (passageTime ω' b z : ℝ) ≤ passageTime ω' b v + passageTime ω' v z := by
      exact_mod_cast Shape.passageTime_triangle ω' b v z
    have a2 : (passageTime ω' b v : ℝ) ≤ passageTime ω' b u + passageTime ω' u v := by
      exact_mod_cast Shape.passageTime_triangle ω' b u v
    linarith
  have h3 : (passageTime ω' b u : ℝ) ≤ passageTime ω b u := by
    exact_mod_cast R418.Trap.passageTime_mono hle b u
  have h4 : (passageTime ω' v z : ℝ) ≤ passageTime ω v z := by
    exact_mod_cast R418.Trap.passageTime_mono hle v z
  have h5 : (passageTime ω' u v : ℝ) ≤ s := by exact_mod_cast hedge
  linarith

end AhlbergHoffman.Ordinary.EventuallyMemEdgesOfIsGeodesicUpdateAux
