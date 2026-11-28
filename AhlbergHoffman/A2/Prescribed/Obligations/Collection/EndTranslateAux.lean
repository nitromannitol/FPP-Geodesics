/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.Shape.Basic
public import AhlbergHoffman.A2.PartC.BracketAux.Shift
public import AhlbergHoffman.R418.Trap.Shift
public import AhlbergHoffman.Bridge.Shift
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsGeodesic

/-!
# Transport of geodesics and rays along a lattice shift

Helpers for `isRepresentedEnd_translate`: a finite geodesic of `θ_x ω` from `u` to `v` becomes a
finite geodesic of `ω` from `u + x` to `v + x`, with the same length and the vertices translated by
`x`; and a ray of `θ_x ω` from `y - x` becomes the ray `k ↦ x + g k` of `ω` from `y`.
-/

public section

namespace AhlbergHoffman.A2.Prescribed

/-- A finite geodesic of `θ_x ω` from `u` to `v` is, after translating its vertices by `x`, a
geodesic of `ω` from `y = u + x` to `v + x` of the same length. -/
theorem endTranslate_walk_shift (x : ℤ × ℤ) (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v)
    (hp : IsGeodesic (latticeShift x ω) p) {y : ℤ × ℤ} (hy : u + x = y) :
    ∃ q : grid.Walk y (v + x), IsGeodesic ω q ∧ q.length = p.length ∧
      ∀ l, q.getVert l = p.getVert l + x := by
  subst hy
  refine ⟨Bridge.walkEquivOfIso (Bridge.shiftIso x) u v p,
    (PartC.isGeodesic_latticeShift_iff x ω p).1 hp, Bridge.length_walkEquivOfIso _ p, ?_⟩
  intro l
  exact SimpleGraph.Walk.getVert_map (Bridge.shiftIso x).toHom p l

/-- A ray of `θ_x ω` from `y - x` translates to the ray `k ↦ x + g k` of `ω` from `y`. -/
theorem endTranslate_mem_rays (x : ℤ × ℤ) (ω : Config) (y : ℤ × ℤ) (g : ℕ → ℤ × ℤ)
    (hg : g ∈ rays (latticeShift x ω) (y - x)) : (fun k => x + g k) ∈ rays ω y := by
  rw [latticeShift_eq_shift] at hg
  have h := (R418.Trap.mem_rays_envAct_iff x ω (y - x) g).1 hg
  rw [sub_add_cancel] at h
  simpa only [add_comm] using h

end AhlbergHoffman.A2.Prescribed
