/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.PartC.BracketAux.Shift
public import AhlbergHoffman.Bridge.Shift
public import AhlbergHoffman.Statements.IsGeodesic

/-!
# Pulling a walk back along a lattice shift

Helper for `exists_shifted_prefix`: a walk of the grid from `u + x` to `v + x` is the image under
the translation by `x` of a walk from `u` to `v` of the same length, whose vertices are the
vertices of the original walk minus `x`, and the walk is a geodesic of `ω` exactly when the
preimage is a geodesic of `θ_x ω`.
-/

public section

namespace AhlbergHoffman.A2.Prescribed

/-- A walk from `u'` to `v'` is the translate by `x` of a walk from `u` to `v` whenever
`u + x = u'` and `v + x = v'`; the preimage has the same length, vertices shifted by `-x`, and is a
geodesic of `θ_x ω` iff the original is a geodesic of `ω`. -/
theorem prefixShift_exists_walk (x : ℤ × ℤ) {u v u' v' : ℤ × ℤ} (hu : u + x = u')
    (hv : v + x = v') (p : grid.Walk u' v') :
    ∃ q : grid.Walk u v, q.length = p.length ∧ (∀ l, q.getVert l + x = p.getVert l) ∧
      ∀ ω : Config, IsGeodesic ω p ↔ IsGeodesic (latticeShift x ω) q := by
  subst hu hv
  let e := Bridge.walkEquivOfIso (Bridge.shiftIso x) u v
  let q : grid.Walk u v := e.symm p
  have hq : e q = p := Equiv.apply_symm_apply e p
  refine ⟨q, ?_, ?_, ?_⟩
  · rw [← hq]
    exact (Bridge.length_walkEquivOfIso (Bridge.shiftIso x) q).symm
  · intro l
    rw [← hq]
    exact (SimpleGraph.Walk.getVert_map (Bridge.shiftIso x).toHom q l).symm
  · intro ω
    rw [PartC.isGeodesic_latticeShift_iff x ω q]
    change IsGeodesic ω p ↔ IsGeodesic ω (e q)
    rw [hq]
    exact Iff.rfl

end AhlbergHoffman.A2.Prescribed
