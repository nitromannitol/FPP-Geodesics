/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsRay
public import AhlbergHoffman.Statements.RaySegment
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Infra.RayGlue

/-!
# The prescribed coalescing family: initial segments of rays

Source: Part I, Section 9 ("Tested at its own vertices, it must be the limit path at
its root").

Every initial segment of a ray from `x` is a geodesic walk from `x` to the corresponding vertex, and its vertices are
the first vertices of the ray.
-/

@[expose] public section

namespace AhlbergHoffman.Ordinary.PrescribedFamilyAux

open SimpleGraph

/-- Copying a geodesic walk along equalities of its endpoints keeps it a geodesic. -/
theorem isGeodesic_copy {ω : Config} {u v u' v' : ℤ × ℤ} {p : grid.Walk u v} (hu : u = u') (hv : v = v')
    (hp : IsGeodesic ω p) : IsGeodesic ω (p.copy hu hv) := by
  subst hu hv
  exact hp

/-- The vertices of the segment of a ray starting at index `0` are the vertices of the ray. -/
theorem getVert_raySegment (g : ℕ → ℤ × ℤ) (hg : ∀ k, grid.Adj (g k) (g (k + 1))) (n k : ℕ) (hk : k ≤ n) :
    (raySegment g hg 0 n).getVert k = g k := by
  rw [Walk.getVert_eq_support_getElem _ (by rw [Glue.length_raySegment]; exact hk)]
  simp only [Glue.support_raySegment, List.getElem_map, List.getElem_range, zero_add]

/-- Every initial segment of a ray from `x` is a geodesic walk from `x` to `g n` whose first `n + 1` vertices are those
of the ray. -/
theorem exists_isGeodesic_getVert_eq {ω : Config} {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x) (n : ℕ) :
    ∃ p : grid.Walk x (g n), IsGeodesic ω p ∧ ∀ k : ℕ, k ≤ n → p.getVert k = g k := by
  obtain ⟨h0, hadj, hgeo⟩ := hg
  refine ⟨(raySegment g hadj 0 n).copy h0 (by rw [zero_add]), ?_, fun k hk => ?_⟩
  · exact isGeodesic_copy _ _ (hgeo 0 n)
  · rw [Walk.getVert_copy]
    exact getVert_raySegment g hadj n k hk

end AhlbergHoffman.Ordinary.PrescribedFamilyAux
