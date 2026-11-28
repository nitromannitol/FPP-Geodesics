/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Route.NearestParams
public import AhlbergHoffman.A2.PartE.Route.SidePhase
public import AhlbergHoffman.A2.PartB.CornerFlux.CommonLattice
public import AhlbergHoffman.A2.PartE.Infra.Planar.Pocket
public import AhlbergHoffman.A2.PartB.CornerFlux.Separation.Jump
public import AhlbergHoffman.Infra.RayGlue

/-!
# The pocket line is the line of two tree-like rays (cell form)

The ray `a = pocketRay g_m^- g_m^+` runs `x̃_m^-, x̃_m^+ = g_m^+(0), g_m^+(1), …`; it is a simple lattice
ray from the root `x̃_m^-` of the simple ray `g_m^-`, tree-like with it (the two parts are vertex disjoint
except at the root), and `lineOfRays a g_m^- = Λ_m`.

* `pocketLine_eq_lineOfRays_route_of_disjoint`: this with the vertex-disjointness of `g_m^-` and `g_m^+`
  as an explicit hypothesis.
* `pocketLine_eq_lineOfRays_route`: the vertex-disjointness of `g_m^-` (in `{a_t > s}`) and
  `g_m^+` (in `{a_t < s}`) follows from the phase confinement (`sideRay_phase_route`).
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

section Rays

variable {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} {G : ContourField}
  {Ω : Set Config}

/-- The left and right rays of a crossing state are simple lattice rays. -/
theorem pocketLineRays_isRay (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξ : ξ ∈ crossSet D Ω) (n : ℤ) :
    Planar.IsRay Planar.squareLattice (leftRay D G ξ n) ∧
      Planar.IsRay Planar.squareLattice (rightRay D G ξ n) := by
  obtain ⟨-, hω, ht⟩ := hξ
  have hpos : ∀ e : Edge, 0 < ξ.ω e := (hΩ.metric ξ.ω hω).1
  obtain ⟨⟨hlow, -⟩, ⟨hup, -⟩⟩ := tLower_tUpper_mem_nodes_route hΩ hω ht
  exact ⟨AhlbergHoffman.Glue.isRay_planar hpos (hΩ.graph_tight ξ.ω hω _ hup _).1.1.2,
    AhlbergHoffman.Glue.isRay_planar hpos (hΩ.graph_tight ξ.ω hω _ hlow _).1.1.2⟩

end Rays

/-- `pocketLine_eq_lineOfRays_route`, with the vertex-disjointness of `g_m^-` and `g_m^+` as a
hypothesis. -/
theorem pocketLine_eq_lineOfRays_route_of_disjoint {P : Measure Config}
    {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} {G : ContourField} {Ω : Set Config}
    (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D} (hξ : ξ ∈ crossSet D Ω) (m : ℤ)
    (hdisj : Disjoint (Set.range (leftRay D G ξ m)) (Set.range (rightRay D G ξ m))) :
    ∃ a : Ray, a 0 = xMinus D ξ m ∧ (∀ l : ℕ, a (l + 1) = rightRay D G ξ m l) ∧
      Planar.IsRay Planar.squareLattice a ∧ Planar.IsRay Planar.squareLattice (leftRay D G ξ m) ∧
      Planar.TreeLike a (leftRay D G ξ m) ∧ a ≠ leftRay D G ξ m ∧
      Planar.lineOfRays a (leftRay D G ξ m) = pocketLine D G ξ m := by
  obtain ⟨hgp, hgm⟩ := pocketLineRays_isRay hΩ hξ m
  have hadj : Planar.squareLattice.Adj (leftRay D G ξ m 0) (rightRay D G ξ m 0) := by
    simpa [leftRay, rightRay, fieldRay_zero, xMinus, xPlus] using
      Separation.adj_corner (crossAt D ξ m).q (crossAt D ξ m).i
  obtain ⟨hRay, hTree, hne, hsplit, -⟩ := pocketRay_facts hgp hgm hadj hdisj
  have hzero : pocketRay (leftRay D G ξ m) (rightRay D G ξ m) 0 = xMinus D ξ m := by
    simp [pocketRay, leftRay, fieldRay_zero]
  have hsucc : ∀ l : ℕ, pocketRay (leftRay D G ξ m) (rightRay D G ξ m) (l + 1) = rightRay D G ξ m l :=
    fun l => by simp [pocketRay]
  have htree' : Planar.TreeLike (pocketRay (leftRay D G ξ m) (rightRay D G ξ m)) (leftRay D G ξ m) :=
    fun i j h => by
      obtain ⟨hij, hk⟩ := hTree j i h.symm
      exact ⟨hij.symm, fun k hk' => (hk k (hij ▸ hk')).symm⟩
  have hroot : leftRay D G ξ m 0 = pocketRay (leftRay D G ξ m) (rightRay D G ξ m) 0 := by
    simp [pocketRay]
  have hsplit' : Planar.splitIndex (pocketRay (leftRay D G ξ m) (rightRay D G ξ m))
      (leftRay D G ξ m) = 0 := by
    rw [Planar.splitIndex_comm hroot hne, hsplit]
  refine ⟨pocketRay (leftRay D G ξ m) (rightRay D G ξ m), hzero, hsucc, hRay, hgp, htree',
    fun h => hne h.symm, ?_⟩
  funext k
  unfold Planar.lineOfRays
  rw [hsplit']
  by_cases hk : 0 ≤ k
  · rw [ite_eq_left hk, pocketLine_nonneg D G ξ m hk, zero_add]
  · rw [ite_eq_right hk, pocketLine_neg D G ξ m (not_le.1 hk)]
    have : 0 + k.natAbs = (-k - 1).toNat + 1 := by omega
    rw [this, hsucc]

/-- `Λ_m` is the line of two tree-like rays from the root `x̃_m^-`. -/
theorem pocketLine_eq_lineOfRays_route {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray}
    {D : VarData} {G : ContourField} {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {ξ : CrossState D} (hξ : ξ ∈ crossSet D Ω) (m : ℤ) :
    ∃ a : Ray, a 0 = xMinus D ξ m ∧ (∀ l : ℕ, a (l + 1) = rightRay D G ξ m l) ∧
      Planar.IsRay Planar.squareLattice a ∧ Planar.IsRay Planar.squareLattice (leftRay D G ξ m) ∧
      Planar.TreeLike a (leftRay D G ξ m) ∧ a ≠ leftRay D G ξ m ∧
      Planar.lineOfRays a (leftRay D G ξ m) = pocketLine D G ξ m := by
  refine pocketLine_eq_lineOfRays_route_of_disjoint hΩ hξ m ?_
  obtain ⟨-, hω, ht⟩ := hξ
  obtain ⟨hxp, hxm⟩ := profile_xPlus_lt_lt_xMinus ξ m
  rw [Set.disjoint_left]
  rintro v ⟨i, rfl⟩ ⟨j, hj⟩
  have h1 := (sideRay_phase_route hΩ hω ht ξ.s (xMinus D ξ m)).1 hxm i
  have h2 := (sideRay_phase_route hΩ hω ht ξ.s (xPlus D ξ m)).2 hxp j
  have e : leftRay D G ξ m i = rightRay D G ξ m j := hj.symm
  have h1' : ξ.s < Profile D.b ξ.ω ξ.t (leftRay D G ξ m i) := h1
  have h2' : Profile D.b ξ.ω ξ.t (rightRay D G ξ m j) < ξ.s := h2
  rw [e] at h1'
  linarith

end AhlbergHoffman.A2.PartE
