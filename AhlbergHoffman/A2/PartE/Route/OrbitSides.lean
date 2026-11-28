/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Route.PocketLineRays
public import AhlbergHoffman.A2.PartE.Route.CellFaces
public import AhlbergHoffman.A2.PartE.Route.Bridge
public import AhlbergHoffman.A2.PartE.Route.SidePhase
public import AhlbergHoffman.A2.PartE.Route.OrbitLine
public import AhlbergHoffman.A2.PartE.Infra.Planar.Sides
public import AhlbergHoffman.A2.PartE.Infra.Planar.PocketOrder
public import AhlbergHoffman.A2.PartB.CornerFlux.Separation.Orbit
public import AhlbergHoffman.A2.PartA.EndOrderAux

/-!
# The orbit crosses `Λ_m` once: sides of the crossed edges, the end order

Cell form of the crossing-system proposition.

* `eventually_isLeftOf_pocketLine_iff_route`: the planar lemma on the end order of the pocket for the rays
  `g_m^+`, `g_m^-` (disjoint by the phase confinement), with the tail of `c` off `Λ_m` by the finiteness of
  the intersections of non-coalescing rays on the metric event.
* `orbit_sides_route` and `orbit_sides_route_of_inj`: the orbit `n ↦ crossAt D ξ n` read backwards is a level line of the high set
  `{a_t > s}` (`IsLevelLine`), and the planar lemma on the sides of the cells (`pocketLineOfRays_sides`) puts the corners of the cells
  `q_n` on the right of `Λ_m` for `n ≥ m` and on its left for `n < m`. The only input is the injectivity of the
  crossed edges (`injective_crossAt_route`), an explicit hypothesis of `orbit_sides_route_of_inj`. No winding
  number and no column finiteness of `Λ_m` is used.
* `orbit_cells_sides_route`: the same argument for every corner of the cell
  `q_n`: for `n ≥ m` no corner is on the left of `Λ_m`, for `n < m` none is on its right.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

section Common

variable {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} {G : ContourField}
  {Ω : Set Config}

/-- The left ray of a crossed edge lies in `{a_t > s}` and the right ray in `{a_t < s}`. -/
private theorem orbitSides_phase (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξ : ξ ∈ crossSet D Ω) (m : ℤ) :
    (∀ k : ℕ, ξ.s < Profile D.b ξ.ω ξ.t (leftRay D G ξ m k)) ∧
      ∀ k : ℕ, Profile D.b ξ.ω ξ.t (rightRay D G ξ m k) < ξ.s := by
  obtain ⟨-, hω, ht⟩ := hξ
  obtain ⟨hxp, hxm⟩ := profile_xPlus_lt_lt_xMinus ξ m
  exact ⟨(sideRay_phase_route hΩ hω ht ξ.s (xMinus D ξ m)).1 hxm,
    (sideRay_phase_route hΩ hω ht ξ.s (xPlus D ξ m)).2 hxp⟩

/-- The two rays of a crossed edge are vertex disjoint. -/
private theorem orbitSides_disjoint (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξ : ξ ∈ crossSet D Ω) (m : ℤ) :
    Disjoint (Set.range (rightRay D G ξ m)) (Set.range (leftRay D G ξ m)) := by
  obtain ⟨hL, hR⟩ := orbitSides_phase hΩ hξ m
  rw [Set.disjoint_left]
  rintro v ⟨i, rfl⟩ ⟨j, hj⟩
  have h1 := hL j
  rw [hj] at h1
  linarith [hR i]

/-- The pocket line is the pocket line of the two rays, shifted by one. -/
private theorem orbitSides_pocketLine_eq (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξ : ξ ∈ crossSet D Ω) (m : ℤ) :
    pocketLine D G ξ m =
      fun k => pocketLineOfRays (rightRay D G ξ m) (leftRay D G ξ m) (k + 1) :=
  pocketLine_eq_pocketLineOfRays_of_ne D G ξ m
    (rightRay_one_ne_leftRay_zero_of_disjoint D G ξ m (orbitSides_disjoint hΩ hξ m))

private theorem orbitSides_adj (ξ : CrossState D) (m : ℤ) :
    Planar.squareLattice.Adj (rightRay D G ξ m 0) (leftRay D G ξ m 0) := by
  simpa [leftRay, rightRay, fieldRay_zero, xMinus, xPlus] using
    (Separation.adj_corner (crossAt D ξ m).q (crossAt D ξ m).i).symm

private theorem orbitSides_range_shift (ℓ : ℤ → ℤ × ℤ) :
    Set.range (fun k : ℤ => ℓ (k + 1)) = Set.range ℓ := by
  ext y
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k + 1, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k - 1, by simp⟩

/-- No vertex lies on both sides of the pocket line. -/
private theorem orbitSides_not_both (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξ : ξ ∈ crossSet D Ω) (m : ℤ) (z : Vertex) :
    ¬ (Planar.IsLeftOf (pocketLine D G ξ m) z ∧ Planar.IsRightOf (pocketLine D G ξ m) z) := by
  obtain ⟨hgm, hgp⟩ := pocketLineRays_isRay hΩ hξ m
  rw [orbitSides_pocketLine_eq hΩ hξ m, isLeftOf_comp_add_iff, isRightOf_comp_add_iff]
  exact not_isLeftOf_and_isRightOf_pocketLineOfRays hgp hgm (orbitSides_adj ξ m)
    (orbitSides_disjoint hΩ hξ m) z

/-- The range of the pocket line is the union of the ranges of the two rays. -/
private theorem orbitSides_range_pocketLine (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξ : ξ ∈ crossSet D Ω) (m : ℤ) :
    Set.range (pocketLine D G ξ m) = Set.range (rightRay D G ξ m) ∪ Set.range (leftRay D G ξ m) := by
  obtain ⟨hgm, hgp⟩ := pocketLineRays_isRay hΩ hξ m
  rw [orbitSides_pocketLine_eq hΩ hξ m, orbitSides_range_shift]
  exact (pocketLineOfRays_facts hgp hgm (orbitSides_adj ξ m) (orbitSides_disjoint hΩ hξ m)).2.2.2

end Common

/-! ### Sides and the end order -/

section EndOrder

variable {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} {G : ContourField}
  {Ω : Set Config}

/-- The tail of a ray with a different end from `g_m^+` and `g_m^-` is off `Λ_m`
(finite intersections of non-coalescing rays on the metric event). -/
private theorem orbitSides_eventually_notMem (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {ξ : CrossState D} (hξ : ξ ∈ crossSet D Ω) (m : ℤ) {c : Ray} (hc : c ∈ rays ξ.ω (c 0))
    (h₁ : ¬ Coalesce c (rightRay D G ξ m)) (h₂ : ¬ Coalesce c (leftRay D G ξ m)) :
    ∀ᶠ k : ℕ in atTop, c k ∉ Set.range (pocketLine D G ξ m) := by
  have hω : ξ.ω ∈ Ω := hξ.2.1
  have ht : ξ.t ∈ D.goodTimes ξ.ω := hξ.2.2
  obtain ⟨⟨hlow, -⟩, ⟨hup, -⟩⟩ := tLower_tUpper_mem_nodes_route hΩ hω ht
  have hmet := hΩ.metric ξ.ω hω
  have hpos : ∀ e : Edge, 0 < ξ.ω e := hmet.1
  have hgp : rightRay D G ξ m ∈ rays ξ.ω (rightRay D G ξ m 0) :=
    (hΩ.graph_tight ξ.ω hω _ hlow _).1.1
  have hgm : leftRay D G ξ m ∈ rays ξ.ω (leftRay D G ξ m 0) :=
    (hΩ.graph_tight ξ.ω hω _ hup _).1.1
  have hfp := PartA.finite_range_inter_of_not_coalesce hmet hc hgp h₁
  have hfm := PartA.finite_range_inter_of_not_coalesce hmet hc hgm h₂
  have hcinj : Function.Injective c :=
    (AhlbergHoffman.Glue.isRay_planar hpos hc.2).injective
  have hfin : {k : ℕ | c k ∈ range (rightRay D G ξ m) ∪ range (leftRay D G ξ m)}.Finite := by
    have hsub : {k : ℕ | c k ∈ range (rightRay D G ξ m) ∪ range (leftRay D G ξ m)} ⊆
        c ⁻¹' ((range c ∩ range (rightRay D G ξ m)) ∪ (range c ∩ range (leftRay D G ξ m))) := by
      intro k hk
      rcases hk with hk | hk
      · exact Or.inl ⟨⟨k, rfl⟩, hk⟩
      · exact Or.inr ⟨⟨k, rfl⟩, hk⟩
    exact (hfp.union hfm |>.preimage hcinj.injOn).subset hsub
  have hcof : ∀ᶠ k : ℕ in cofinite, c k ∉ range (rightRay D G ξ m) ∪ range (leftRay D G ξ m) :=
    hfin.compl_mem_cofinite
  rw [Nat.cofinite_eq_atTop] at hcof
  filter_upwards [hcof] with k hk
  rw [orbitSides_range_pocketLine hΩ hξ m]
  exact hk

/-- The tail of `c` is on the left of `Λ_m` iff the ends of
`(g_m^+, g_m^-, c)` are in counterclockwise order. -/
theorem eventually_isLeftOf_pocketLine_iff_route {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray}
    {D : VarData} {G : ContourField} {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {ξ : CrossState D} (hξ : ξ ∈ crossSet D Ω) (m : ℤ) {c : Ray} (hc : c ∈ rays ξ.ω (c 0))
    (h₁ : ¬ Coalesce c (rightRay D G ξ m)) (h₂ : ¬ Coalesce c (leftRay D G ξ m)) :
    (∀ᶠ k : ℕ in atTop, Planar.IsLeftOf (pocketLine D G ξ m) (c k)) ↔
      EndsCCW (rightRay D G ξ m) (leftRay D G ξ m) c := by
  obtain ⟨hgm, hgp⟩ := pocketLineRays_isRay hΩ hξ m
  have hpos : ∀ e : Edge, 0 < ξ.ω e := (hΩ.metric ξ.ω hξ.2.1).1
  have hcR : Planar.IsRay Planar.squareLattice c := AhlbergHoffman.Glue.isRay_planar hpos hc.2
  have hoff : ∀ᶠ k : ℕ in atTop, c k ∉ Set.range (rightRay D G ξ m) ∪ Set.range (leftRay D G ξ m) := by
    filter_upwards [orbitSides_eventually_notMem hΩ hξ m hc h₁ h₂] with k hk
    rwa [orbitSides_range_pocketLine hΩ hξ m] at hk
  have key := (endsCCW_iff_eventually_pocketLineOfRays hgp hgm (orbitSides_adj ξ m)
    (orbitSides_disjoint hΩ hξ m) hcR hoff).1
  rw [orbitSides_pocketLine_eq hΩ hξ m]
  refine Iff.trans ?_ key.symm
  exact ⟨fun h => h.mono fun k hk => (isLeftOf_comp_add_iff _ 1 _).1 hk,
    fun h => h.mono fun k hk => (isLeftOf_comp_add_iff _ 1 _).2 hk⟩

end EndOrder

/-! ### The sides of the crossed edges of the orbit -/

section Orbit

variable {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} {G : ContourField}
  {Ω : Set Config}

/-- The backward successor orbit of `PartB.CornerFlux` is the crossing sequence read backwards. -/
private theorem orbitSides_orb_eq (ξ : CrossState D) (n : ℤ) : orb ξ n = crossAt D ξ (-n) := by
  have h : succEquiv D.L D.b = (crossingPerm D)⁻¹ := by
    ext x
    rfl
  unfold orb crossAt
  rw [h, inv_zpow, ← zpow_neg]

private theorem orbitSides_dualEdge (ξ : CrossState D) (n : ℤ) :
    Separation.dualEdge (orbCell ξ) (orbDir ξ) n = (xMinus D ξ (-n), xPlus D ξ (-n)) := by
  simp only [Separation.dualEdge, orbCell, orbDir, xMinus, xPlus, orbitSides_orb_eq]

private theorem orbitSides_orbCell (ξ : CrossState D) (n : ℤ) :
    orbCell ξ (-n) = (crossAt D ξ n).q := by
  simp [orbCell, orbitSides_orb_eq]

/-- The orbit read backwards is a level line of the high set `{a_t > s}`, once the crossed edges are
distinct. -/
private theorem orbitSides_isLevelLine {ξ : CrossState D}
    (hinj : ∀ m n : ℤ, (xMinus D ξ m, xPlus D ξ m) = (xMinus D ξ n, xPlus D ξ n) → m = n) :
    IsLevelLine (orbCell ξ) (orbDir ξ) {v | ξ.s < Profile D.b ξ.ω ξ.t v} where
  step k := orbCell_succ ξ k
  high k := by
    rw [orbitSides_dualEdge]
    exact (profile_xPlus_lt_lt_xMinus ξ (-k)).2
  low k := by
    rw [orbitSides_dualEdge]
    exact not_lt.2 (profile_xPlus_lt_lt_xMinus ξ (-k)).1.le
  injective := by
    intro j k h
    rw [orbitSides_dualEdge, orbitSides_dualEdge] at h
    have := hinj _ _ h
    omega

/-- The corners of the cell `q_n` off `Λ_m` are on its right for `n ≥ m` and on its left for `n < m`
(planar lemma on the sides of the cells). -/
private theorem orbitSides_corner_sides (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξ : ξ ∈ crossSet D Ω)
    (hinj : ∀ m n : ℤ, (xMinus D ξ m, xPlus D ξ m) = (xMinus D ξ n, xPlus D ξ n) → m = n)
    (m n : ℤ) {z : Vertex} (hz : z = xMinus D ξ n ∨ z = xPlus D ξ n)
    (hzΛ : z ∉ Set.range (pocketLine D G ξ m)) :
    (m ≤ n → Planar.IsRightOf (pocketLine D G ξ m) z) ∧
      (n < m → Planar.IsLeftOf (pocketLine D G ξ m) z) := by
  obtain ⟨hgm, hgp⟩ := pocketLineRays_isRay hΩ hξ m
  obtain ⟨hphL, hphR⟩ := orbitSides_phase hΩ hξ m
  have hz' : z ∈ Set.range (Contour.corner (orbCell ξ (-n))) := by
    rw [orbitSides_orbCell]
    rcases hz with rfl | rfl
    · exact ⟨(crossAt D ξ n).i, rfl⟩
    · exact ⟨(crossAt D ξ n).i + 1, rfl⟩
  have hzΛ' : z ∉ Set.range (pocketLineOfRays (rightRay D G ξ m) (leftRay D G ξ m)) := by
    rwa [orbitSides_pocketLine_eq hΩ hξ m, orbitSides_range_shift] at hzΛ
  have h := pocketLineOfRays_sides (orbitSides_isLevelLine hinj) (m := -m) (k := -n) hgp hgm
    (by rw [orbitSides_dualEdge, neg_neg]; rfl) (by rw [orbitSides_dualEdge, neg_neg]; rfl)
    (fun j hj => absurd (hphR j) (not_lt.2 (le_of_lt hj))) hphL hz' hzΛ'
  rw [orbitSides_pocketLine_eq hΩ hξ m, isRightOf_comp_add_iff, isLeftOf_comp_add_iff]
  exact ⟨fun hmn => h.1 (by omega), fun hnm => h.2 (by omega)⟩

/-- The sides of the crossed edges of the orbit (as in `orbit_sides_route`), with the injectivity of the crossed edges (as in `injective_crossAt_route`) as a hypothesis. -/
theorem orbit_sides_route_of_inj {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData}
    {G : ContourField} {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξ : ξ ∈ crossSet D Ω)
    (hinj : ∀ m n : ℤ, (xMinus D ξ m, xPlus D ξ m) = (xMinus D ξ n, xPlus D ξ n) → m = n)
    (m n : ℤ) :
    (m < n → ¬ Planar.IsLeftOf (pocketLine D G ξ m) (xMinus D ξ n) ∧
        ¬ Planar.IsLeftOf (pocketLine D G ξ m) (xPlus D ξ n)) ∧
      (n < m → ¬ Planar.IsRightOf (pocketLine D G ξ m) (xMinus D ξ n) ∧
        ¬ Planar.IsRightOf (pocketLine D G ξ m) (xPlus D ξ n)) := by
  have key : ∀ z : Vertex, (z = xMinus D ξ n ∨ z = xPlus D ξ n) →
      (m < n → ¬ Planar.IsLeftOf (pocketLine D G ξ m) z) ∧
        (n < m → ¬ Planar.IsRightOf (pocketLine D G ξ m) z) := by
    intro z hz
    refine ⟨fun hmn hL => ?_, fun hnm hR => ?_⟩
    · exact orbitSides_not_both hΩ hξ m z
        ⟨hL, (orbitSides_corner_sides hΩ hξ hinj m n hz hL.notMem_range).1 hmn.le⟩
    · exact orbitSides_not_both hΩ hξ m z
        ⟨(orbitSides_corner_sides hΩ hξ hinj m n hz hR.notMem_range).2 hnm, hR⟩
  exact ⟨fun h => ⟨(key _ (Or.inl rfl)).1 h, (key _ (Or.inr rfl)).1 h⟩,
    fun h => ⟨(key _ (Or.inl rfl)).2 h, (key _ (Or.inr rfl)).2 h⟩⟩

/-- The sides of the crossed edges of the orbit: for `m < n` the corners of the crossed edge `ẽ_n` are not on the left of `Λ_m`, and for
`n < m` they are not on its right. The injectivity of the crossed edges is `injective_crossAt_route`. -/
theorem orbit_sides_route {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData}
    {G : ContourField} {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξ : ξ ∈ crossSet D Ω) (m n : ℤ) :
    (m < n → ¬ Planar.IsLeftOf (pocketLine D G ξ m) (xMinus D ξ n) ∧
        ¬ Planar.IsLeftOf (pocketLine D G ξ m) (xPlus D ξ n)) ∧
      (n < m → ¬ Planar.IsRightOf (pocketLine D G ξ m) (xMinus D ξ n) ∧
        ¬ Planar.IsRightOf (pocketLine D G ξ m) (xPlus D ξ n)) :=
  orbit_sides_route_of_inj hΩ hξ (injective_crossAt_route hΩ hξ.2.1 hξ.2.2).2 m n

/-- Every corner of the cell `q_n` off `Λ_m` is on its right for `n ≥ m` and on its left for `n < m` (planar lemma on the sides
of the cells, for a corner given as a member of the range of `corner`). -/
private theorem orbitSides_cell_corner_sides (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξ : ξ ∈ crossSet D Ω)
    (hinj : ∀ m n : ℤ, (xMinus D ξ m, xPlus D ξ m) = (xMinus D ξ n, xPlus D ξ n) → m = n)
    (m n : ℤ) {z : Vertex} (hz' : z ∈ Set.range (Contour.corner (orbCell ξ (-n))))
    (hzΛ : z ∉ Set.range (pocketLine D G ξ m)) :
    (m ≤ n → Planar.IsRightOf (pocketLine D G ξ m) z) ∧
      (n < m → Planar.IsLeftOf (pocketLine D G ξ m) z) := by
  obtain ⟨hgm, hgp⟩ := pocketLineRays_isRay hΩ hξ m
  obtain ⟨hphL, hphR⟩ := orbitSides_phase hΩ hξ m
  have hzΛ' : z ∉ Set.range (pocketLineOfRays (rightRay D G ξ m) (leftRay D G ξ m)) := by
    rwa [orbitSides_pocketLine_eq hΩ hξ m, orbitSides_range_shift] at hzΛ
  have h := pocketLineOfRays_sides (orbitSides_isLevelLine hinj) (m := -m) (k := -n) hgp hgm
    (by rw [orbitSides_dualEdge, neg_neg]; rfl) (by rw [orbitSides_dualEdge, neg_neg]; rfl)
    (fun j hj => absurd (hphR j) (not_lt.2 (le_of_lt hj))) hphL hz' hzΛ'
  rw [orbitSides_pocketLine_eq hΩ hξ m, isRightOf_comp_add_iff, isLeftOf_comp_add_iff]
  exact ⟨fun hmn => h.1 (by omega), fun hnm => h.2 (by omega)⟩

/-- **The sides of the line `Λ_m` at the cells of the orbit.** For `ξ ∈ Σ_cross` with `ω ∈ Ω`, `m, n ∈ ℤ` and a corner `z` of the cell `q_n`:
if `n ≥ m`, `z` is not on the left of `Λ_m`; if `n < m`, `z` is not on its right. The orbit read backwards is a level
line of `{a_t > s}` (the crossed edges are distinct, `injective_crossAt_route`), so the planar lemma on the sides of the cells
(`pocketLineOfRays_sides`) puts a corner off `Λ_m` on the right for `n ≥ m` and on the left for `n < m`; a corner on
the left (right) is off `Λ_m`, and no vertex is on both sides (`not_isLeftOf_and_isRightOf_pocketLineOfRays`). -/
theorem orbit_cells_sides_route {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData}
    {G : ContourField} {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {ξ : CrossState D} (hξ : ξ ∈ crossSet D Ω) (m n : ℤ) (k : Fin 4) :
    (m ≤ n → ¬ Planar.IsLeftOf (pocketLine D G ξ m) (corner (crossAt D ξ n).q k)) ∧
      (n < m → ¬ Planar.IsRightOf (pocketLine D G ξ m) (corner (crossAt D ξ n).q k)) := by
  have hinj := (injective_crossAt_route hΩ hξ.2.1 hξ.2.2).2
  have hz' : corner (crossAt D ξ n).q k ∈ Set.range (Contour.corner (orbCell ξ (-n))) := by
    rw [orbitSides_orbCell]
    exact ⟨k, rfl⟩
  refine ⟨fun hmn hL => ?_, fun hnm hR => ?_⟩
  · exact orbitSides_not_both hΩ hξ m _
      ⟨hL, (orbitSides_cell_corner_sides hΩ hξ hinj m n hz' hL.notMem_range).1 hmn⟩
  · exact orbitSides_not_both hΩ hξ m _
      ⟨(orbitSides_cell_corner_sides hΩ hξ hinj m n hz' hR.notMem_range).2 hnm, hR⟩

end Orbit

/-! ### The winding number of `Λ_m` at the cells of the orbit -/

section Winding

variable {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} {G : ContourField}
  {Ω : Set Config}

end Winding

end AhlbergHoffman.A2.PartE
