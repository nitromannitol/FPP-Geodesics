/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Route.NearestParams
public import AhlbergHoffman.A2.PartE.Route.Bridge
public import AhlbergHoffman.A2.PartE.Route.SidePhase
public import AhlbergHoffman.A2.PartE.Infra.Planar.Pocket
public import AhlbergHoffman.A2.PartA.EndOrderAux
public import AhlbergHoffman.Infra.RayGlue
public import AhlbergHoffman.A2.PartB.CornerFlux.Separation.Orbit
public import AhlbergHoffman.A2.PartB.CornerFlux.Separation.Jump
public import AhlbergHoffman.A2.PartB.CornerFlux.Separation.Core

/-!
# The crossing sequence is injective, the side rays are disjoint and `Λ_m` is a proper line

Cell form of the crossing-system proposition.

* `injective_crossAt_route`: the crossed lattice edges of the level curve are pairwise distinct. If the
  orbit of a crossing state were periodic, the crossed dual cells would form a closed dual walk `f 0, …, f p`
  (`f p = f 0`). Its winding number `orbitLoopWp` around primal vertices (a finite sum of the signed crossings
  of an upward half-line) vanishes far from the walk, is unchanged along every primal edge that the walk does
  not cross, and differs across the first crossed edge (all crossings go from the high to the low side, so the
  signed count does not cancel). The left ray `γ_{t^+}(x̃^-)` stays in `{a_t > s}` and the right ray
  `γ_{t^-}(x̃^+)` in `{a_t < s}` (`sideRay_phase_route`), so they cross no edge of the walk, and as simple
  rays they leave every box; both ends of the crossed edge then have winding number `0`
  (`orbitLoop_false`).
* `sideRay_disjoint_pocketLine_isLine_route`: the left rays lie in `{a_t > s}` and the right rays in
  `{a_t < s}`, so they are disjoint and never coalesce; the pocket line is the line `pocketLineOfRays` of the two
  rays (`pocketLineOfRays_facts`) and tends to infinity (injective).
* `eventually_notMem_pocketLine_route`: a geodesic ray that coalesces with neither side ray meets each in
  a finite set (`PartA.finite_range_inter_of_not_coalesce`) and is injective, so its tail avoids `Λ_m`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

section Loop

/-- Signed crossings of the half-line above `z` by the closed dual walk `f 0, …, f p`. -/
def orbitLoopW (f : ℕ → Vertex) (p : ℕ) (z : Vertex) : ℤ :=
  ∑ j ∈ Finset.range p, Planar.crossing (f j) (f (j + 1)) z

/-- Net traversals of the dual edge `x → y` by the closed dual walk. -/
def orbitLoopN (f : ℕ → Vertex) (p : ℕ) (x y : Vertex) : ℤ :=
  ∑ j ∈ Finset.range p, Planar.stepNet x y (f j) (f (j + 1))

/-- The primal edge crossed by the `j`-th step of the dual walk. -/
def orbitLoopEdge (f : ℕ → Vertex) (ι : ℕ → Fin 4) (j : ℕ) : Vertex × Vertex :=
  (corner (f j) (ι j), corner (f j) (ι j + 1))

/-- The signed number of crossings of the primal edge between `x` and `y`. -/
def orbitLoopCount (f : ℕ → Vertex) (ι : ℕ → Fin 4) (p : ℕ) (x y : Vertex) : ℤ :=
  ∑ j ∈ Finset.range p, ((if orbitLoopEdge f ι j = (y, x) then 1 else 0) -
    (if orbitLoopEdge f ι j = (x, y) then 1 else 0))

/-- The winding number of the closed dual walk at the primal vertex `x`. -/
def orbitLoopWp (f : ℕ → Vertex) (p : ℕ) (x : Vertex) : ℤ := orbitLoopW f p (x - (1, 1))

variable {f : ℕ → Vertex} {ι : ℕ → Fin 4} {p : ℕ}

theorem orbitLoop_isWindingPair (hadj : ∀ j, Planar.squareLattice.Adj (f j) (f (j + 1))) (hper : f p = f 0) :
    Planar.IsWindingPair (orbitLoopW f p) (orbitLoopN f p) where
  up z := by
    unfold orbitLoopW orbitLoopN
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => Planar.crossing_sub_up _ _ z
  right z := by
    unfold orbitLoopW orbitLoopN
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl fun j _ => Planar.crossing_sub_right (hadj j) z,
      Finset.sum_add_distrib,
      Finset.sum_range_sub' (fun j => Planar.colAbove z (f j)), hper, sub_self, zero_add]
  antisymm x y := by
    unfold orbitLoopN
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => Planar.stepNet_swap _ _ _ _

theorem orbitLoop_adj_of_step (hstep : ∀ j, f (j + 1) = f j + step (ι j)) (j : ℕ) :
    Planar.squareLattice.Adj (f j) (f (j + 1)) := by
  rw [hstep j]; exact Separation.adj_step _ _

theorem orbitLoop_sub_right (hstep : ∀ j, f (j + 1) = f j + step (ι j)) (hper : f p = f 0)
    (x : Vertex) :
    orbitLoopWp f p x - orbitLoopWp f p (x + (1, 0)) = orbitLoopCount f ι p x (x + (1, 0)) := by
  have h := (orbitLoop_isWindingPair (orbitLoop_adj_of_step hstep) hper).right (x - (1, 1))
  have e : x + (1, 0) - (1, 1) = x - (1, 1) + (1, 0) := by ext <;> simp
  unfold orbitLoopWp
  rw [e, h]
  unfold orbitLoopN orbitLoopCount
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hstep j, Separation.stepNet_horiz]
  rfl

theorem orbitLoop_sub_up (hstep : ∀ j, f (j + 1) = f j + step (ι j)) (hper : f p = f 0)
    (x : Vertex) :
    orbitLoopWp f p x - orbitLoopWp f p (x + (0, 1)) = orbitLoopCount f ι p x (x + (0, 1)) := by
  have h := (orbitLoop_isWindingPair (orbitLoop_adj_of_step hstep) hper).up (x - (1, 1))
  have e : x + (0, 1) - (1, 1) = x - (1, 1) + (0, 1) := by ext <;> simp
  unfold orbitLoopWp
  rw [e, h]
  unfold orbitLoopN orbitLoopCount
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hstep j, Separation.stepNet_vert]
  rfl

theorem orbitLoopCount_swap (x y : Vertex) :
    orbitLoopCount f ι p y x = - orbitLoopCount f ι p x y := by
  unfold orbitLoopCount
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The jump of the winding number across a primal edge is the signed crossing count. -/
theorem orbitLoop_sub_of_adj (hstep : ∀ j, f (j + 1) = f j + step (ι j)) (hper : f p = f 0)
    {x y : Vertex} (hxy : Planar.squareLattice.Adj x y) :
    orbitLoopWp f p x - orbitLoopWp f p y = orbitLoopCount f ι p x y := by
  rw [Planar.squareLattice_adj_iff] at hxy
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  simp only at hxy
  rcases hxy with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · have := orbitLoop_sub_right hstep hper (x1, x2)
    have e : ((x1, x2) : Vertex) + (1, 0) = (y1, y2) := by ext <;> simp [h, h']
    rwa [e] at this
  · have := orbitLoop_sub_up hstep hper (x1, x2)
    have e : ((x1, x2) : Vertex) + (0, 1) = (y1, y2) := by ext <;> simp [h, h']
    rwa [e] at this
  · have := orbitLoop_sub_right hstep hper (y1, y2)
    have e : ((y1, y2) : Vertex) + (1, 0) = (x1, x2) := by ext <;> simp [h, h']
    rw [e, orbitLoopCount_swap] at this
    linarith
  · have := orbitLoop_sub_up hstep hper (y1, y2)
    have e : ((y1, y2) : Vertex) + (0, 1) = (x1, x2) := by ext <;> simp [h, h']
    rw [e, orbitLoopCount_swap] at this
    linarith

theorem orbitLoopW_eq_zero_of_fst_ne (z : Vertex) (h : ∀ j ≤ p, (f j).1 ≠ z.1) :
    orbitLoopW f p z = 0 := by
  unfold orbitLoopW
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  have h1 := h j (by omega)
  have h2 := h (j + 1) (by omega)
  unfold Planar.crossing
  split_ifs <;> omega

theorem orbitLoopW_eq_zero_of_snd_le (z : Vertex) (h : ∀ j ≤ p, (f j).2 ≤ z.2) :
    orbitLoopW f p z = 0 := by
  unfold orbitLoopW
  exact Finset.sum_eq_zero fun j hj => Planar.crossing_eq_zero_of_snd_le
    (h j (by have := Finset.mem_range.1 hj; omega))

theorem orbitLoopW_eq_zero_of_lt_snd (hadj : ∀ j, Planar.squareLattice.Adj (f j) (f (j + 1)))
    (hper : f p = f 0) (z : Vertex) (h : ∀ j ≤ p, z.2 < (f j).2) : orbitLoopW f p z = 0 := by
  unfold orbitLoopW
  rw [Finset.sum_congr rfl fun j hj => Planar.crossing_eq_colRight_sub (hadj j)
    (h j (by have := Finset.mem_range.1 hj; omega)),
    Finset.sum_range_sub' (fun j => Planar.colRight z (f j)), hper, sub_self]

/-- Far from the box containing the closed dual walk the winding number vanishes. -/
theorem orbitLoopWp_eq_zero_of_far (hadj : ∀ j, Planar.squareLattice.Adj (f j) (f (j + 1)))
    (hper : f p = f 0) {M : ℤ}
    (hM : ∀ j ≤ p, -M ≤ (f j).1 ∧ (f j).1 ≤ M ∧ -M ≤ (f j).2 ∧ (f j).2 ≤ M) {x : Vertex}
    (hx : x.1 < -M - 1 ∨ M + 1 < x.1 ∨ x.2 < -M - 1 ∨ M + 1 < x.2) : orbitLoopWp f p x = 0 := by
  unfold orbitLoopWp
  rcases hx with hx | hx | hx | hx
  · refine orbitLoopW_eq_zero_of_fst_ne _ fun j hj => ?_
    have := hM j hj
    simp only [Prod.fst_sub]
    omega
  · refine orbitLoopW_eq_zero_of_fst_ne _ fun j hj => ?_
    have := hM j hj
    simp only [Prod.fst_sub]
    omega
  · refine orbitLoopW_eq_zero_of_lt_snd hadj hper _ fun j hj => ?_
    have := hM j hj
    simp only [Prod.snd_sub]
    omega
  · refine orbitLoopW_eq_zero_of_snd_le _ fun j hj => ?_
    have := hM j hj
    simp only [Prod.snd_sub]
    omega

/-- A primal path crossing no edge of the closed dual walk has constant winding number. -/
theorem orbitLoopWp_ray (hstep : ∀ j, f (j + 1) = f j + step (ι j)) (hper : f p = f 0)
    {g : ℕ → Vertex} (hg : ∀ k, Planar.squareLattice.Adj (g k) (g (k + 1)))
    (hno : ∀ k j, j < p → orbitLoopEdge f ι j ≠ (g k, g (k + 1)) ∧
      orbitLoopEdge f ι j ≠ (g (k + 1), g k)) (k : ℕ) :
    orbitLoopWp f p (g k) = orbitLoopWp f p (g 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih]
    have h := orbitLoop_sub_of_adj hstep hper (hg k)
    have h0 : orbitLoopCount f ι p (g k) (g (k + 1)) = 0 := by
      unfold orbitLoopCount
      refine Finset.sum_eq_zero fun j hj => ?_
      have := hno k j (Finset.mem_range.1 hj)
      rw [ite_eq_right this.2, ite_eq_right this.1, sub_self]
    omega

theorem orbitLoop_exists_far {g : ℕ → Vertex} (hg : Function.Injective g) (M : ℤ) :
    ∃ k, (g k).1 < -M - 1 ∨ M + 1 < (g k).1 ∨ (g k).2 < -M - 1 ∨ M + 1 < (g k).2 := by
  by_contra hcon
  push Not at hcon
  have hfin : (Set.Icc ((-M - 1, -M - 1) : Vertex) (M + 1, M + 1)).Finite := Set.finite_Icc _ _
  have hsub : Set.range g ⊆ Set.Icc ((-M - 1, -M - 1) : Vertex) (M + 1, M + 1) := by
    rintro _ ⟨k, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := hcon k
    exact ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩
  exact Set.infinite_range_of_injective hg (hfin.subset hsub)

theorem orbitLoop_bound (f : ℕ → Vertex) (p : ℕ) :
    ∃ M : ℤ, ∀ j ≤ p, -M ≤ (f j).1 ∧ (f j).1 ≤ M ∧ -M ≤ (f j).2 ∧ (f j).2 ≤ M := by
  refine ⟨∑ j ∈ Finset.range (p + 1), (|(f j).1| + |(f j).2|), fun j hj => ?_⟩
  have h := Finset.single_le_sum (f := fun j => |(f j).1| + |(f j).2|)
    (fun j _ => by positivity) (Finset.mem_range.2 (by omega : j < p + 1))
  have h1 := abs_le.1 (show |(f j).1| ≤ ∑ j ∈ Finset.range (p + 1), (|(f j).1| + |(f j).2|) from
    by linarith [abs_nonneg (f j).2])
  have h2 := abs_le.1 (show |(f j).2| ≤ ∑ j ∈ Finset.range (p + 1), (|(f j).1| + |(f j).2|) from
    by linarith [abs_nonneg (f j).1])
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- A primal ray escaping to infinity and crossing no edge of the closed dual walk has winding
number zero. -/
theorem orbitLoopWp_ray_eq_zero (hstep : ∀ j, f (j + 1) = f j + step (ι j)) (hper : f p = f 0)
    {g : ℕ → Vertex} (hg : Function.Injective g)
    (hadj : ∀ k, Planar.squareLattice.Adj (g k) (g (k + 1)))
    (hno : ∀ k j, j < p → orbitLoopEdge f ι j ≠ (g k, g (k + 1)) ∧
      orbitLoopEdge f ι j ≠ (g (k + 1), g k)) :
    orbitLoopWp f p (g 0) = 0 := by
  obtain ⟨M, hM⟩ := orbitLoop_bound f p
  obtain ⟨k, hk⟩ := orbitLoop_exists_far hg M
  rw [← orbitLoopWp_ray hstep hper hadj hno k]
  exact orbitLoopWp_eq_zero_of_far (orbitLoop_adj_of_step hstep) hper hM hk

/-- **No closed level loop** (cell form): a closed dual walk crossing each primal edge in only one
direction cannot have both ends of its first crossed edge joined to infinity by primal paths that
cross no edge of the walk. -/
theorem orbitLoop_false (hp : 0 < p) (hstep : ∀ j, f (j + 1) = f j + step (ι j))
    (hper : f p = f 0)
    (hopp : ∀ j, j < p → orbitLoopEdge f ι j ≠ (orbitLoopEdge f ι 0).swap)
    {gh gl : ℕ → Vertex} (hgh0 : gh 0 = (orbitLoopEdge f ι 0).1)
    (hgl0 : gl 0 = (orbitLoopEdge f ι 0).2) (hghi : Function.Injective gh)
    (hgli : Function.Injective gl) (hghadj : ∀ k, Planar.squareLattice.Adj (gh k) (gh (k + 1)))
    (hgladj : ∀ k, Planar.squareLattice.Adj (gl k) (gl (k + 1)))
    (hnoh : ∀ k j, j < p → orbitLoopEdge f ι j ≠ (gh k, gh (k + 1)) ∧
      orbitLoopEdge f ι j ≠ (gh (k + 1), gh k))
    (hnol : ∀ k j, j < p → orbitLoopEdge f ι j ≠ (gl k, gl (k + 1)) ∧
      orbitLoopEdge f ι j ≠ (gl (k + 1), gl k)) : False := by
  have h1 := orbitLoopWp_ray_eq_zero hstep hper hghi hghadj hnoh
  have h2 := orbitLoopWp_ray_eq_zero hstep hper hgli hgladj hnol
  rw [hgh0] at h1
  rw [hgl0] at h2
  have hadj : Planar.squareLattice.Adj (orbitLoopEdge f ι 0).1 (orbitLoopEdge f ι 0).2 :=
    Separation.adj_corner (f 0) (ι 0)
  have hsub := orbitLoop_sub_of_adj hstep hper hadj
  rw [h1, h2, sub_self] at hsub
  -- the count of the first crossed edge is at most `-1`
  have hcount : orbitLoopCount f ι p (orbitLoopEdge f ι 0).1 (orbitLoopEdge f ι 0).2 ≤ -1 := by
    unfold orbitLoopCount
    have hz : ∀ j ∈ Finset.range p, (if orbitLoopEdge f ι j = ((orbitLoopEdge f ι 0).2,
        (orbitLoopEdge f ι 0).1) then (1 : ℤ) else 0) = 0 := fun j hj => by
      exact ite_eq_right (hopp j (Finset.mem_range.1 hj))
    rw [Finset.sum_sub_distrib, Finset.sum_eq_zero hz, zero_sub, neg_le_neg_iff]
    have := Finset.single_le_sum (f := fun j => if orbitLoopEdge f ι j = ((orbitLoopEdge f ι 0).1,
        (orbitLoopEdge f ι 0).2) then (1 : ℤ) else 0) (fun j _ => by split_ifs <;> norm_num)
      (Finset.mem_range.2 hp)
    simpa using this
  omega

end Loop

section Rays

variable {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData}
  {G : ContourField} {Ω : Set Config}

theorem orbitLine_leftRay_mem_rays (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξω : ξ.ω ∈ Ω) (hξt : ξ.t ∈ D.goodTimes ξ.ω) (n : ℤ) :
    leftRay D G ξ n ∈ rays ξ.ω (xMinus D ξ n) := by
  obtain ⟨-, ⟨hup, -⟩⟩ := tLower_tUpper_mem_nodes_route hΩ hξω hξt
  exact (mem_gapRays.1 (hΩ.graph_tight ξ.ω hξω _ hup (xMinus D ξ n)).2).1

theorem orbitLine_rightRay_mem_rays (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξω : ξ.ω ∈ Ω) (hξt : ξ.t ∈ D.goodTimes ξ.ω) (n : ℤ) :
    rightRay D G ξ n ∈ rays ξ.ω (xPlus D ξ n) := by
  obtain ⟨⟨hlow, -⟩, -⟩ := tLower_tUpper_mem_nodes_route hΩ hξω hξt
  exact (mem_gapRays.1 (hΩ.graph_tight ξ.ω hξω _ hlow (xPlus D ξ n)).2).1

theorem orbitLine_leftRay_isRay (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξω : ξ.ω ∈ Ω) (hξt : ξ.t ∈ D.goodTimes ξ.ω) (n : ℤ) :
    Planar.IsRay Planar.squareLattice (leftRay D G ξ n) :=
  Glue.isRay_planar (hΩ.metric ξ.ω hξω).1 (orbitLine_leftRay_mem_rays hΩ hξω hξt n).2

theorem orbitLine_rightRay_isRay (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξω : ξ.ω ∈ Ω) (hξt : ξ.t ∈ D.goodTimes ξ.ω) (n : ℤ) :
    Planar.IsRay Planar.squareLattice (rightRay D G ξ n) :=
  Glue.isRay_planar (hΩ.metric ξ.ω hξω).1 (orbitLine_rightRay_mem_rays hΩ hξω hξt n).2

end Rays

section Orbit

variable {L : Config → ℝ} {B : Config → ℝ → Cocycle}

theorem orbitLine_orb_add (ξ : CrossingState L B) (a b : ℤ) :
    orb (orb ξ a) b = orb ξ (a + b) := by
  unfold orb
  rw [add_comm a b, zpow_add]
  rfl

/-- Along the orbit the crossed edge goes from the high side to the low side of the level. -/
theorem orbitLine_crossedEdge_profile (ζ : CrossingState L B) (n : ℤ) :
    ζ.s < Profile B ζ.ω ζ.t (crossedEdge (orb ζ n)).1 ∧
      Profile B ζ.ω ζ.t (crossedEdge (orb ζ n)).2 < ζ.s := by
  have h := (orb ζ n).outgoing
  obtain ⟨hω, ht, hs⟩ := orb_env ζ n
  unfold IsOutgoing at h
  rw [hω, ht, hs] at h
  exact h

/-- A crossing state whose crossed edge has both ends joined to infinity by simple primal rays, in
the high and in the low phase, has no positive period. -/
theorem orbitLine_orb_ne_self (ζ : CrossingState L B) {gh gl : ℕ → Vertex}
    (hgh0 : gh 0 = (crossedEdge ζ).1) (hgl0 : gl 0 = (crossedEdge ζ).2)
    (hghi : Function.Injective gh) (hgli : Function.Injective gl)
    (hghadj : ∀ k, Planar.squareLattice.Adj (gh k) (gh (k + 1)))
    (hgladj : ∀ k, Planar.squareLattice.Adj (gl k) (gl (k + 1)))
    (hghp : ∀ k, ζ.s < Profile B ζ.ω ζ.t (gh k)) (hglp : ∀ k, Profile B ζ.ω ζ.t (gl k) < ζ.s)
    {d : ℕ} (hd : 0 < d) : orb ζ d ≠ ζ := by
  intro hper
  let f : ℕ → Vertex := fun j => orbCell ζ j
  let ι : ℕ → Fin 4 := fun j => orbDir ζ j
  have hstep : ∀ j, f (j + 1) = f j + step (ι j) := fun j => by
    have := orbCell_succ ζ j
    simpa [f, ι] using this
  have hperf : f d = f 0 := by
    show orbCell ζ d = orbCell ζ 0
    unfold orbCell
    rw [hper, orb_zero]
  have hedge : ∀ j : ℕ, orbitLoopEdge f ι j = crossedEdge (orb ζ j) := fun j => rfl
  refine orbitLoop_false (f := f) (ι := ι) (p := d) hd hstep hperf ?_ (gh := gh) (gl := gl) ?_ ?_
    hghi hgli hghadj hgladj ?_ ?_
  · intro j _
    rw [hedge, hedge]
    exact orb_no_opposite ζ j 0
  · rw [hedge]; simpa [orb_zero] using hgh0
  · rw [hedge]; simpa [orb_zero] using hgl0
  · intro k j _
    rw [hedge]
    obtain ⟨h1, h2⟩ := orbitLine_crossedEdge_profile ζ j
    constructor
    · intro h
      have := congrArg Prod.snd h
      simp only at this
      rw [this] at h2
      linarith [hghp (k + 1)]
    · intro h
      have := congrArg Prod.snd h
      simp only at this
      rw [this] at h2
      linarith [hghp k]
  · intro k j _
    rw [hedge]
    obtain ⟨h1, h2⟩ := orbitLine_crossedEdge_profile ζ j
    constructor
    · intro h
      have := congrArg Prod.fst h
      simp only at this
      rw [this] at h1
      linarith [hglp k]
    · intro h
      have := congrArg Prod.fst h
      simp only at this
      rw [this] at h1
      linarith [hglp (k + 1)]

end Orbit

section Main

variable {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData}
  {G : ContourField} {Ω : Set Config}

theorem orbitLine_crossingPerm_eq_inv (D : VarData) : crossingPerm D = (succEquiv D.L D.b)⁻¹ := by
  ext ξ
  rw [Equiv.Perm.inv_def, eq_comm, Equiv.symm_apply_eq]
  exact (crossingSuccessor_crossingPredecessor ξ).symm

/-- The crossings of the level curve are the orbit of the successor, run backwards. -/
theorem orbitLine_crossAt_eq_orb (ξ : CrossState D) (n : ℤ) : crossAt D ξ n = orb ξ (-n) := by
  unfold crossAt orb
  rw [orbitLine_crossingPerm_eq_inv, inv_zpow, ← zpow_neg]

theorem orbitLine_corner_pair_injective {q q' : Vertex} {i i' : Fin 4}
    (h1 : corner q i = corner q' i') (h2 : corner q (i + 1) = corner q' (i' + 1)) :
    q = q' ∧ i = i' := by
  obtain ⟨q1, q2⟩ := q
  obtain ⟨q1', q2'⟩ := q'
  fin_cases i <;> fin_cases i' <;> simp [corner] at h1 h2 ⊢ <;> omega

/-- The phase confinement of the graph rays at a state (the conclusion of `sideRay_phase_route`,
for the time and environment of `ξ`). -/
def OrbitLinePhase (D : VarData) (G : ContourField) (ξ : CrossState D) : Prop :=
  ∀ (s : ℝ) (x : Vertex),
    (s < Profile D.b ξ.ω ξ.t x → ∀ k : ℕ, s < Profile D.b ξ.ω ξ.t
        (fieldRay G ξ.ω (D.tUpper ξ.ω ξ.t (Ioo_subset_Icc_self ξ.time_window)) x k)) ∧
      (Profile D.b ξ.ω ξ.t x < s → ∀ k : ℕ, Profile D.b ξ.ω ξ.t
        (fieldRay G ξ.ω (D.tLower ξ.ω ξ.t (Ioo_subset_Icc_self ξ.time_window)) x k) < s)

theorem orbitLine_leftRay_profile {ξ : CrossState D} (hphase : OrbitLinePhase D G ξ) (n : ℤ)
    (k : ℕ) : ξ.s < Profile D.b ξ.ω ξ.t (leftRay D G ξ n k) :=
  (hphase ξ.s (xMinus D ξ n)).1 (profile_xPlus_lt_lt_xMinus ξ n).2 k

theorem orbitLine_rightRay_profile {ξ : CrossState D} (hphase : OrbitLinePhase D G ξ) (n : ℤ)
    (k : ℕ) : Profile D.b ξ.ω ξ.t (rightRay D G ξ n k) < ξ.s :=
  (hphase ξ.s (xPlus D ξ n)).2 (profile_xPlus_lt_lt_xMinus ξ n).1 k

/-- Injectivity of the crossing sequence, with the phase confinement (`sideRay_phase_route`) as an explicit hypothesis. -/
theorem orbitLine_injective_crossAt (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξω : ξ.ω ∈ Ω) (hξt : ξ.t ∈ D.goodTimes ξ.ω) (hphase : OrbitLinePhase D G ξ) :
    Function.Injective (crossAt D ξ) ∧
      ∀ m n : ℤ, (xMinus D ξ m, xPlus D ξ m) = (xMinus D ξ n, xPlus D ξ n) → m = n := by
  have key : ∀ m n : ℤ, m < n → crossAt D ξ m ≠ crossAt D ξ n := by
    intro m n hmn heq
    have hper : orb (crossAt D ξ n) (((n - m).toNat : ℕ) : ℤ) = crossAt D ξ n := by
      rw [Int.toNat_of_nonneg (by omega)]
      calc orb (crossAt D ξ n) (n - m) = orb (orb ξ (-n)) (n - m) := by
            rw [orbitLine_crossAt_eq_orb]
        _ = orb ξ (-m) := by rw [orbitLine_orb_add]; congr 1; ring
        _ = crossAt D ξ m := (orbitLine_crossAt_eq_orb ξ m).symm
        _ = crossAt D ξ n := heq
    refine orbitLine_orb_ne_self (crossAt D ξ n) (gh := leftRay D G ξ n) (gl := rightRay D G ξ n)
      rfl rfl (orbitLine_leftRay_isRay hΩ hξω hξt n).injective
      (orbitLine_rightRay_isRay hΩ hξω hξt n).injective (orbitLine_leftRay_isRay hΩ hξω hξt n).adj
      (orbitLine_rightRay_isRay hΩ hξω hξt n).adj ?_ ?_ (d := (n - m).toNat) (by omega) hper
    · intro k
      rw [crossAt_s, crossAt_ω, crossAt_t]
      exact orbitLine_leftRay_profile hphase n k
    · intro k
      rw [crossAt_s, crossAt_ω, crossAt_t]
      exact orbitLine_rightRay_profile hphase n k
  have hinj : Function.Injective (crossAt D ξ) := by
    intro m n h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact key m n h1 h
    · exact key n m h1 h.symm
  refine ⟨hinj, fun m n h => hinj ?_⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain ⟨hq, hi⟩ := orbitLine_corner_pair_injective h1 h2
  exact CrossingState.ext (by rw [crossAt_ω, crossAt_ω]) (by rw [crossAt_t, crossAt_t])
    (by rw [crossAt_s, crossAt_s]) hq hi

/-- The left rays lie in `{a_t > s}` and the right rays in `{a_t < s}`, so they are disjoint. -/
theorem orbitLine_disjoint_of_phase {ξ : CrossState D} (hphase : OrbitLinePhase D G ξ) (m n : ℤ) :
    Disjoint (Set.range (leftRay D G ξ m)) (Set.range (rightRay D G ξ n)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  have h1 := orbitLine_leftRay_profile hphase m i
  have h2 := orbitLine_rightRay_profile hphase n j
  rw [hj] at h2
  linarith

/-- Disjointness of the side rays and properness of the pocket line, with the phase confinement (`sideRay_phase_route`) as an explicit hypothesis. -/
theorem orbitLine_sideRay_disjoint_isLine
    (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D} (hξω : ξ.ω ∈ Ω)
    (hξt : ξ.t ∈ D.goodTimes ξ.ω) (hphase : OrbitLinePhase D G ξ) :
    (∀ m n : ℤ, Disjoint (Set.range (leftRay D G ξ m)) (Set.range (rightRay D G ξ n))) ∧
      (∀ m n : ℤ, ¬ Coalesce (leftRay D G ξ m) (rightRay D G ξ n)) ∧
      ∀ m : ℤ, Planar.IsLine Planar.squareLattice (pocketLine D G ξ m) ∧
        Tendsto (fun k : ℤ => ‖toPlane (pocketLine D G ξ m k)‖) (cocompact ℤ) atTop := by
  have hd := orbitLine_disjoint_of_phase hphase
  refine ⟨hd, fun m n hco => ?_, fun m => ?_⟩
  · obtain ⟨i, j, hij⟩ := hco
    exact Set.disjoint_left.1 (hd m n) ⟨i, rfl⟩ ⟨j, (hij 0).symm⟩
  · have hdisj : Disjoint (Set.range (rightRay D G ξ m)) (Set.range (leftRay D G ξ m)) :=
      (hd m m).symm
    have hne := rightRay_one_ne_leftRay_zero_of_disjoint D G ξ m hdisj
    have hadj : Planar.squareLattice.Adj (rightRay D G ξ m 0) (leftRay D G ξ m 0) :=
      (Separation.adj_corner (crossAt D ξ m).q (crossAt D ξ m).i).symm
    have hline := (pocketLineOfRays_facts (orbitLine_rightRay_isRay hΩ hξω hξt m)
      (orbitLine_leftRay_isRay hΩ hξω hξt m) hadj hdisj).1
    have hL : Planar.IsLine Planar.squareLattice (pocketLine D G ξ m) := by
      rw [pocketLine_eq_pocketLineOfRays_of_ne D G ξ m hne]
      exact ⟨fun n => hline.adj (n + 1), fun a b h => by have := hline.injective h; omega⟩
    refine ⟨hL, ?_⟩
    have h1 : Tendsto (pocketLine D G ξ m) (cocompact ℤ) cofinite := by
      rw [cocompact_eq_cofinite]
      exact hL.injective.tendsto_cofinite
    exact R418.tendsto_norm_toPlane_cofinite.comp h1

/-- The vertices of `Λ_m` are those of the two rays. -/
theorem orbitLine_range_pocketLine_subset (ξ : CrossState D) (m : ℤ) :
    Set.range (pocketLine D G ξ m) ⊆ Set.range (rightRay D G ξ m) ∪ Set.range (leftRay D G ξ m) := by
  rintro _ ⟨k, rfl⟩
  by_cases hk : 0 ≤ k
  · rw [pocketLine_nonneg D G ξ m hk]; exact Or.inr ⟨_, rfl⟩
  · rw [pocketLine_neg D G ξ m (not_le.1 hk)]; exact Or.inl ⟨_, rfl⟩

/-- The tail of a ray with a different end leaves `Λ_m`. -/
theorem orbitLine_eventually_notMem (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {ξ : CrossState D} (hξ : ξ ∈ crossSet D Ω) (m : ℤ) {c : Ray} (hc : c ∈ rays ξ.ω (c 0))
    (h₁ : ¬ Coalesce c (rightRay D G ξ m)) (h₂ : ¬ Coalesce c (leftRay D G ξ m)) :
    ∀ᶠ k : ℕ in atTop, c k ∉ Set.range (pocketLine D G ξ m) := by
  obtain ⟨-, hξω, hξt⟩ := hξ
  have hmet := hΩ.metric ξ.ω hξω
  have hR : rightRay D G ξ m ∈ rays ξ.ω (rightRay D G ξ m 0) :=
    orbitLine_rightRay_mem_rays hΩ hξω hξt m
  have hLf : leftRay D G ξ m ∈ rays ξ.ω (leftRay D G ξ m 0) :=
    orbitLine_leftRay_mem_rays hΩ hξω hξt m
  have hf1 := PartA.finite_range_inter_of_not_coalesce hmet hc hR h₁
  have hf2 := PartA.finite_range_inter_of_not_coalesce hmet hc hLf h₂
  have hfin : (Set.range c ∩ Set.range (pocketLine D G ξ m)).Finite := by
    refine (hf1.union hf2).subset ?_
    rintro z ⟨hzc, hzp⟩
    rcases orbitLine_range_pocketLine_subset ξ m hzp with h | h
    · exact Or.inl ⟨hzc, h⟩
    · exact Or.inr ⟨hzc, h⟩
  have hcinj : Function.Injective c := (Glue.isRay_planar hmet.1 hc.2).injective
  have hpre : (c ⁻¹' (Set.range c ∩ Set.range (pocketLine D G ξ m))).Finite :=
    hfin.preimage hcinj.injOn
  rw [← Nat.cofinite_eq_atTop, Filter.eventually_cofinite]
  refine hpre.subset fun k hk => ?_
  exact ⟨⟨k, rfl⟩, not_not.1 hk⟩

end Main

/-- The crossing sequence is injective and the crossed lattice edges are pairwise distinct. -/
theorem injective_crossAt_route {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData}
    {G : ContourField} {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξω : ξ.ω ∈ Ω) (hξt : ξ.t ∈ D.goodTimes ξ.ω) :
    Function.Injective (crossAt D ξ) ∧
      ∀ m n : ℤ, (xMinus D ξ m, xPlus D ξ m) = (xMinus D ξ n, xPlus D ξ n) → m = n :=
  orbitLine_injective_crossAt hΩ hξω hξt (sideRay_phase_route hΩ hξω hξt)

/-- The left and right rays are disjoint and never coalesce, and the pocket lines `Λ_m` are proper lattice
lines. -/
theorem sideRay_disjoint_pocketLine_isLine_route {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray}
    {D : VarData} {G : ContourField} {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {ξ : CrossState D} (hξω : ξ.ω ∈ Ω) (hξt : ξ.t ∈ D.goodTimes ξ.ω) :
    (∀ m n : ℤ, Disjoint (Set.range (leftRay D G ξ m)) (Set.range (rightRay D G ξ n))) ∧
      (∀ m n : ℤ, ¬ Coalesce (leftRay D G ξ m) (rightRay D G ξ n)) ∧
      ∀ m : ℤ, Planar.IsLine Planar.squareLattice (pocketLine D G ξ m) ∧
        Tendsto (fun k : ℤ => ‖toPlane (pocketLine D G ξ m k)‖) (cocompact ℤ) atTop :=
  orbitLine_sideRay_disjoint_isLine hΩ hξω hξt (sideRay_phase_route hΩ hξω hξt)

/-- A geodesic ray that coalesces with neither
`g_m^+` nor `g_m^-` meets `Λ_m` only finitely often. -/
theorem eventually_notMem_pocketLine_route {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray}
    {D : VarData} {G : ContourField} {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {ξ : CrossState D} (hξ : ξ ∈ crossSet D Ω) (m : ℤ) {c : Ray} (hc : c ∈ rays ξ.ω (c 0))
    (h₁ : ¬ Coalesce c (rightRay D G ξ m)) (h₂ : ¬ Coalesce c (leftRay D G ξ m)) :
    ∀ᶠ k : ℕ in atTop, c k ∉ Set.range (pocketLine D G ξ m) :=
  orbitLine_eventually_notMem hΩ hξ m hc h₁ h₂

end AhlbergHoffman.A2.PartE
