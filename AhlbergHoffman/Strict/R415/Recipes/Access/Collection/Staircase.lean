/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Access.Collection.Route
import Mathlib.Tactic

/-! # Monotone routes on a grid of roads

A monotone lattice path on the corridor grid is an actual forward concatenation of roads.
The total ordinary-corridor length is `O(L+S)`, by telescoping the two positive coordinate
increments.

A `MeetGrid` is a family of `A`-roads and `B`-roads with a common vertex occurrence
`mA k l` on `A k` and `mB k l` on `B l` for every pair, in the forward order along each road.
The staircase from the grid point `(k, l)` to `(k', l')` (`k ≤ k'`, `l ≤ l'`) runs along `A k`
to its meeting with `B l'`, then along `B l'`. It is a route (`isRoute_staircase`), and its
corrected cost telescopes into the corrected costs of the unit segments between consecutive
meetings and one switch term at the turn (`corrected_staircase`). Concatenations of routes add
their corrected costs when the gauge values at the joints agree (`correctedRoute_append`).
-/

@[expose] public noncomputable section

open Set

namespace AhlbergHoffman.Strict.R415.Recipes.Access

/-- Corrected costs of concatenated routes add up when the joint gauge values agree. -/
theorem correctedRoute_append (h : Plane →L[ℝ] ℝ) (env : Config) (l₁ l₂ : List RoutePiece)
    (x y z : MetricGraphPoint) (gx gy gz : ℝ) :
    correctedRoute h env (l₁ ++ l₂) x z gx gz =
      correctedRoute h env l₁ x y gx gy + correctedRoute h env l₂ y z gy gz := by
  simp only [correctedRoute, routeCost_append]
  have hv : z.val - x.val = (y.val - x.val) + (z.val - y.val) := by abel
  rw [hv, map_add]
  ring

/-- Telescoping over `ℕ`-indexed integer intervals. -/
theorem sum_range_telescope_int (f : ℤ → ℝ) (l : ℤ) (N : ℕ) :
    ∑ j ∈ Finset.range N, (f (l + (j + 1 : ℕ)) - f (l + j)) = f (l + N) - f l := by
  have h := Finset.sum_range_sub (fun j : ℕ => f (l + j)) N
  simp only [Nat.cast_zero, add_zero] at h
  exact h

/-- A grid of roads with a common vertex occurrence for every pair, forward along each road. -/
structure MeetGrid where
  A : ℤ → ParametrizedWalk
  B : ℤ → ParametrizedWalk
  mA : ℤ → ℤ → ℤ
  mB : ℤ → ℤ → ℤ
  meet : ∀ k l, (A k).1.1 (mA k l) = (B l).1.1 (mB k l)
  orderA : ∀ k l, mA k l < mA k (l + 1)
  orderB : ∀ k l, mB k l < mB (k + 1) l

namespace MeetGrid

variable (G : MeetGrid)

/-- The grid point `(k, l)`: the meeting of `A k` and `B l`. -/
def point (k l : ℤ) : MetricGraphPoint := Roads.walkPointGraph (G.A k) (G.mA k l)

theorem point_eq_B (k l : ℤ) : G.point k l = Roads.walkPointGraph (G.B l) (G.mB k l) := by
  rw [point, Roads.walkPointGraph_int, Roads.walkPointGraph_int, G.meet]

theorem walkPoint_meet (k l : ℤ) :
    walkPoint (G.A k) (G.mA k l) = walkPoint (G.B l) (G.mB k l) := by
  rw [P1.walkPoint_int, P1.walkPoint_int, G.meet]

theorem mA_mono (k : ℤ) {l l' : ℤ} (h : l ≤ l') : G.mA k l ≤ G.mA k l' := by
  induction l', h using Int.leInduction with
  | base => exact le_rfl
  | succ m _ ih => exact ih.trans (G.orderA k m).le

theorem mB_mono (l : ℤ) {k k' : ℤ} (h : k ≤ k') : G.mB k l ≤ G.mB k' l := by
  induction k', h using Int.leInduction with
  | base => exact le_rfl
  | succ m _ ih => exact ih.trans (G.orderB m l).le

/-- The staircase from `(k, l)` to `(k', l')`: along `A k`, then along `B l'`. -/
def staircase (k l k' l' : ℤ) : List RoutePiece :=
  [.road (G.A k) (G.mA k l) (G.mA k l'), .road (G.B l') (G.mB k l') (G.mB k' l')]

theorem isRoute_staircase {k l k' l' : ℤ} (hk : k ≤ k') (hl : l ≤ l') :
    IsRoute (G.point k l) (G.staircase k l k' l') (G.point k' l') := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · show ((G.mA k l : ℤ) : ℝ) ≤ G.mA k l'
    exact_mod_cast G.mA_mono k hl
  · exact (G.point_eq_B k l').symm
  · show ((G.mB k l' : ℤ) : ℝ) ≤ G.mB k' l'
    exact_mod_cast G.mB_mono l' hk
  · exact (G.point_eq_B k' l').symm

variable (gA gB : ℤ → ℝ → ℝ)

/-- The corrected cost of the unit `A`-segment from the meeting with `B m` to that with
`B (m+1)`. -/
def segA (h : Plane →L[ℝ] ℝ) (env : Config) (k m : ℤ) : ℝ :=
  P2.rawOccurrenceCost h env (G.A k) (G.mA k m) (G.mA k (m + 1)) - gA k (G.mA k (m + 1)) +
    gA k (G.mA k m)

/-- The corrected cost of the unit `B`-segment from the meeting with `A m` to that with
`A (m+1)`. -/
def segB (h : Plane →L[ℝ] ℝ) (env : Config) (l m : ℤ) : ℝ :=
  P2.rawOccurrenceCost h env (G.B l) (G.mB m l) (G.mB (m + 1) l) - gB l (G.mB (m + 1) l) +
    gB l (G.mB m l)

/-- The switch from the `A`-gauge to the `B`-gauge at the meeting `(k, l)`. -/
def switch (k l : ℤ) : ℝ := gA k (G.mA k l) - gB l (G.mB k l)

/-- The `A` raw costs and gauges telescope over unit segments. -/
theorem sum_segA (h : Plane →L[ℝ] ℝ) (env : Config) (k l : ℤ) (N : ℕ) :
    ∑ j ∈ Finset.range N, G.segA gA h env k (l + j) =
      P2.rawOccurrenceCost h env (G.A k) (G.mA k l) (G.mA k (l + N)) - gA k (G.mA k (l + N)) +
        gA k (G.mA k l) := by
  have hr := sum_range_telescope_int
    (fun m => P2.signedOccurrencePrimitive h env (G.A k) (G.mA k m) - gA k (G.mA k m)) l N
  have heq : ∀ j : ℕ, G.segA gA h env k (l + j) =
      (P2.signedOccurrencePrimitive h env (G.A k) (G.mA k (l + (j + 1 : ℕ))) -
          gA k (G.mA k (l + (j + 1 : ℕ)))) -
        (P2.signedOccurrencePrimitive h env (G.A k) (G.mA k (l + j)) - gA k (G.mA k (l + j))) := by
    intro j
    simp only [segA, P2.rawOccurrenceCost, Nat.cast_add, Nat.cast_one, add_assoc]
    ring
  simp only [heq]
  rw [hr]
  simp only [P2.rawOccurrenceCost]
  ring

/-- The `B` raw costs and gauges telescope over unit segments. -/
theorem sum_segB (h : Plane →L[ℝ] ℝ) (env : Config) (l k : ℤ) (N : ℕ) :
    ∑ j ∈ Finset.range N, G.segB gB h env l (k + j) =
      P2.rawOccurrenceCost h env (G.B l) (G.mB k l) (G.mB (k + N) l) - gB l (G.mB (k + N) l) +
        gB l (G.mB k l) := by
  have hr := sum_range_telescope_int
    (fun m => P2.signedOccurrencePrimitive h env (G.B l) (G.mB m l) - gB l (G.mB m l)) k N
  have heq : ∀ j : ℕ, G.segB gB h env l (k + j) =
      (P2.signedOccurrencePrimitive h env (G.B l) (G.mB (k + (j + 1 : ℕ)) l) -
          gB l (G.mB (k + (j + 1 : ℕ)) l)) -
        (P2.signedOccurrencePrimitive h env (G.B l) (G.mB (k + j) l) - gB l (G.mB (k + j) l)) := by
    intro j
    simp only [segB, P2.rawOccurrenceCost, Nat.cast_add, Nat.cast_one, add_assoc]
    ring
  simp only [heq]
  rw [hr]
  simp only [P2.rawOccurrenceCost]
  ring

/-- **The corrected cost of a staircase** is the sum of its unit segments and its switch. -/
theorem corrected_staircase (h : Plane →L[ℝ] ℝ) (env : Config) {k l k' l' : ℤ} (hk : k ≤ k')
    (hl : l ≤ l') :
    correctedRoute h env (G.staircase k l k' l') (G.point k l) (G.point k' l')
        (gA k (G.mA k l)) (gB l' (G.mB k' l')) =
      ∑ j ∈ Finset.range (l' - l).toNat, G.segA gA h env k (l + j) + G.switch gA gB k l' +
        ∑ j ∈ Finset.range (k' - k).toNat, G.segB gB h env l' (k + j) := by
  have hl' : l + ((l' - l).toNat : ℤ) = l' := by omega
  have hk' : k + ((k' - k).toNat : ℤ) = k' := by omega
  rw [G.sum_segA gA h env k l, G.sum_segB gB h env l' k, hl', hk']
  have hA := P2.rawOccurrenceCost_eq h env (G.A k)
    (show ((G.mA k l : ℤ) : ℝ) ≤ G.mA k l' by exact_mod_cast G.mA_mono k hl)
  have hB := P2.rawOccurrenceCost_eq h env (G.B l')
    (show ((G.mB k l' : ℤ) : ℝ) ≤ G.mB k' l' by exact_mod_cast G.mB_mono l' hk)
  have hj := G.walkPoint_meet k l'
  have hend : (G.point k' l').val = walkPoint (G.B l') (G.mB k' l') := by
    rw [G.point_eq_B]
    rfl
  simp only [correctedRoute, staircase, routeCost, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, RoutePiece.cost, add_zero, switch, hend]
  have hv : walkPoint (G.B l') (G.mB k' l') - (G.point k l).val =
      (walkPoint (G.A k) (G.mA k l') - walkPoint (G.A k) (G.mA k l)) +
        (walkPoint (G.B l') (G.mB k' l') - walkPoint (G.B l') (G.mB k l')) := by
    rw [hj]
    simp only [point, Roads.walkPointGraph]
    abel
  rw [hv, map_add]
  linarith

end MeetGrid

end AhlbergHoffman.Strict.R415.Recipes.Access
