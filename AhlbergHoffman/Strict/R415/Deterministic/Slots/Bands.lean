/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Deterministic.Slots.Carrier
public import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Tactic.Linarith

/-! # Retained primary, spare and transition bands

The bands are `𝒯_p = {|z| ≤ 3s}`, the spare tube around `z = 10s`, and
`𝒯_t = {-3s ≤ z ≤ 13s}`. Every edge of a link, of a forward wall arm and of a baseline
lies in its band.

An edge is retained by a band when its midpoint, in scaled coordinates, lies in
the band; this is a fixed orientation-independent convention. All bounds are
proved on every closed edge of the actual walk before the midpoint is assigned,
so they hold without any minimizing selector or numerical cap. None of these
statements involves a measure.
-/

@[expose] public noncomputable section

open Set

namespace AhlbergHoffman.Strict.R415.Deterministic.Slots

/-- The transverse coordinate `z = y - s x / a₀`. -/
def transverseCoordinate (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (a₀ s : ℝ) (x : Plane) : ℝ :=
  frame x 1 - s / a₀ * frame x 0

/-- Edges whose scaled midpoint has coordinate `z` in `[lo, hi]`. -/
def retainedBand (z : Plane → ℝ) (n lo hi : ℝ) : Set Edge :=
  {e | lo ≤ z ((1 / n) • edgeMidpoint e) ∧ z ((1 / n) • edgeMidpoint e) ≤ hi}

def primaryBand (z : Plane → ℝ) (n s : ℝ) : Set Edge := retainedBand z n (-3 * s) (3 * s)

def spareBand (z : Plane → ℝ) (n s r : ℝ) : Set Edge := retainedBand z n (10 * s - r) (10 * s + r)

def transitionBand (z : Plane → ℝ) (n s : ℝ) : Set Edge := retainedBand z n (-3 * s) (13 * s)

/-! ### Finite walks -/

/-- Bounds on every closed edge of a finite walk retain all of its edges. -/
theorem walk_edges_retainedBand {x y : ℤ × ℤ} (p : grid.Walk x y)
    (z : Plane → ℝ) (n lo hi : ℝ)
    (hp : ∀ (k : Fin p.length) (θ : unitInterval),
      lo ≤ z ((1 / n) • finiteWalkPoint p k θ) ∧
        z ((1 / n) • finiteWalkPoint p k θ) ≤ hi) :
    ∀ d ∈ p.darts, (⟨d.edge, d.edge_mem⟩ : Edge) ∈ retainedBand z n lo hi := by
  intro d hd
  obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.mp hd
  have hi : i < p.length := by simpa only [SimpleGraph.Walk.length_darts] using hi'
  rw [SimpleGraph.Walk.darts_getElem_eq_getVert i hi']
  have he : edgeMidpoint
      ⟨s(p.getVert i, p.getVert (i + 1)), p.adj_getVert_succ hi⟩ =
      finiteWalkPoint p ⟨i, hi⟩ (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) := by
    rw [edgeMidpoint_mk]
    dsimp only [finiteWalkPoint]
    module
  change lo ≤ z ((1 / n) • edgeMidpoint
      ⟨s(p.getVert i, p.getVert (i + 1)), p.adj_getVert_succ hi⟩) ∧
    z ((1 / n) • edgeMidpoint
      ⟨s(p.getVert i, p.getVert (i + 1)), p.adj_getVert_succ hi⟩) ≤ _
  rw [he]
  exact hp ⟨i, hi⟩ _

/-! ### Forward wall portions -/

/-- Wall tracking in vertical-wall coordinates controls the transverse coordinate,
with the shear factor `1 + |s|`. -/
theorem vertical_tracking_transverse (R : ParametrizedWalk)
    (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (n s column offset ρ : ℝ)
    (hR : ∀ u, |frame ((1 / n) • walkPoint R u) 0 - column| ≤ ρ ∧
      |frame ((1 / n) • walkPoint R u) 1 - (offset + R.1.2 u)| ≤ ρ) (u : ℝ) :
    |transverseCoordinate frame 1 s ((1 / n) • walkPoint R u) -
      (offset + R.1.2 u - s * column)| ≤ (1 + |s|) * ρ := by
  have hx := (hR u).1
  have hy := (hR u).2
  have hm := mul_le_mul_of_nonneg_left hx (abs_nonneg s)
  have ht := abs_sub (frame ((1 / n) • walkPoint R u) 1 - (offset + R.1.2 u))
    (s * (frame ((1 / n) • walkPoint R u) 0 - column))
  rw [abs_mul] at ht
  have he : transverseCoordinate frame 1 s ((1 / n) • walkPoint R u) -
      (offset + R.1.2 u - s * column) =
      (frame ((1 / n) • walkPoint R u) 1 - (offset + R.1.2 u)) -
        s * (frame ((1 / n) • walkPoint R u) 0 - column) := by
    dsimp only [transverseCoordinate, div_one]
    ring
  rw [he]
  nlinarith only [ht, hy, hm]

/-! ### Physical links -/

end AhlbergHoffman.Strict.R415.Deterministic.Slots
