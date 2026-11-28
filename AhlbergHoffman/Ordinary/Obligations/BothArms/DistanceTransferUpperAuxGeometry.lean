/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.ToPlane
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-!
# Passage times agree for walks confined to the upper half-plane

A geodesic of `ω` all of whose vertices lie in `{y₂ ≥ 0}` only uses edges with both endpoints there, where
a second configuration `ω'` agrees with `ω`; so it costs the same in `ω'` and bounds `T_{ω'}` by `T_ω`.
The confinement hypothesis (8.0) at `x₂ ≥ ε |x|` keeps every vertex of a geodesic from `x` in the upper
half-plane.
-/

@[expose] public section

namespace AhlbergHoffman.Ordinary.DistanceTransferUpperAux

open AhlbergHoffman

/-- A coordinate of a lattice site is at most its Euclidean norm. -/
theorem snd_le_norm_toPlane (z : ℤ × ℤ) : |(z.2 : ℝ)| ≤ ‖toPlane z‖ := by
  simpa [toPlane] using PiLp.norm_apply_le (toPlane z) 1

/-- Vertices of a confined walk from `x` with `x₂ ≥ ε |x|`: those below the start are within `ε |x| / 2` of
it, so they have `y₂ ≥ ε |x| / 2 ≥ 0`; the others have `y₂ > x₂ ≥ 0`. -/
theorem nonneg_snd_of_confined {x w : ℤ × ℤ} {ε : ℝ} (hx : ε * ‖toPlane x‖ ≤ (x.2 : ℝ))
    (hε : 0 < ε) (hw : w.2 ≤ x.2 → ‖toPlane (w - x)‖ ≤ ε / 2 * ‖toPlane x‖) : 0 ≤ w.2 := by
  have hx0 : 0 ≤ (x.2 : ℝ) := (mul_nonneg hε.le (norm_nonneg _)).trans hx
  by_cases hwx : w.2 ≤ x.2
  · have h1 := (snd_le_norm_toPlane (w - x)).trans (hw hwx)
    have h2 : |(w.2 : ℝ) - x.2| ≤ ε / 2 * ‖toPlane x‖ := by simpa using h1
    have h3 := (abs_le.1 h2).1
    have h4 : 0 ≤ ε / 2 * ‖toPlane x‖ := by positivity
    have : (0 : ℝ) ≤ w.2 := by nlinarith
    exact_mod_cast this
  · exact le_trans (by exact_mod_cast hx0) (le_of_lt (not_le.1 hwx))

/-- A walk with all vertices in `{y₂ ≥ 0}` costs the same in two configurations that agree there. -/
theorem walkCost_eq_of_support_nonneg {ω ω' : Config}
    (hagree : ∀ e : Edge, (∀ v ∈ (e : Sym2 (ℤ × ℤ)), 0 ≤ v.2) → ω' e = ω e) {x z : ℤ × ℤ}
    (p : grid.Walk x z) (hp : ∀ w ∈ p.support, 0 ≤ w.2) : walkCost ω' p = walkCost ω p := by
  unfold walkCost
  congr 1
  refine List.map_congr_left fun d hd => hagree _ fun v hv => ?_
  have hv' : v = d.fst ∨ v = d.snd := by
    simpa [SimpleGraph.Dart.edge, Sym2.mem_iff] using hv
  rcases hv' with rfl | rfl
  · exact hp _ (p.dart_fst_mem_support_of_mem_darts hd)
  · exact hp _ (p.dart_snd_mem_support_of_mem_darts hd)

/-- A geodesic of `ω` inside `{y₂ ≥ 0}` shows `T_{ω'} ≤ T_ω`. -/
theorem passageTime_le_of_geodesic_support_nonneg {ω ω' : Config}
    (hagree : ∀ e : Edge, (∀ v ∈ (e : Sym2 (ℤ × ℤ)), 0 ≤ v.2) → ω' e = ω e) {x z : ℤ × ℤ}
    (p : grid.Walk x z) (hgeo : IsGeodesic ω p) (hp : ∀ w ∈ p.support, 0 ≤ w.2) :
    passageTime ω' x z ≤ passageTime ω x z :=
  calc passageTime ω' x z ≤ walkCost ω' p := ciInf_le (OrderBot.bddBelow _) p
    _ = walkCost ω p := walkCost_eq_of_support_nonneg hagree p hp
    _ = passageTime ω x z := hgeo

end AhlbergHoffman.Ordinary.DistanceTransferUpperAux
