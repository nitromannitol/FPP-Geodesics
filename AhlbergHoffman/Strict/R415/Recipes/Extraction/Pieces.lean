/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Geometry.Halo
public import AhlbergHoffman.Strict.R415.Geometry.WalkPieces
public import AhlbergHoffman.Strict.R415.Geometry.Shared
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.PlaneNorm
import AhlbergHoffman.Infra.Shape.Cylinder

/-! # Raw piece costs of the long geodesic and the halo removal

The selected cuts are vertex visits `c 0 ≤ c 1 ≤ … ≤ c m` of the walk `γ`
(two lattice paths meet at vertices, so a selected cut can be taken at a vertex
visit). The raw cost of the piece `γ_i` between `c i` and `c (i+1)` is
`Q_i = τ(γ_i) - h(x_{i+1} - x_i)` in lattice units (`rawCost`).

* `rawCost_lower`: every piece with a metric lower bound has `Q_i ≥ -e`.
* `sum_rawCost_le`: for a geodesic, the terminal fragments cost at least `-e`
  each, so the pieces cost at most `Δ + 2e` where `T(0,z) ≤ h(z) + Δ`.

The halo removal uses these bounds. The halo set `R` of the bad pieces depends only on the bad
set, so it is fixed before any gauge datum, and `θ|R| ≤ 3|B|` (`Geometry.densityHalo_card_bound`).
Its removed cost is nonnegative (`Geometry.densityHalo_removed_cost_nonneg`), and the retained
cost `∑_{i∉R} (Q_i - g_{i+1} + g_i)` is at most `Δ + 2e + 2λn` for EVERY datum assignment `g`
within `λn` of the reference (`PilotRecords.halo_retained_cost_le`).
-/

@[expose] public noncomputable section

open Finset
open scoped NNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Extraction

/-- The raw `Q_n`-cost of the portion of `γ` between visits `i` and `j`, in
lattice units: prefix-cost difference minus the face functional of the
displacement. -/
def rawCost (ω : Config) (h : Plane →L[ℝ] ℝ) {u v : ℤ × ℤ} (γ : grid.Walk u v) (i j : ℕ) : ℝ :=
  (walkCost ω (γ.take j) : ℝ) - walkCost ω (γ.take i) -
    h (toPlane (γ.getVert j) - toPlane (γ.getVert i))

/-- A piece costs at least its passage time; with a metric lower bound and
`h ≤ μ`, its raw cost is at least `-e`. -/
theorem rawCost_lower {μ : PlaneNorm} (ω : Config) (h : Plane →L[ℝ] ℝ)
    (hh : ∀ x, h x ≤ μ.1 x) {u v : ℤ × ℤ} (γ : grid.Walk u v) {i j : ℕ} (hij : i ≤ j) {e : ℝ}
    (hmetric : μ.1 (toPlane (γ.getVert j) - toPlane (γ.getVert i)) - e ≤
      passageTime ω (γ.getVert i) (γ.getVert j)) :
    -e ≤ rawCost ω h γ i j := by
  have hp := Shape.passageTime_le_walkCost ω (Geometry.walkPiece γ hij)
  have hc := Geometry.walkPiece_cost ω γ hij
  have hp' : (passageTime ω (γ.getVert i) (γ.getVert j) : ℝ) ≤
      walkCost ω (Geometry.walkPiece γ hij) := NNReal.coe_le_coe.2 hp
  unfold rawCost
  linarith [hh (toPlane (γ.getVert j) - toPlane (γ.getVert i))]

/-- The raw costs of consecutive pieces telescope. -/
theorem sum_rawCost_eq (ω : Config) (h : Plane →L[ℝ] ℝ) {u v : ℤ × ℤ} (γ : grid.Walk u v)
    (c : ℕ → ℕ) (m : ℕ) :
    (∑ i ∈ range m, rawCost ω h γ (c i) (c (i + 1))) =
      (walkCost ω (γ.take (c m)) : ℝ) - walkCost ω (γ.take (c 0)) -
        h (toPlane (γ.getVert (c m)) - toPlane (γ.getVert (c 0))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    unfold rawCost
    simp only [map_sub]
    ring

/-- **The pieces of a geodesic cost at most `Δ + 2e`.** The
terminal fragments `0 → x_0` and `x_m → z` cost at least `-e` each. -/
theorem sum_rawCost_le {μ : PlaneNorm} (ω : Config) (h : Plane →L[ℝ] ℝ)
    (hh : ∀ x, h x ≤ μ.1 x) {z : ℤ × ℤ} (γ : grid.Walk 0 z)
    (hgeo : walkCost ω γ = passageTime ω 0 z) (c : ℕ → ℕ) (m : ℕ)
    (hcm : c m ≤ γ.length) {e Δ : ℝ}
    (htotal : (passageTime ω 0 z : ℝ) ≤ h (toPlane z) + Δ)
    (hfirst : μ.1 (toPlane (γ.getVert (c 0))) - e ≤ passageTime ω 0 (γ.getVert (c 0)))
    (hlast : μ.1 (toPlane z - toPlane (γ.getVert (c m))) - e ≤
      passageTime ω (γ.getVert (c m)) z) :
    (∑ i ∈ range m, rawCost ω h γ (c i) (c (i + 1))) ≤ Δ + 2 * e := by
  rw [sum_rawCost_eq]
  -- the initial fragment
  have h0 := Shape.passageTime_le_walkCost ω (Geometry.walkPiece γ (Nat.zero_le (c 0)))
  have hc0 := Geometry.walkPiece_cost ω γ (Nat.zero_le (c 0))
  rw [Geometry.walkCost_take_zero, NNReal.coe_zero, sub_zero] at hc0
  have h0' : (passageTime ω (γ.getVert 0) (γ.getVert (c 0)) : ℝ) ≤
      walkCost ω (γ.take (c 0)) := by
    rw [← hc0]; exact NNReal.coe_le_coe.2 h0
  rw [SimpleGraph.Walk.getVert_zero] at h0'
  -- the final fragment
  have h1 := Shape.passageTime_le_walkCost ω (Geometry.walkPiece γ hcm)
  have hc1 := Geometry.walkPiece_cost ω γ hcm
  rw [Geometry.walkCost_take_length] at hc1
  have h1' : (passageTime ω (γ.getVert (c m)) (γ.getVert γ.length) : ℝ) ≤
      walkCost ω γ - walkCost ω (γ.take (c m)) := by
    rw [← hc1]; exact NNReal.coe_le_coe.2 h1
  rw [SimpleGraph.Walk.getVert_length] at h1'
  have hg : (walkCost ω γ : ℝ) = passageTime ω 0 z := by rw [hgeo]
  have hz : h (toPlane z) = h (toPlane z - toPlane (γ.getVert (c m))) +
      h (toPlane (γ.getVert (c m)) - toPlane (γ.getVert (c 0))) +
      h (toPlane (γ.getVert (c 0))) := by
    rw [← map_add, ← map_add]; congr 1; abel
  linarith [hh (toPlane (γ.getVert (c 0))), hh (toPlane z - toPlane (γ.getVert (c m)))]

end AhlbergHoffman.Strict.R415.Recipes.Extraction
