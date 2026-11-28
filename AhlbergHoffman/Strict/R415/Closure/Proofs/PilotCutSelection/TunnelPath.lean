/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection.TunnelPolygon
public import AhlbergHoffman.Strict.R415.Recipes.Access.TunnelClass
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks.Lift
import Mathlib.Tactic

/-! # A lattice piece as a tunnel path

The piece of a lattice walk between two of its visits, lifted to the metric graph, is a tunnel
path between two roads through its endpoints, provided its vertices lie in a convex set
(`pieceTunnel`). Its center-label cost is the raw cost of the piece plus the two signed arm costs
and the two center gauges (`centerLabelCost_pieceTunnel`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection

open Integrator Recipes Recipes.Access Recipes.Extraction
open AhlbergHoffman.Strict.MetricGraph Recipes.Integrator.PieceLinks Recipes.Integrator.LinkCoding

/-- Every point of the lifted piece is a visited vertex of the piece. -/
theorem piece_support_mem {D : Set Plane} {u v : ℤ × ℤ} (γ : grid.Walk u v) {va vb : ℕ}
    (hab : va ≤ vb) (hvb : vb ≤ γ.length)
    (hD : ∀ k, va ≤ k → k ≤ vb → toPlane (γ.getVert k) ∈ D) :
    ∀ a ∈ (Geometry.walkPiece γ hab).support.map toPlane, a ∈ D := by
  intro a ha
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
  obtain ⟨i, rfl, hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hw
  rw [Geometry.walkPiece_length γ hab hvb] at hi
  rw [walkPiece_getVert γ hab i hi]
  exact hD _ (by omega) (by omega)

/-- **The lifted piece as a tunnel path.** -/
def pieceTunnel (Rm Rp : ParametrizedWalk) {a b c d : ℝ} {D : Set Plane} {u v : ℤ × ℤ}
    (γ : grid.Walk u v) {va vb : ℕ} (hab : va ≤ vb) (hvb : vb ≤ γ.length) (km kp : ℤ)
    (hm : Rm.1.1 km = γ.getVert va) (hp : Rp.1.1 kp = γ.getVert vb)
    (hwm : Rm.1.2 (km : ℝ) ∈ Icc a b) (hwp : Rp.1.2 (kp : ℝ) ∈ Icc c d)
    (hD : ∀ k, va ≤ k → k ≤ vb → toPlane (γ.getVert k) ∈ D)
    (hconv : ∀ x y, x ∈ D → y ∈ D → ∀ θ, Links.segmentPoint (x, y) θ ∈ D) :
    TunnelPath Rm Rp a b c d D where
  leftOccurrence := km
  rightOccurrence := kp
  left_mem := hwm
  right_mem := hwp
  path := copyPath (liftWalk (Geometry.walkPiece γ hab))
    ((Roads.walkPointGraph_int Rm km).trans (congrArg vertex hm)).symm
    ((Roads.walkPointGraph_int Rp kp).trans (congrArg vertex hp)).symm
  left_in := by
    rw [Roads.walkPoint_int, hm]
    exact hD va le_rfl hab
  right_in := by
    rw [Roads.walkPoint_int, hp]
    exact hD vb hab le_rfl
  contained := by
    intro i θ
    have hs := segment_endpoints_mem_pointSupport (copyPath (liftWalk (Geometry.walkPiece γ hab))
      ((Roads.walkPointGraph_int Rm km).trans (congrArg vertex hm)).symm
      ((Roads.walkPointGraph_int Rp kp).trans (congrArg vertex hp)).symm) i
    rw [copyPath_pointSupport, pointSupport_liftWalk] at hs
    exact hconv _ _ (piece_support_mem γ hab hvb hD _ hs.1) (piece_support_mem γ hab hvb hD _ hs.2) θ

/-- **The center-label cost of the lifted piece.** -/
theorem centerLabelCost_pieceTunnel (h : Plane →L[ℝ] ℝ) (env : Config)
    (Rm Rp : ParametrizedWalk) (gm gp u₀ v₀ : ℝ) {a b c d : ℝ} {D : Set Plane} {u v : ℤ × ℤ}
    (γ : grid.Walk u v) {va vb : ℕ} (hab : va ≤ vb) (hvb : vb ≤ γ.length) (km kp : ℤ)
    (hm : Rm.1.1 km = γ.getVert va) (hp : Rp.1.1 kp = γ.getVert vb)
    (hwm : Rm.1.2 (km : ℝ) ∈ Icc a b) (hwp : Rp.1.2 (kp : ℝ) ∈ Icc c d)
    (hD : ∀ k, va ≤ k → k ≤ vb → toPlane (γ.getVert k) ∈ D)
    (hconv : ∀ x y, x ∈ D → y ∈ D → ∀ θ, Links.segmentPoint (x, y) θ ∈ D) :
    centerLabelCost h env Rm Rp gm gp u₀ v₀
        (pieceTunnel Rm Rp γ hab hvb km kp hm hp hwm hwp hD hconv) =
      P2.rawOccurrenceCost h env Rm u₀ km + rawCost env h γ va vb +
        P2.rawOccurrenceCost h env Rp kp v₀ + gm - gp := by
  unfold centerLabelCost pieceTunnel
  simp only
  rw [copyPath_cost, walkCost_liftWalk, Roads.walkPoint_int, Roads.walkPoint_int, hm, hp]
  unfold rawCost
  rw [Geometry.walkPiece_cost]

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection
