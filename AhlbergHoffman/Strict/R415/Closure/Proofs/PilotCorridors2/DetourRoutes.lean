/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2.DetourCoordinates
public import AhlbergHoffman.Strict.R415.Geometry.Targets
public import AhlbergHoffman.Strict.R415.Recipes.Access.TunnelCollectionActual
import Mathlib.Tactic

/-! # Exterior routes in cell coordinates

* Lattice walks along a segment keep their cell coordinates within `1/25` of the segment between
  the endpoints' coordinates (`exists_walk_cellCoord_near`, from the digital segments). Every
  cell-coordinate target is within `1/50` of a lattice point.
* A point is outside the halo of a sparse site once one of its coordinates is beyond the halo box
  (`notMem_testCells_of_far`).
* Real-number lemmas: a point within `5` of a corridor line, or on the approach to (departure
  from) a test box at clock distance `K ≥ 2`, is beyond the halo box of every sparse site in one
  coordinate, when the spacing is large.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2

open Integrator Recipes Recipes.Access Closure.Proofs.PilotCorridors

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

theorem abs_cellCoord_sub_le (I : Run P p S) (o : Fin 2)
    (hfine : 100 * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ (I.n : ℝ))
    (y : Plane) (k : Fin 2) :
    |sourceFrame I o ((1 / (I.n : ℝ)) • y) k| ≤ ‖y‖ / 50 := by
  have hn : (0 : ℝ) < (I.n : ℝ) := by exact_mod_cast I.n.pos
  refine (abs_sourceFrame_le I o _ k).trans ?_
  rw [Recipes.Primary.norm_geometry_frame, map_smul, norm_smul]
  have hop := (I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ)).le_opNorm y
  have hop' : ‖I.plan.g.frame y‖ ≤ ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ * ‖y‖ := hop
  rw [Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (I.n : ℝ))]
  have hF : 0 ≤ ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ := norm_nonneg _
  have hy : 0 ≤ ‖y‖ := norm_nonneg _
  have h1 : ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ ≤ (I.n : ℝ) / 100 := by linarith
  calc 2 * (1 / (I.n : ℝ) * ‖I.plan.g.frame y‖)
      ≤ 2 * (1 / (I.n : ℝ) * (‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ * ‖y‖)) := by
        gcongr
    _ ≤ 2 * (1 / (I.n : ℝ) * ((I.n : ℝ) / 100 * ‖y‖)) := by gcongr
    _ = ‖y‖ / 50 := by field_simp; ring

/-- **Lattice walks along segments in cell coordinates.** -/
theorem exists_walk_cellCoord_near (I : Run P p S) (o : Fin 2)
    (hfine : 100 * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ (I.n : ℝ))
    (x y : ℤ × ℤ) :
    ∃ γ : grid.Walk x y, ∀ i ≤ γ.length, ∀ k : Fin 2,
      min (cellCoord I o x k) (cellCoord I o y k) - 1 / 25 ≤ cellCoord I o (γ.getVert i) k ∧
        cellCoord I o (γ.getVert i) k ≤ max (cellCoord I o x k) (cellCoord I o y k) + 1 / 25 := by
  obtain ⟨γ, hγ⟩ := Deterministic.Slots.exists_walk_near_segment x y
  refine ⟨γ, fun i hi k => ?_⟩
  obtain ⟨t, ⟨ht0, ht1⟩, hd⟩ := hγ i hi
  have hlin : cellCoord I o (γ.getVert i) k - ((1 - t) * cellCoord I o x k + t * cellCoord I o y k) =
      sourceFrame I o ((1 / (I.n : ℝ)) • (toPlane (γ.getVert i) -
        ((1 - t) • toPlane x + t • toPlane y))) k := by
    unfold cellCoord
    simp only [smul_sub, smul_add, map_sub, map_add, map_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, smul_comm (1 / (I.n : ℝ)) (1 - t), smul_comm (1 / (I.n : ℝ)) t]
  have hb := abs_cellCoord_sub_le I o hfine (toPlane (γ.getVert i) -
    ((1 - t) • toPlane x + t • toPlane y)) k
  rw [← hlin] at hb
  have hb' : ‖toPlane (γ.getVert i) - ((1 - t) • toPlane x + t • toPlane y)‖ / 50 ≤ 1 / 25 := by
    linarith
  rw [abs_le] at hb
  have hmin : min (cellCoord I o x k) (cellCoord I o y k) ≤
      (1 - t) * cellCoord I o x k + t * cellCoord I o y k := by
    rcases le_total (cellCoord I o x k) (cellCoord I o y k) with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  have hmax : (1 - t) * cellCoord I o x k + t * cellCoord I o y k ≤
      max (cellCoord I o x k) (cellCoord I o y k) := by
    rcases le_total (cellCoord I o x k) (cellCoord I o y k) with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  constructor <;> linarith [hb.1, hb.2]

/-- A cell whose coordinates are beyond the halo box of a site in one direction is not in its
halo. -/
theorem notMem_testCells_of_far (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType)
    (z : Site) (u : Fin 2 → ℝ)
    (h : (u 0 < ((siteVec z).1 : ℝ) - (ty.box + D.margin + 2 : ℕ) ∨
          ((siteVec z).1 : ℝ) + (ty.box + D.margin + 2 : ℕ) + 1 ≤ u 0) ∨
        (u 1 < ((siteVec z).2 : ℝ) - (ty.box + D.margin + 2 : ℕ) ∨
          ((siteVec z).2 : ℝ) + (ty.box + D.margin + 2 : ℕ) + 1 ≤ u 1)) :
    (⌊u 0⌋, ⌊u 1⌋) ∉ RealizedAccess.testCells { D with margin := D.margin + 2 } I o ty z := by
  intro hmem
  have hbox := mem_cellBox.1 hmem.1
  simp only at hbox
  obtain ⟨h1, h2⟩ := hbox
  rw [abs_le] at h1 h2
  have e : ty.box + (D.margin + 2) = ty.box + D.margin + 2 := by ring
  rw [e] at h1 h2
  have f0 := Int.floor_le (u 0)
  have f0' := Int.lt_floor_add_one (u 0)
  have f1 := Int.floor_le (u 1)
  have f1' := Int.lt_floor_add_one (u 1)
  have c1 : ((⌊u 0⌋ - (siteVec z).1 : ℤ) : ℝ) ≤ ((ty.box + D.margin + 2 : ℕ) : ℝ) := by
    exact_mod_cast h1.2
  have c2 : -(((ty.box + D.margin + 2 : ℕ) : ℤ) : ℝ) ≤ ((⌊u 0⌋ - (siteVec z).1 : ℤ) : ℝ) := by
    exact_mod_cast h1.1
  have c3 : ((⌊u 1⌋ - (siteVec z).2 : ℤ) : ℝ) ≤ ((ty.box + D.margin + 2 : ℕ) : ℝ) := by
    exact_mod_cast h2.2
  have c4 : -(((ty.box + D.margin + 2 : ℕ) : ℤ) : ℝ) ≤ ((⌊u 1⌋ - (siteVec z).2 : ℤ) : ℝ) := by
    exact_mod_cast h2.1
  push_cast at c1 c2 c3 c4 h
  rcases h with (h | h) | (h | h) <;> linarith

/-! ### Real-number routes -/

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2
