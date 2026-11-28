/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3.HFacePositions
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.AccessLocality
import Mathlib.Tactic

/-! # Exterior walks read only unobserved weights

The weight of an edge `s(u, v)` sits in the cell of the edge midpoint, whose cell coordinates are
the average of those of `u` and `v` (`cell_envCoord`), within `1/100` of `u`'s for adjacent
vertices (`hfine`). Its cell is then at most one step from `u`'s cell in each coordinate, so an
observed weight (cell in some site's halo `testCells D`) would put `u`'s cell into the enlarged
halo `testCells {D with margin := D.margin + 2}` (`mem_enlarged_of_near`): the h-band grows by
`2(a+b)` and the box by `2`. Exterior walks avoid every enlarged halo, so their costs agree on a
merged sample and on its unobserved part (`walkCost_merge_eq`), and so do the detour values
(`detour_merge_eq`), for every pair of samples.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3

open Integrator Recipes Recipes.Access Closure.Proofs.PilotCorridors Closure.Proofs.PilotCorridors2

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- Mesh points of the template's primary world are the source-frame coordinates. -/
theorem meshPoint_world_sourceFrame (I : Run P p S) (o : Fin 2) (x : Plane) :
    Gauges.meshPoint I (RealizedAccess.world o) x =
      (sourceFrame I o ((1 / (I.n : ℝ)) • x) 0, sourceFrame I o ((1 / (I.n : ℝ)) • x) 1) := by
  rw [meshPoint_world, sourceFrame_eq_oriented, orientedFrame_zero, orientedFrame_one]

/-- **The cell of an edge weight** is the floor of the average of its endpoints' cell
coordinates. -/
theorem cell_envCoord (I : Run P p S) (o : Fin 2) (T : Set Edge) (w : WorldKey) (e : Edge)
    {u v : ℤ × ℤ} (h : e.1 = s(u, v)) :
    RealizedAccess.cell I o (World.environmentCoordinate T w e) =
      (⌊(cellCoord I o u 0 + cellCoord I o v 0) / 2⌋,
        ⌊(cellCoord I o u 1 + cellCoord I o v 1) / 2⌋) := by
  have key : ∀ k : Fin 2, sourceFrame I o ((1 / (I.n : ℝ)) • Output.edgeMidpoint e) k =
      (cellCoord I o u k + cellCoord I o v k) / 2 := by
    intro k
    rw [PilotReplacement.edgeMidpoint_eq e h]
    unfold cellCoord
    simp only [smul_add, smul_smul, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  unfold RealizedAccess.cell Gauges.cell
  simp only [PilotAccess.location_envCoord, meshPoint_world_sourceFrame, key, Gauges.phaseFraction,
    Nat.cast_zero, zero_div, sub_zero]

/-- A cell near a halo cell lies in the enlarged halo. -/
theorem mem_enlarged_of_near (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType)
    (z : Site) {α β α' β' : ℝ} (hα : |α' - α| ≤ 1 / 100) (hβ : |β' - β| ≤ 1 / 100)
    (h : (⌊α'⌋, ⌊β'⌋) ∈ RealizedAccess.testCells D I o ty z) :
    (⌊α⌋, ⌊β⌋) ∈ RealizedAccess.testCells { D with margin := D.margin + 2 } I o ty z := by
  have ha := aH_pos I o
  have hb := bH_pos I o
  obtain ⟨hbox, hlo, hhi⟩ := h
  rw [mem_cellBox] at hbox
  obtain ⟨h1, h2⟩ := hbox
  rw [abs_le] at hα hβ h1 h2
  have fa := Int.floor_le α
  have fa' := Int.lt_floor_add_one α
  have fb := Int.floor_le β
  have fb' := Int.lt_floor_add_one β
  have ga := Int.floor_le α'
  have ga' := Int.lt_floor_add_one α'
  have gb := Int.floor_le β'
  have gb' := Int.lt_floor_add_one β'
  have d1 : ⌊α⌋ ≤ ⌊α'⌋ + 1 := by
    have : (⌊α⌋ : ℝ) < (⌊α'⌋ : ℝ) + 2 := by linarith
    have : ⌊α⌋ < ⌊α'⌋ + 2 := by exact_mod_cast this
    omega
  have d2 : ⌊α'⌋ ≤ ⌊α⌋ + 1 := by
    have : (⌊α'⌋ : ℝ) < (⌊α⌋ : ℝ) + 2 := by linarith
    have : ⌊α'⌋ < ⌊α⌋ + 2 := by exact_mod_cast this
    omega
  have d3 : ⌊β⌋ ≤ ⌊β'⌋ + 1 := by
    have : (⌊β⌋ : ℝ) < (⌊β'⌋ : ℝ) + 2 := by linarith
    have : ⌊β⌋ < ⌊β'⌋ + 2 := by exact_mod_cast this
    omega
  have d4 : ⌊β'⌋ ≤ ⌊β⌋ + 1 := by
    have : (⌊β'⌋ : ℝ) < (⌊β⌋ : ℝ) + 2 := by linarith
    have : ⌊β'⌋ < ⌊β⌋ + 2 := by exact_mod_cast this
    omega
  have r1 : (⌊α⌋ : ℝ) ≤ (⌊α'⌋ : ℝ) + 1 := by exact_mod_cast d1
  have r2 : (⌊α'⌋ : ℝ) ≤ (⌊α⌋ : ℝ) + 1 := by exact_mod_cast d2
  have r3 : (⌊β⌋ : ℝ) ≤ (⌊β'⌋ : ℝ) + 1 := by exact_mod_cast d3
  have r4 : (⌊β'⌋ : ℝ) ≤ (⌊β⌋ : ℝ) + 1 := by exact_mod_cast d4
  have hlo' : (ty.slabLow : ℝ) - ((D.margin : ℝ) + 2) * (aH I o + bH I o) ≤
      ((⌊α'⌋ - (siteVec z).1 : ℤ) : ℝ) * aH I o + ((⌊β'⌋ - (siteVec z).2 : ℤ) : ℝ) * bH I o := by
    have := hlo
    simp only [show I.f.h (Recipes.Output.outputDirection I.plan.g o) = aH I o from rfl,
      show I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o)) = bH I o from rfl,
      abs_of_pos ha, abs_of_pos hb] at this
    exact this
  have hhi' : ((⌊α'⌋ - (siteVec z).1 : ℤ) : ℝ) * aH I o +
      ((⌊β'⌋ - (siteVec z).2 : ℤ) : ℝ) * bH I o ≤
      (ty.slabHigh : ℝ) + ((D.margin : ℝ) + 2) * (aH I o + bH I o) := by
    have := hhi
    simp only [show I.f.h (Recipes.Output.outputDirection I.plan.g o) = aH I o from rfl,
      show I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o)) = bH I o from rfl,
      abs_of_pos ha, abs_of_pos hb] at this
    exact this
  push_cast at hlo' hhi'
  have m1 : ((⌊α⌋ : ℝ) - (siteVec z).1) * aH I o ≤ ((⌊α'⌋ : ℝ) + 1 - (siteVec z).1) * aH I o :=
    mul_le_mul_of_nonneg_right (by linarith) ha.le
  have m2 : ((⌊α'⌋ : ℝ) - 1 - (siteVec z).1) * aH I o ≤ ((⌊α⌋ : ℝ) - (siteVec z).1) * aH I o :=
    mul_le_mul_of_nonneg_right (by linarith) ha.le
  have m3 : ((⌊β⌋ : ℝ) - (siteVec z).2) * bH I o ≤ ((⌊β'⌋ : ℝ) + 1 - (siteVec z).2) * bH I o :=
    mul_le_mul_of_nonneg_right (by linarith) hb.le
  have m4 : ((⌊β'⌋ : ℝ) - 1 - (siteVec z).2) * bH I o ≤ ((⌊β⌋ : ℝ) - (siteVec z).2) * bH I o :=
    mul_le_mul_of_nonneg_right (by linarith) hb.le
  refine ⟨mem_cellBox.2 ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [abs_le]; constructor <;> push_cast <;> omega
  · rw [abs_le]; constructor <;> push_cast <;> omega
  · show (ty.slabLow : ℝ) - (((D.margin + 2 : ℕ) : ℝ) + 2) *
        (|I.f.h (Recipes.Output.outputDirection I.plan.g o)| +
          |I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o))|) ≤
      ((⌊α⌋ - (siteVec z).1 : ℤ) : ℝ) * I.f.h (Recipes.Output.outputDirection I.plan.g o) +
        ((⌊β⌋ - (siteVec z).2 : ℤ) : ℝ) *
          I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o))
    simp only [show I.f.h (Recipes.Output.outputDirection I.plan.g o) = aH I o from rfl,
      show I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o)) = bH I o from rfl,
      abs_of_pos ha, abs_of_pos hb]
    push_cast
    nlinarith
  · show ((⌊α⌋ - (siteVec z).1 : ℤ) : ℝ) * I.f.h (Recipes.Output.outputDirection I.plan.g o) +
        ((⌊β⌋ - (siteVec z).2 : ℤ) : ℝ) *
          I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o)) ≤
      (ty.slabHigh : ℝ) + (((D.margin + 2 : ℕ) : ℝ) + 2) *
        (|I.f.h (Recipes.Output.outputDirection I.plan.g o)| +
          |I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o))|)
    simp only [show I.f.h (Recipes.Output.outputDirection I.plan.g o) = aH I o from rfl,
      show I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o)) = bH I o from rfl,
      abs_of_pos ha, abs_of_pos hb]
    push_cast
    nlinarith

/-- **The weights read by an exterior walk are unobserved.** -/
theorem envCoord_not_observed (D : AccessDesign) (I : Run P p S)
    (hfine : 100 * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ (I.n : ℝ))
    (o : Fin 2) (ty : TestType) (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) {a b : ℤ × ℤ}
    (γ : grid.Walk a b) (hγ : RealizedAccess.exteriorWalk D I o ty Sp v γ) {d : grid.Dart}
    (hd : d ∈ γ.darts) (T : Set Edge) (w : WorldKey) :
    (World.environmentCoordinate T w ⟨d.edge, d.edge_mem⟩ : I.Coord) ∉
      RealizedAccess.observed D I o ty Sp v := by
  rintro ⟨-, w', hw'⟩
  obtain ⟨k, hk, hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1
    (SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts γ hd)
  have hγk := hγ k hkl w'
  have hcell := cell_envCoord I o T w ⟨d.edge, d.edge_mem⟩ (u := d.fst) (v := d.snd) rfl
  rw [hcell] at hw'
  have h0 := abs_cellCoord_sub_adj_le I o hfine d.adj 0
  have h1 := abs_cellCoord_sub_adj_le I o hfine d.adj 1
  apply hγk
  show (⌊cellCoord I o (γ.getVert k) 0⌋, ⌊cellCoord I o (γ.getVert k) 1⌋) ∈ _
  rw [hk]
  refine mem_enlarged_of_near D I o ty _ ?_ ?_ hw'
  · rw [abs_le] at h0 ⊢; constructor <;> linarith [h0.1, h0.2]
  · rw [abs_le] at h1 ⊢; constructor <;> linarith [h1.1, h1.2]

/-- **The cost of an exterior walk** is the same on a merged sample and on its unobserved part. -/
theorem walkCost_merge_eq (D : AccessDesign) (I : Run P p S)
    (hfine : 100 * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ (I.n : ℝ))
    (o : Fin 2) (ty : TestType) (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ))
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (x₀ y₀ : I.Ω) {a b : ℤ × ℤ}
    (γ : grid.Walk a b) (hγ : RealizedAccess.exteriorWalk D I o ty Sp v γ) :
    walkCost (RealizedAccess.environment I o
        (withPhases I π (merge (RealizedAccess.observed D I o ty Sp v)ᶜ x₀ y₀))) γ =
      walkCost (RealizedAccess.environment I o (withPhases I π x₀)) γ := by
  unfold walkCost
  congr 1
  refine List.map_congr_left fun d hd => ?_
  have hno := envCoord_not_observed D I hfine o ty Sp v γ hγ hd
    (Gauges.retained I (RealizedAccess.world o)) (RealizedAccess.world o)
  have hsp := PilotAccess.envCoord_spatial I (Gauges.retained I (RealizedAccess.world o))
    (RealizedAccess.world o) ⟨d.edge, d.edge_mem⟩
  change (withPhases I π (merge (RealizedAccess.observed D I o ty Sp v)ᶜ x₀ y₀))
      (World.environmentCoordinate (Gauges.retained I (RealizedAccess.world o))
        (RealizedAccess.world o) ⟨d.edge, d.edge_mem⟩) =
    (withPhases I π x₀) (World.environmentCoordinate (Gauges.retained I (RealizedAccess.world o))
        (RealizedAccess.world o) ⟨d.edge, d.edge_mem⟩)
  rw [withPhases_spatial I π _ hsp, withPhases_spatial I π _ hsp]
  unfold merge
  exact ite_eq_left (show _ ∈ (RealizedAccess.observed D I o ty Sp v)ᶜ from hno)

/-- **The detour value** is the same on a merged sample and on its unobserved part, for equal
endpoints and gauges. -/
theorem detour_merge_eq (D : AccessDesign) (I : Run P p S)
    (hfine : 100 * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ (I.n : ℝ))
    (o : Fin 2) (ty : TestType) (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ))
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (x₀ y₀ : I.Ω) (a b : ℤ × ℤ)
    (ga gb : ℝ) :
    RealizedAccess.detour D I o ty Sp v
        (withPhases I π (merge (RealizedAccess.observed D I o ty Sp v)ᶜ x₀ y₀)) a b ga gb =
      RealizedAccess.detour D I o ty Sp v (withPhases I π x₀) a b ga gb := by
  unfold RealizedAccess.detour
  congr 2
  refine iInf_congr fun γ => ?_
  split_ifs with h
  · rw [walkCost_merge_eq D I hfine o ty Sp v π x₀ y₀ γ h]
  · rfl

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3
