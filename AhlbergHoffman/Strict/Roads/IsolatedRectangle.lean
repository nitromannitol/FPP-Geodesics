/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.RegionIsolation
import AhlbergHoffman.R418.Basic.Plane

/-! # The central finite region misses the comparison route's input tubes

The closed oblique ball has radius
three and is centered at 100 A. Inverse A,B coordinates separate it from the
entire left, right and top lines and the bottom initial-corner window.
-/

@[expose] public noncomputable section

open Set

namespace AhlbergHoffman.Strict.Roads

variable {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f) (n : ℕ+) (za : ℤ × ℤ)

def rectangleRegion : Finset (ℤ × ℤ) :=
  obliqueBall g.frame ((100 : ℤ) • za) (3*(n : ℝ))

theorem rectangleRegion_left_excludes (hza : toPlane za = (n : ℝ) • directionA g)
    {a b : ℝ} {e : Edge} (he : e ∈ siRegionEdges (rectangleRegion g n za)) :
    e ∉ nominalTubeEdges n g.frame (directionB g) a b := by
  have hz := scaled_period_translate hza (100 : ℤ)
  apply regionEdge_excludes_shifted_tube g.frame (roadCoordA g) (abs_roadCoordA_le g)
    ((100 : ℤ) • za) 0 (directionB g) ?_ (by
      simpa only [rectangleRegion, Bridge.edgeShift_zero, Equiv.Perm.one_apply] using he)
  intro t _
  rw [hz]
  simp only [Shape.toPlane_zero, smul_zero, zero_add,
    map_sub, map_smul, roadCoordA_directionA, roadCoordA_directionB, smul_eq_mul,
    Int.cast_ofNat, mul_one, mul_zero, sub_zero]
  norm_num

theorem rectangleRegion_right_excludes (hza : toPlane za = (n : ℝ) • directionA g)
    {a b : ℝ} {e : Edge}
    (he : Bridge.edgeShift ((200 : ℤ) • za) e ∈ siRegionEdges (rectangleRegion g n za)) :
    e ∉ nominalTubeEdges n g.frame (directionB g) a b := by
  have hz := scaled_period_translate hza (100 : ℤ)
  have hz' := scaled_period_translate hza (200 : ℤ)
  apply regionEdge_excludes_shifted_tube g.frame (roadCoordA g) (abs_roadCoordA_le g)
    ((100 : ℤ) • za) ((200 : ℤ) • za) (directionB g) ?_ he
  intro t _
  rw [hz, hz']
  simp only [map_sub, map_add, map_smul, roadCoordA_directionA, roadCoordA_directionB,
    smul_eq_mul, Int.cast_ofNat, mul_one, mul_zero, add_zero]
  norm_num

theorem rectangleRegion_top_excludes (hza : toPlane za = (n : ℝ) • directionA g)
    (zb : ℤ × ℤ) (hzb : toPlane zb = (n : ℝ) • directionB g)
    {a b : ℝ} {e : Edge}
    (he : Bridge.edgeShift ((200 : ℤ) • zb) e ∈ siRegionEdges (rectangleRegion g n za)) :
    e ∉ nominalTubeEdges n g.frame (directionA g) a b := by
  have hz := scaled_period_translate hza (100 : ℤ)
  have hz' := scaled_period_translate hzb (200 : ℤ)
  apply regionEdge_excludes_shifted_tube g.frame (roadCoordB g) (abs_roadCoordB_le g)
    ((100 : ℤ) • za) ((200 : ℤ) • zb) (directionA g) ?_ he
  intro t _
  rw [hz, hz']
  simp only [map_sub, map_add, map_smul, roadCoordB_directionA, roadCoordB_directionB,
    smul_eq_mul, Int.cast_ofNat, mul_one, mul_zero, add_zero]
  norm_num

theorem rectangleRegion_bottom_corner_excludes (hza : toPlane za = (n : ℝ) • directionA g)
    {e : Edge} (he : e ∈ siRegionEdges (rectangleRegion g n za)) :
    e ∉ nominalTubeEdges n g.frame (directionA g)
      (0-4*((g.s : ℝ)/1000)) (0+4*((g.s : ℝ)/1000)) := by
  have hz := scaled_period_translate hza (100 : ℤ)
  apply regionEdge_excludes_shifted_tube g.frame (roadCoordA g) (abs_roadCoordA_le g)
    ((100 : ℤ) • za) 0 (directionA g) ?_ (by
      simpa only [rectangleRegion, Bridge.edgeShift_zero, Equiv.Perm.one_apply] using he)
  intro t ht
  rw [hz]
  simp only [Shape.toPlane_zero, smul_zero, zero_add,
    map_sub, map_smul, roadCoordA_directionA, smul_eq_mul, Int.cast_ofNat, mul_one]
  have hs := (road_s_bounds g).2
  have ha := le_abs_self (100-t)
  linarith only [hs, ht.2, ha]

end AhlbergHoffman.Strict.Roads
