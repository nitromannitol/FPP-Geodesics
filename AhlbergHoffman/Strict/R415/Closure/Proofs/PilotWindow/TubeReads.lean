/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Output.WindowData
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotGeometry.CostBoxes
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotGeometry.WallLocality
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.RoadLocal
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.PrimaryGeometry
import Mathlib.Tactic

/-! # Reads in the world tube

In the comparison frame of orientation `o` (`direction o ↦ e₀`, `direction o' ↦ e₁`) a point
`y = X • d_o + Y • d_{o'}` lies in the output road tube of `[a, b]` with radius `L` once
`dist(X, [a, b]) + |Y| ≤ L`, since `‖frame d‖ ≤ 1` for both directions
(`mem_roadTube_of_comparison`); a world primitive lies in the world tube once its scaled location
does (`mem_worldTube_of_location`). The edges and private inputs read by a window `[a', b']` of a
world road with origin `z` are within `22` of `z/n + t • d` in comparison coordinates
(`edge_read`, `private_read`, the scale condition of `Side`), so two samples agreeing on the world
tube agree on that window up to an index shift (`road_windowShift_of_tube`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotWindow

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Closure.Improvement
open AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
  (comparisonFrame comparisonFrame_direction comparisonFrame_transverse comparisonFrame_scaled_period
    comparisonFrame_scaled_transverse comparisonFrame_scaled_smul direction inputRoad localityEdges
    localityPrivate)

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### The output road tube in comparison coordinates -/

theorem norm_frame_direction_le (I : Run P p S) (v : Fin 2) :
    ‖I.plan.g.frame (direction I v)‖ ≤ 1 := by
  have hs0 := PilotGeometry.s_pos' I
  have hs1 := PilotGeometry.s_lt_quarter' I
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  obtain rfl | rfl : v = 0 ∨ v = 1 := by fin_cases v <;> simp
  · have hf : I.plan.g.frame (Roads.directionA I.plan.g) =
        Pi.single 0 1 + (I.plan.g.s : ℝ) • Pi.single 1 1 := by
      simp only [Roads.directionA, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
    change ‖I.plan.g.frame (Roads.directionA I.plan.g)‖ ≤ 1
    rw [hf]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    rw [Real.norm_eq_abs]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne h01, smul_eq_mul,
        mul_zero, add_zero, abs_one]
    · rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne h10, smul_eq_mul,
        mul_one, zero_add, abs_of_pos hs0]
      linarith
  · have hf : I.plan.g.frame (Roads.directionB I.plan.g) =
        Pi.single 1 1 + (I.plan.g.s : ℝ) • Pi.single 0 1 := by
      simp only [Roads.directionB, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
    change ‖I.plan.g.frame (Roads.directionB I.plan.g)‖ ≤ 1
    rw [hf]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    rw [Real.norm_eq_abs]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne h01, smul_eq_mul,
        mul_one, zero_add, abs_of_pos hs0]
      linarith
    · rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne h10, smul_eq_mul,
        mul_zero, add_zero, abs_one]

theorem eq_comparison_decomp (I : Run P p S) (o : Fin 2) (y : Plane) :
    y = comparisonFrame I o y 0 • direction I o +
      comparisonFrame I o y 1 • direction I (Gauges.transverse o) := by
  apply (comparisonFrame I o).injective
  rw [map_add, map_smul, map_smul, comparisonFrame_direction, comparisonFrame_transverse]
  funext i
  fin_cases i <;> simp

theorem outputDirection_eq (I : Run P p S) (o : Fin 2) :
    Recipes.Output.outputDirection I.plan.g o = direction I o := by
  fin_cases o <;> rfl

/-- **A point `X • d_o + Y • d_{o'}` with `dist(X, [a, b]) + |Y| ≤ L` is in the output tube.** -/
theorem mem_roadTube_of_comparison (I : Run P p S) (o : Fin 2) {L a b K K' : ℝ} {y : Plane}
    (hab : a ≤ b) (hK : 0 ≤ K) (hX0 : a - K ≤ comparisonFrame I o y 0)
    (hX1 : comparisonFrame I o y 0 ≤ b + K) (hY : |comparisonFrame I o y 1| ≤ K')
    (hL : K + K' ≤ L) :
    y ∈ P10.roadTube I.plan.g.frame (Recipes.Output.outputDirection I.plan.g o) L a b := by
  have hdec := eq_comparison_decomp I o y
  set X := comparisonFrame I o y 0 with hX
  set Y := comparisonFrame I o y 1 with hYdef
  set t := max a (min X b) with ht
  have hta : a ≤ t := le_max_left _ _
  have htb : t ≤ b := max_le hab (min_le_right _ _)
  have h1 : X - t ≤ K := by
    have : min X b ≤ t := le_max_right _ _
    rcases le_total X b with hxb | hxb
    · rw [min_eq_left hxb] at this; linarith
    · rw [min_eq_right hxb] at this; linarith
  have h2 : -K ≤ X - t := by
    rcases le_total a (min X b) with h | h
    · rw [ht, max_eq_right h]; linarith [min_le_left X b]
    · rw [ht, max_eq_left h]; linarith
  refine ⟨t, ⟨hta, htb⟩, ?_⟩
  rw [outputDirection_eq]
  have heq : y - t • direction I o =
      (X - t) • direction I o + Y • direction I (Gauges.transverse o) := by
    rw [hdec, sub_smul]
    abel
  rw [heq, map_add, map_smul, map_smul]
  have hd0 := norm_frame_direction_le I o
  have hd1 := norm_frame_direction_le I (Gauges.transverse o)
  calc ‖(X - t) • I.plan.g.frame (direction I o) + Y • I.plan.g.frame (direction I (Gauges.transverse o))‖
      ≤ ‖(X - t) • I.plan.g.frame (direction I o)‖ +
          ‖Y • I.plan.g.frame (direction I (Gauges.transverse o))‖ := norm_add_le _ _
    _ = |X - t| * ‖I.plan.g.frame (direction I o)‖ +
          |Y| * ‖I.plan.g.frame (direction I (Gauges.transverse o))‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ |X - t| * 1 + |Y| * 1 := by
        gcongr
    _ ≤ L := by
        have : |X - t| ≤ K := abs_le.mpr ⟨h2, h1⟩
        linarith

/-- An edge has a representative pair of endpoints. -/
theorem exists_edge_rep (e : Edge) : ∃ x y : ℤ × ℤ, e.1 = s(x, y) :=
  ⟨(Quot.out e.1).1, (Quot.out e.1).2, (Quot.out_eq e.1).symm⟩

/-- **A world primitive whose scaled location is in the output tube is in the world tube.** -/
theorem mem_worldTube_of_location (I : Run P p S) (o : Fin 2) {L a b : ℝ} (i : I.Coord)
    (h : (1 / (I.n : ℝ)) • Gauges.primitiveLocation I i ∈
      P10.roadTube I.plan.g.frame (Recipes.Output.outputDirection I.plan.g o) L a b) :
    i ∈ Recipes.Output.worldTube I.U I.periods I.plan.phaseSize I.n I.plan.g.frame
      (Recipes.Output.outputDirection I.plan.g o) L a b := by
  rcases i with ⟨_ | w, e⟩ | (⟨r, i⟩ | ⟨w, x⟩)
  · obtain ⟨x, y, hxy⟩ := exists_edge_rep e
    have hloc : Gauges.primitiveLocation I (.inl (none, e)) = (1 / 2 : ℝ) • (toPlane x + toPlane y) := by
      change Sym2.lift _ e.1 = _
      rw [hxy]
      rfl
    rw [hloc] at h
    refine ⟨x, y, hxy, ⟨1 / 2, by norm_num, by norm_num⟩, ?_⟩
    have he : (1 - ((1 / 2 : ℝ))) • toPlane x + (1 / 2 : ℝ) • toPlane y =
        (1 / 2 : ℝ) • (toPlane x + toPlane y) := by module
    change (1 / (I.n : ℝ)) • ((1 - ((1 / 2 : ℝ))) • toPlane x + (1 / 2 : ℝ) • toPlane y) ∈ _
    rw [he]
    exact h
  · exact h
  · exact h
  · exact h

/-- The combined criterion in comparison coordinates. -/
theorem mem_worldTube_of_comparison (I : Run P p S) (o : Fin 2) {L a b K K' : ℝ} (i : I.Coord)
    (hab : a ≤ b) (hK : 0 ≤ K)
    (hX0 : a - K ≤ comparisonFrame I o ((1 / (I.n : ℝ)) • Gauges.primitiveLocation I i) 0)
    (hX1 : comparisonFrame I o ((1 / (I.n : ℝ)) • Gauges.primitiveLocation I i) 0 ≤ b + K)
    (hY : |comparisonFrame I o ((1 / (I.n : ℝ)) • Gauges.primitiveLocation I i) 1| ≤ K')
    (hL : K + K' ≤ L) :
    i ∈ Recipes.Output.worldTube I.U I.periods I.plan.phaseSize I.n I.plan.g.frame
      (Recipes.Output.outputDirection I.plan.g o) L a b :=
  mem_worldTube_of_location I o i (mem_roadTube_of_comparison I o hab hK hX0 hX1 hY hL)

/-! ### The inputs read by a road window -/

theorem comparison_enlargement (I : Run P p S) (hI : Side I) (o : Fin 2) (z : ℤ × ℤ)
    (q x v : Plane) (t : ℝ) (hqx : ‖q - x‖ ≤ 1)
    (hx : ‖I.plan.g.frame ((1 / (I.n : ℝ)) • x - t • v)‖ ≤ 10) (i : Fin 2) :
    |comparisonFrame I o ((1 / (I.n : ℝ)) • (q + toPlane z)) i -
      comparisonFrame I o ((1 / (I.n : ℝ)) • toPlane z) i - t * comparisonFrame I o v i| ≤ 22 := by
  have hs0 := PilotGeometry.s_pos' I
  have hs1 := PilotGeometry.s_lt_quarter' I
  have heq : (1 / (I.n : ℝ)) • (q + toPlane z) - (1 / (I.n : ℝ)) • toPlane z - t • v =
      ((1 / (I.n : ℝ)) • x - t • v) + (1 / (I.n : ℝ)) • (q - x) := by module
  have hb : ‖I.plan.g.frame ((1 / (I.n : ℝ)) • (q + toPlane z) - (1 / (I.n : ℝ)) • toPlane z -
      t • v)‖ ≤ 11 := by
    rw [heq, map_add]
    have h2 := PilotReplacement.norm_frame_scaled_le I hI (q - x)
    have h3 : (I.plan.g.s : ℝ) / 1000 * ‖q - x‖ ≤ 1 := by nlinarith [norm_nonneg (q - x)]
    exact (norm_add_le _ _).trans (by linarith)
  have hc := PilotReplacement.abs_comparisonFrame_le I o
    ((1 / (I.n : ℝ)) • (q + toPlane z) - (1 / (I.n : ℝ)) • toPlane z - t • v) i
  have hlin : comparisonFrame I o ((1 / (I.n : ℝ)) • (q + toPlane z) -
      (1 / (I.n : ℝ)) • toPlane z - t • v) i =
      comparisonFrame I o ((1 / (I.n : ℝ)) • (q + toPlane z)) i -
        comparisonFrame I o ((1 / (I.n : ℝ)) • toPlane z) i - t * comparisonFrame I o v i := by
    simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hlin] at hc
  linarith

theorem edge_read (I : Run P p S) (hI : Side I) (o v : Fin 2) (T : Set Edge) (w : WorldKey)
    (z : ℤ × ℤ) {a' b' : ℝ} (e : Edge) (he : e ∈ localityEdges I (direction I v) a' b') :
    ∃ t ∈ Icc a' b', ∀ i : Fin 2,
      |comparisonFrame I o ((1 / (I.n : ℝ)) •
        Gauges.primitiveLocation I (World.environmentCoordinate T w (Bridge.edgeShift z e))) i -
        comparisonFrame I o ((1 / (I.n : ℝ)) • toPlane z) i -
          t * comparisonFrame I o (direction I v) i| ≤ 22 := by
  obtain ⟨x, y, hxy, θ, t, ht, hbound⟩ := he
  have hadj : grid.Adj x y := by simpa only [hxy, SimpleGraph.mem_edgeSet] using e.property
  refine ⟨t, ht, fun i => ?_⟩
  rw [Recipes.Integrator.LinkCoding.MomentEstimates.primitiveLocation_environment_edge I T w z e x y
    hxy]
  exact comparison_enlargement I hI o z _ _ _ t
    (Recipes.Integrator.LinkCoding.MomentEstimates.midpoint_sub_segment_norm_le_one hadj θ) hbound i

theorem private_read (I : Run P p S) (hI : Side I) (o v : Fin 2)
    (r : RoadCopy I.periods I.plan.phaseSize) (z : ℤ × ℤ) {a' b' : ℝ} (i : I.U.Index)
    (hi : i ∈ localityPrivate I (direction I v) a' b') :
    ∃ t ∈ Icc a' b', ∀ j : Fin 2,
      |comparisonFrame I o ((1 / (I.n : ℝ)) •
        Gauges.primitiveLocation I (.inr (.inl (r, I.U.shift z i)))) j -
        comparisonFrame I o ((1 / (I.n : ℝ)) • toPlane z) j -
          t * comparisonFrame I o (direction I v) j| ≤ 22 := by
  obtain ⟨t, ht, hbound⟩ := hi
  refine ⟨t, ht, fun j => ?_⟩
  have hloc : Gauges.primitiveLocation I (.inr (.inl (r, I.U.shift z i))) =
      I.U.location i + toPlane z := I.U.location_shift z i
  rw [hloc]
  exact comparison_enlargement I hI o z (I.U.location i) (I.U.location i) _ t
    (by simp only [sub_self, norm_zero]; norm_num) hbound j

/-- **A world road agrees on a window whose reads lie in the world tube, up to an index shift.**
The nominal window points `z/n + t • d_v`, `t ∈ [a', b']`, have comparison coordinates within
`K` of `[a, b]` longitudinally and `K'` transversally. -/
theorem road_windowShift_of_tube (I : Run P p S) (hI : Side I) (o v : Fin 2) (T : Set Edge)
    (w : WorldKey) (r : RoadCopy I.periods I.plan.phaseSize) (z : ℤ × ℤ) {L a b a' b' K K' : ℝ}
    (hab : a ≤ b) (hab' : a' < b') (hK : 0 ≤ K) (hL : K + 22 + (K' + 22) ≤ L)
    (hX : ∀ t ∈ Icc a' b',
      a - K ≤ comparisonFrame I o ((1 / (I.n : ℝ)) • toPlane z) 0 +
          t * comparisonFrame I o (direction I v) 0 ∧
        comparisonFrame I o ((1 / (I.n : ℝ)) • toPlane z) 0 +
          t * comparisonFrame I o (direction I v) 0 ≤ b + K)
    (hY : ∀ t ∈ Icc a' b', |comparisonFrame I o ((1 / (I.n : ℝ)) • toPlane z) 1 +
        t * comparisonFrame I o (direction I v) 1| ≤ K')
    (ω ω' : I.Ω)
    (h : ∀ q ∈ Recipes.Output.worldTube I.U I.periods I.plan.phaseSize I.n I.plan.g.frame
      (Recipes.Output.outputDirection I.plan.g o) L a b, ω q = ω' q) :
    ∃ d, PilotReplacement.WindowShift (World.road (inputRoad I v) T w r z ω)
      (World.road (inputRoad I v) T w r z ω') a' b' d := by
  refine PilotReplacement.worldRoad_windowShift I (inputRoad I v) T w r z hab' _ ?_ ?_ ω ω' h
  · intro e he
    obtain ⟨t, ht, hb⟩ := edge_read I hI o v T w z e he
    obtain ⟨hx0, hx1⟩ := hX t ht
    have hy := abs_le.mp (hY t ht)
    have b0 := abs_le.mp (hb 0)
    have b1 := abs_le.mp (hb 1)
    refine mem_worldTube_of_comparison I o _ hab (K := K + 22) (K' := K' + 22) (by linarith)
      ?_ ?_ ?_ hL
    · linarith
    · linarith
    · rw [abs_le]; constructor <;> linarith
  · intro i hi
    obtain ⟨t, ht, hb⟩ := private_read I hI o v r z i hi
    obtain ⟨hx0, hx1⟩ := hX t ht
    have hy := abs_le.mp (hY t ht)
    have b0 := abs_le.mp (hb 0)
    have b1 := abs_le.mp (hb 1)
    refine mem_worldTube_of_comparison I o _ hab (K := K + 22) (K' := K' + 22) (by linarith)
      ?_ ?_ ?_ hL
    · linarith
    · linarith
    · rw [abs_le]; constructor <;> linarith

theorem windowAgree_of_shift {R R' : ParametrizedWalk} {a b : ℝ}
    (h : ∃ d, PilotReplacement.WindowShift R R' a b d) : ∃ d, Output.WindowAgree R R' a b d := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, hd.left, hd.right, hd.pos, hd.clock⟩

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotWindow
