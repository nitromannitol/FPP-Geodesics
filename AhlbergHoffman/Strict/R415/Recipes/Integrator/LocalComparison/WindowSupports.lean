/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.CellBounds

/-! # Input tubes lie in the fixed comparison square

This proves
locality for arbitrary original completions and private road-copy indices.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison

open AhlbergHoffman.Strict.R415.Integrator Roads Deterministic.Slots

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

theorem midpoint_chart_bound (I : Run P p S)
    (hscale : ‖(networkFrame I.plan.g).toContinuousLinearMap‖ ≤ (I.n : ℝ))
    {x y : ℤ × ℤ} (hxy : grid.Adj x y) (θ : unitInterval) (c : Plane)
    (hp : ‖networkFrame I.plan.g ((1 / (I.n : ℝ)) •
      ((1-(θ : ℝ)) • toPlane x + (θ : ℝ) • toPlane y-c))‖ ≤ 39) :
    ‖networkFrame I.plan.g ((1 / (I.n : ℝ)) • (edgeMidpoint ⟨s(x,y),hxy⟩-c))‖ ≤ 40 := by
  have he : networkFrame I.plan.g ((1 / (I.n : ℝ)) • (edgeMidpoint ⟨s(x,y),hxy⟩-c)) =
      networkFrame I.plan.g ((1 / (I.n : ℝ)) • (edgeMidpoint ⟨s(x,y),hxy⟩-
        ((1-(θ : ℝ)) • toPlane x + (θ : ℝ) • toPlane y))) +
      networkFrame I.plan.g ((1 / (I.n : ℝ)) •
        ((1-(θ : ℝ)) • toPlane x + (θ : ℝ) • toPlane y-c)) := by
    simp only [smul_sub, map_sub, map_add, map_smul]
    module
  rw [he]
  exact (norm_add_le _ _).trans
    ((add_le_add (norm_scaled_frame_midpoint_sub I hscale hxy θ) hp).trans (by norm_num))

theorem tube_primitive_support (I : Run P p S) (l : I.Λ)
    (a : Fin (I.plan.phaseSize : ℕ)) (H : ℕ) (hH : 64 ≤ H)
    (hscale : ‖(networkFrame I.plan.g).toContinuousLinearMap‖ ≤ (I.n : ℝ))
    (o : Fin 2) (k : ℤ) (z : ℤ × ℤ)
    (hz : WindowOrigin I (Gauges.nominalPoint I l) o k z)
    (T : Set Edge) (w : WorldKey) (r : RoadCopy I.periods I.plan.phaseSize)
    (b c : ℝ) (hb : (k : ℝ)-9 ≤ b) (hc : c ≤ (k : ℝ)+9) :
    (∀ e ∈ nominalTubeEdges I.n I.plan.g.frame (direction I o) b c,
      World.environmentCoordinate T w (Bridge.edgeShift z e) ∈
        localSpatial I (labelWorld l) a H (Gauges.registration I a l)) ∧
    (∀ i : I.U.Index, (1 / (I.n : ℝ)) • I.U.location i ∈
      nominalTube I.plan.g.frame (direction I o) b c →
      (.inr (.inl (r, I.U.shift z i)) : I.Coord) ∈
        localSpatial I (labelWorld l) a H (Gauges.registration I a l)) := by
  have htube {v : Plane} (hv : v ∈ nominalTube I.plan.g.frame (direction I o) b c) :
      ‖networkFrame I.plan.g (v + (1 / (I.n : ℝ)) •
        (toPlane z-Gauges.nominalPoint I l))‖ ≤ 32 := by
    obtain ⟨t,ht,hv⟩ := hv
    exact tube_point_bound I _ o k z hz ⟨t, ⟨hb.trans ht.1, ht.2.trans hc⟩, hv⟩
  constructor
  · intro e he
    obtain ⟨x,y,he,θ,hθ⟩ := he
    have hxy : grid.Adj x y := by
      have hp := e.property
      rw [he] at hp
      exact hp
    have heq : e = ⟨s(x,y),hxy⟩ := Subtype.ext he
    have hp : ‖networkFrame I.plan.g ((1 / (I.n : ℝ)) •
        ((1-(θ : ℝ)) • toPlane x + (θ : ℝ) • toPlane y -
          (Gauges.nominalPoint I l-toPlane z)))‖ ≤ 39 := by
      have h := htube hθ
      have he' : (1 / (I.n : ℝ)) •
          ((1-(θ : ℝ)) • toPlane x + (θ : ℝ) • toPlane y -
            (Gauges.nominalPoint I l-toPlane z)) =
          (1 / (I.n : ℝ)) • ((1-(θ : ℝ)) • toPlane x + (θ : ℝ) • toPlane y) +
            (1 / (I.n : ℝ)) • (toPlane z-Gauges.nominalPoint I l) := by module
      rw [he']
      exact h.trans (by norm_num)
    have hm := midpoint_chart_bound I hscale hxy θ (Gauges.nominalPoint I l-toPlane z) hp
    change True ∧ Gauges.cell I (labelWorld l) a
      (.inl (if Bridge.edgeShift z e ∈ T then none else some w, Bridge.edgeShift z e)) ∈
        Fields.square H (Gauges.registration I a l)
    refine ⟨trivial, cell_mem_square_of_bound I l a H hH _ ?_⟩
    rw [primitiveLocation_edge, edgeMidpoint_translate, heq]
    convert hm using 1
    congr 2
    module
  · intro i hi
    change True ∧ Gauges.cell I (labelWorld l) a (.inr (.inl (r, I.U.shift z i))) ∈
      Fields.square H (Gauges.registration I a l)
    refine ⟨trivial, cell_mem_square_of_bound I l a H hH _ ?_⟩
    change ‖networkFrame I.plan.g ((1 / (I.n : ℝ)) •
      (I.U.location (I.U.shift z i)-Gauges.nominalPoint I l))‖ ≤ 40
    rw [I.U.location_shift]
    have he : (1 / (I.n : ℝ)) • (I.U.location i+toPlane z-Gauges.nominalPoint I l) =
        (1 / (I.n : ℝ)) • I.U.location i +
          (1 / (I.n : ℝ)) • (toPlane z-Gauges.nominalPoint I l) := by module
    rw [he]
    exact (htube hi).trans (by norm_num)

theorem worldRecord_local (I : Run P p S) (l : I.Λ)
    (a : Fin (I.plan.phaseSize : ℕ)) (H : ℕ) (hH : 64 ≤ H)
    (hscale : ‖(networkFrame I.plan.g).toContinuousLinearMap‖ ≤ (I.n : ℝ))
    (o : Fin 2) (k : ℤ) (z : ℤ × ℤ)
    (hz : WindowOrigin I (Gauges.nominalPoint I l) o k z)
    (T : Set Edge) (w : WorldKey) (r : RoadCopy I.periods I.plan.phaseSize)
    (b c : ℝ) (hbc : b ≤ c) (hb : (k : ℝ)-9 ≤ b) (hc : c ≤ (k : ℝ)+9) :
    Measurable[World.observation (localSpatial I (labelWorld l) a H (Gauges.registration I a l))]
      (fun ω => (roadRecord (World.road (inputRoad I o) T w r z ω) b c hbc).2) := by
  obtain ⟨hE,hJ⟩ := tube_primitive_support I l a H hH hscale o k z hz T w r b c hb hc
  exact measurable_worldRecord I _ (inputRoad I o) T w r z b c hbc hE hJ

theorem phase_origin_window (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (l l' : I.Λ)
    (hw : labelWorld l = labelWorld l')
    (a : Fin (I.plan.phaseSize : ℕ))
    (hz : |(Gauges.registration I a l).1 - (Gauges.registration I a l').1| +
      |(Gauges.registration I a l).2 - (Gauges.registration I a l').2| ≤ 1)
    (b : Fin (I.plan.phaseSize : ℕ)) :
    WindowOrigin I (Gauges.nominalPoint I l) (Gauges.copyOrientation I l'.2.1) l'.2.2.1
      (Gauges.nominalOrigin I l'.2.1 +
        Gauges.offsetVector I (I.periods (Gauges.copyOrientation I l'.2.1)) b) := by
  let z := Gauges.nominalOrigin I l'.2.1 +
    Gauges.offsetVector I (I.periods (Gauges.copyOrientation I l'.2.1)) b
  let o := Gauges.copyOrientation I l'.2.1
  have he : networkFrame I.plan.g ((1 / (I.n : ℝ)) • (toPlane z-Gauges.nominalPoint I l)) +
      (l'.2.2.1 : ℝ) • Pi.single o (1 : ℝ) =
      Gauges.phaseFraction I b • Pi.single o (1 : ℝ) +
      networkFrame I.plan.g ((1 / (I.n : ℝ)) •
        (Gauges.nominalPoint I l'-Gauges.nominalPoint I l)) := by
    have ht : (1 / (I.n : ℝ)) • (toPlane z-Gauges.nominalPoint I l) =
        (1 / (I.n : ℝ)) • (toPlane z-Gauges.nominalPoint I l') +
        (1 / (I.n : ℝ)) • (Gauges.nominalPoint I l'-Gauges.nominalPoint I l) := by module
    rw [ht, map_add, phaseDisplacement_nominal I hdiv l' b, map_smul, networkFrame_direction]
    module
  change ‖networkFrame I.plan.g ((1 / (I.n : ℝ)) • (toPlane z-Gauges.nominalPoint I l)) +
    (l'.2.2.1 : ℝ) • Pi.single o (1 : ℝ)‖ ≤ 3
  rw [he]
  have hb := phaseFraction_bounds I b
  have hp : ‖Gauges.phaseFraction I b • (Pi.single o (1 : ℝ) : Fin 2 → ℝ)‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb.1, Pi.norm_single, norm_one, mul_one]
    exact hb.2.le
  exact (norm_add_le _ _).trans
    ((add_le_add hp (registered_nominal_distance I l l' hw a hz)).trans (by norm_num))

theorem phaseRecord_local (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (l l' : I.Λ)
    (hw : labelWorld l = labelWorld l')
    (a : Fin (I.plan.phaseSize : ℕ))
    (hz : |(Gauges.registration I a l).1 - (Gauges.registration I a l').1| +
      |(Gauges.registration I a l).2 - (Gauges.registration I a l').2| ≤ 1)
    (b : Fin (I.plan.phaseSize : ℕ)) (H : ℕ) (hH : 64 ≤ H)
    (hscale : ‖(networkFrame I.plan.g).toContinuousLinearMap‖ ≤ (I.n : ℝ))
    (u v : ℝ) (huv : u ≤ v) (hu : (l'.2.2.1 : ℝ)-9 ≤ u) (hv : v ≤ (l'.2.2.1 : ℝ)+9) :
    Measurable[World.observation (localSpatial I (labelWorld l) a H (Gauges.registration I a l))]
      (fun ω => (roadRecord (Gauges.roadAtPhase I (labelWorld l') l'.2.1 b ω) u v huv).2) := by
  rw [roadAtPhase_eq_raw]
  exact worldRecord_local I l a H hH hscale _ _ _ (phase_origin_window I hdiv l l' hw a hz b)
    _ _ _ u v huv hu hv

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison
