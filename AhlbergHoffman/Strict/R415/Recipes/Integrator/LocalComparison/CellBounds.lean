/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.RecordInputs
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Meetings
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Records.P1_Coding_RecordSupport

/-! # Fixed spatial supports for neighboring registered labels

Midpoints and
private sample locations use the recipe's actual cell map, in every world.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison

open AhlbergHoffman.Strict.R415.Integrator Roads Deterministic.Slots

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

def localSpatial (I : Run P p S) (w : WorldKey) (a : Fin (I.plan.phaseSize : ℕ))
    (H : ℕ) (z : ℤ × ℤ) : Set I.Coord :=
  spatialCoordinates I ∩ {i | Gauges.cell I w a i ∈ Fields.square H z}

theorem cell_mem_square_of_bound (I : Run P p S) (l : I.Λ)
    (a : Fin (I.plan.phaseSize : ℕ)) (H : ℕ) (hH : 64 ≤ H) (i : I.Coord)
    (hi : ‖networkFrame I.plan.g ((1 / (I.n : ℝ)) •
      (Gauges.primitiveLocation I i - Gauges.nominalPoint I l))‖ ≤ 40) :
    Gauges.cell I (labelWorld l) a i ∈ Fields.square H (Gauges.registration I a l) := by
  let x := Gauges.meshPoint I (labelWorld l) (Gauges.primitiveLocation I i)
  let y := Gauges.meshPoint I (labelWorld l) (Gauges.nominalPoint I l)
  let v := networkFrame I.plan.g ((1 / (I.n : ℝ)) •
    (Gauges.primitiveLocation I i - Gauges.nominalPoint I l))
  have h0 : |x.1-y.1| ≤ 40 := by
    rw [meshPoint_fst_sub]
    have hv := (norm_le_pi_norm v (Gauges.orientation (labelWorld l))).trans hi
    simpa only [Real.norm_eq_abs] using hv
  have h1 : |x.2-y.2| ≤ 40 := by
    rw [meshPoint_snd_sub]
    have hv := (norm_le_pi_norm v (Gauges.transverse (Gauges.orientation (labelWorld l)))).trans hi
    simpa only [Real.norm_eq_abs] using hv
  have ha := phaseFraction_bounds I a
  have hh : (64 : ℝ) ≤ H := by exact_mod_cast hH
  have bound (v y' θ : ℝ) (hvy : |v-y'| ≤ 40) (hθ : 0 ≤ θ ∧ θ ≤ 1) :
      |⌊v-θ⌋ - ⌈y'-θ-1/2⌉| ≤ (H : ℤ) := by
    have hf := Int.floor_le (v-θ)
    have hf' := Int.lt_floor_add_one (v-θ)
    have hn := abs_le.mp (abs_nearestIndex_sub (y'-θ))
    have hv := abs_le.mp hvy
    apply abs_le.mpr
    constructor
    · have ht : -(H : ℝ) ≤ (⌊v-θ⌋ : ℤ) - (⌈y'-θ-1/2⌉ : ℤ) := by
        linarith only [hf', hn.2, hv.1, hθ.2, hh]
      exact_mod_cast ht
    · have ht : ((⌊v-θ⌋ : ℤ) : ℝ) - (⌈y'-θ-1/2⌉ : ℤ) ≤ H := by
        linarith only [hf, hn.1, hv.2, hθ.1, hh]
      exact_mod_cast ht
  change |⌊x.1⌋-⌈y.1-1/2⌉| ≤ (H : ℤ) ∧
    |⌊x.2-Gauges.phaseFraction I a⌋-⌈y.2-Gauges.phaseFraction I a-1/2⌉| ≤ (H : ℤ)
  exact ⟨by simpa only [sub_zero] using bound x.1 y.1 0 h0 ⟨le_rfl, by norm_num⟩,
    bound x.2 y.2 (Gauges.phaseFraction I a) h1 ⟨ha.1, ha.2.le⟩⟩

theorem primitiveLocation_edge (I : Run P p S) (w : Option WorldKey) (e : Edge) :
    Gauges.primitiveLocation I (.inl (w,e)) = edgeMidpoint e := rfl

theorem norm_midpoint_sub_edgePoint {x y : ℤ × ℤ} (hxy : grid.Adj x y) (θ : unitInterval) :
    ‖edgeMidpoint ⟨s(x,y),hxy⟩ -
      ((1-(θ : ℝ)) • toPlane x + (θ : ℝ) • toPlane y)‖ ≤ 1 := by
  have he : edgeMidpoint ⟨s(x,y),hxy⟩ -
      ((1-(θ : ℝ)) • toPlane x + (θ : ℝ) • toPlane y) =
      (1/2-(θ : ℝ)) • (toPlane y-toPlane x) := by
    rw [edgeMidpoint_mk]
    module
  rw [he, norm_smul, Real.norm_eq_abs, norm_toPlane_sub_of_adj hxy, mul_one]
  exact abs_le.mpr ⟨by linarith only [θ.2.2], by linarith only [θ.2.1]⟩

theorem norm_scaled_frame_midpoint_sub (I : Run P p S)
    (hscale : ‖(networkFrame I.plan.g).toContinuousLinearMap‖ ≤ (I.n : ℝ))
    {x y : ℤ × ℤ} (hxy : grid.Adj x y) (θ : unitInterval) :
    ‖networkFrame I.plan.g ((1 / (I.n : ℝ)) • (edgeMidpoint ⟨s(x,y),hxy⟩ -
      ((1-(θ : ℝ)) • toPlane x + (θ : ℝ) • toPlane y)))‖ ≤ 1 := by
  rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hn := (networkFrame I.plan.g).toContinuousLinearMap.le_opNorm
    (edgeMidpoint ⟨s(x,y),hxy⟩ - ((1-(θ : ℝ)) • toPlane x + (θ : ℝ) • toPlane y))
  have hpt := norm_midpoint_sub_edgePoint hxy θ
  have hnorm : ‖networkFrame I.plan.g (edgeMidpoint ⟨s(x,y),hxy⟩ -
      ((1-(θ : ℝ)) • toPlane x + (θ : ℝ) • toPlane y))‖ ≤ I.n :=
    hn.trans ((mul_le_mul_of_nonneg_left hpt (norm_nonneg _)).trans (by simpa only [mul_one] using hscale))
  have hnpos : (0 : ℝ) < I.n := by exact_mod_cast I.n.pos
  calc
    _ ≤ (1 / (I.n : ℝ)) * (I.n : ℝ) := mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = 1 := one_div_mul_cancel hnpos.ne'

/-- A phase-displaced road origin is at most three periods from the
chosen common center, after its marked-period index is subtracted. -/
def WindowOrigin (I : Run P p S) (x : Plane) (o : Fin 2) (k : ℤ) (z : ℤ × ℤ) : Prop :=
  ‖networkFrame I.plan.g ((1 / (I.n : ℝ)) • (toPlane z-x)) +
    (k : ℝ) • Pi.single o (1 : ℝ)‖ ≤ 3

theorem tube_point_bound (I : Run P p S) (x : Plane) (o : Fin 2) (k : ℤ) (z : ℤ × ℤ)
    (hz : WindowOrigin I x o k z) {u : Plane}
    (hu : u ∈ nominalTube I.plan.g.frame (direction I o) ((k : ℝ)-9) (k+9)) :
    ‖networkFrame I.plan.g (u + (1 / (I.n : ℝ)) • (toPlane z-x))‖ ≤ 32 := by
  obtain ⟨t,ht,hu⟩ := hu
  have he : networkFrame I.plan.g (u + (1 / (I.n : ℝ)) • (toPlane z-x)) =
      networkFrame I.plan.g (u-t • direction I o) +
        (t-k) • Pi.single o (1 : ℝ) +
      (networkFrame I.plan.g ((1 / (I.n : ℝ)) • (toPlane z-x)) +
        (k : ℝ) • Pi.single o (1 : ℝ)) := by
    simp only [map_add, map_sub, map_smul, networkFrame_direction]
    module
  have h1 : ‖networkFrame I.plan.g (u-t • direction I o)‖ ≤ 20 :=
    (norm_networkFrame_le_two I.plan.g _).trans (by linarith only [hu])
  have h2 : ‖(t-k) • Pi.single o (1 : ℝ)‖ ≤ 9 := by
    rw [norm_smul, Real.norm_eq_abs, Pi.norm_single, norm_one, mul_one]
    exact abs_le.mpr ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  rw [he]
  exact (norm_add_le _ _).trans
    ((add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) hz).trans (by norm_num))

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison
