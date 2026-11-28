/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.AccessTransport
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.ComparisonRoads
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.Integrability
public import AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic
import Mathlib.Tactic

/-! # Copies, cells and neighbourhoods of the access world

The access world of orientation `o` is the primary world with origin `0`, whose mesh point is the
comparison frame (`meshV`). A coordinate is in the declared neighbourhood of a cell `c` as soon as its
location's mesh vector is within the radius of `c` (`mem_neighborhood_of_mesh`), and the phase of every
canonical wall within the radius is declared (`wallPhase_mem_neighborhood`). The family-zero labels are
comparison copies of orientation `o` at row `i` (`compCopy`), with deterministic displacement
`i · period(transverse o)`; the family-one labels are walls at column `i` whose displacement has mesh
vector `(i, φ)` (exact under the phase divisor, `meshV_wallPhaseOrigin`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Access AhlbergHoffman.Strict.R415.Closure
  AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Mesh vectors and cells -/

/-- The mesh vector of the access world of orientation `o`. -/
abbrev meshV (I : Run P p S) (o : Fin 2) (x : Plane) : Fin 2 → ℝ :=
  comparisonFrame I o ((1 / (I.n : ℝ)) • x)

theorem meshV_add (I : Run P p S) (o : Fin 2) (x y : Plane) :
    meshV I o (x + y) = meshV I o x + meshV I o y := by
  simp only [meshV, smul_add, map_add]

theorem meshV_sub (I : Run P p S) (o : Fin 2) (x y : Plane) :
    meshV I o (x - y) = meshV I o x - meshV I o y := by
  simp only [meshV, smul_sub, map_sub]

theorem meshV_zsmul_periods (I : Run P p S) (o : Fin 2) (k : ℤ) :
    meshV I o (toPlane (k • I.periods o)) = (k : ℝ) • Pi.single 0 1 := by
  rw [R418.toPlane_zsmul, meshV, comparisonFrame_scaled_smul,
    comparisonFrame_scaled_period]

theorem meshV_zsmul_transverse (I : Run P p S) (o : Fin 2) (k : ℤ) :
    meshV I o (toPlane (k • I.periods (Gauges.transverse o))) = (k : ℝ) • Pi.single 1 1 := by
  rw [R418.toPlane_zsmul, meshV, comparisonFrame_scaled_smul,
    comparisonFrame_scaled_transverse]

theorem meshPoint_world (I : Run P p S) (o : Fin 2) (x : Plane) :
    Gauges.meshPoint I (RealizedAccess.world o) x = (meshV I o x 0, meshV I o x 1) :=
  comparisonFrame_meshPoint I _ o x

theorem cell_eq_floor (I : Run P p S) (o : Fin 2) (q : I.Coord) :
    RealizedAccess.cell I o q =
      (⌊meshV I o (Gauges.primitiveLocation I q) 0⌋, ⌊meshV I o (Gauges.primitiveLocation I q) 1⌋) := by
  simp only [RealizedAccess.cell, Gauges.cell, meshPoint_world, Gauges.phaseFraction]
  simp

theorem mem_neighborhood_of_mesh (I : Run P p S) (o : Fin 2) (R : ℕ) (c : ℤ × ℤ) {q : I.Coord}
    (hq : q ∈ spatialSet I) (h0 : |meshV I o (Gauges.primitiveLocation I q) 0 - c.1| ≤ R)
    (h1 : |meshV I o (Gauges.primitiveLocation I q) 1 - c.2| ≤ R) :
    q ∈ RealizedAccess.neighborhood I o R c := by
  left
  refine ⟨?_, hq⟩
  rw [abs_le] at h0 h1
  simp only [Set.mem_preimage, cell_eq_floor, cellBox, Finset.coe_product, Finset.coe_Icc,
    Set.mem_prod, Set.mem_Icc]
  refine ⟨⟨Int.le_floor.mpr (by push_cast; linarith), Int.floor_le_iff.mpr (by push_cast; linarith)⟩,
    ⟨Int.le_floor.mpr (by push_cast; linarith), Int.floor_le_iff.mpr (by push_cast; linarith)⟩⟩

/-- The declared phase of a canonical wall within the radius. -/
theorem wallPhase_mem_neighborhood (I : Run P p S) (o : Fin 2) (R : ℕ) (c : ℤ × ℤ) {j : ℤ}
    (hj : |j - c.1| ≤ R) :
    PilotReplacement.copyPhaseCoord I (Gauges.wallCopy I (RealizedAccess.world o) j) ∈
      RealizedAccess.neighborhood I o R c := by
  right
  rw [abs_le] at hj
  refine ⟨RealizedAccess.keys I o R c ⟨(j - c.1 + R).toNat, by omega⟩, ⟨_, rfl⟩, ?_⟩
  have hidx : c.1 + (((j - c.1 + R).toNat : ℕ) : ℤ) - R = j := by omega
  simp only [RealizedAccess.keys, phaseCoord, PilotReplacement.copyPhaseCoord, Gauges.phaseKey, hidx]

/-! ### Comparison copies (family zero) -/

/-- The comparison copy of orientation `o` at row `i` of the access world. -/
def compCopy (I : Run P p S) (o : Fin 2) (i : ℤ) : RoadCopy I.periods I.plan.phaseSize :=
  ((RealizedAccess.world o, ⟨0, I.plan.phaseSize.pos⟩, RoadKind.comparison),
    if o = 0 then .inl ((i • I.periods 1 : ℤ × ℤ) : RoadPosition (I.periods 0))
    else .inr ((i • I.periods 0 : ℤ × ℤ) : RoadPosition (I.periods 1)))

theorem copy_of_family_ne (I : Run P p S) (o : Fin 2) (l : RoadLabel) (hl : l.family ≠ 1) :
    RealizedAccess.copy I o l = compCopy I o l.index := by
  simp only [RealizedAccess.copy, hl, ite_false]
  rfl

theorem copy_of_family_eq (I : Run P p S) (o : Fin 2) (l : RoadLabel) (hl : l.family = 1) :
    RealizedAccess.copy I o l = Gauges.wallCopy I (RealizedAccess.world o) l.index := by
  simp only [RealizedAccess.copy, hl, ite_true]

theorem copyOrigin_compCopy (I : Run P p S) (o : Fin 2) (i : ℤ) :
    Gauges.copyOrigin I (compCopy I o i) = i • I.periods (Gauges.transverse o) := by
  obtain rfl | rfl : o = 0 ∨ o = 1 := by fin_cases o <;> simp
  · change Gauges.normalizedPosition I 0
      (Quotient.out ((i • I.periods 1 : ℤ × ℤ) : RoadPosition (I.periods 0))) = _
    rw [normalizedPosition_congr I 0 (Quotient.out_eq' _)]
    exact normalizedPosition_transverse I 1 i
  · change Gauges.normalizedPosition I 1
      (Quotient.out ((i • I.periods 0 : ℤ × ℤ) : RoadPosition (I.periods 1))) = _
    rw [normalizedPosition_congr I 1 (Quotient.out_eq' _)]
    exact normalizedPosition_transverse I 0 i

theorem copyOrientation_compCopy (I : Run P p S) (o : Fin 2) (i : ℤ) :
    Gauges.copyOrientation I (compCopy I o i) = o := by
  obtain rfl | rfl : o = 0 ∨ o = 1 := by fin_cases o <;> simp
  · rfl
  · rfl

theorem phase_compCopy (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) :
    Gauges.phase I (compCopy I o i) ω = ⟨0, I.plan.phaseSize.pos⟩ := by
  unfold Gauges.phase
  have h : (compCopy I o i).1.2.2 ≠ RoadKind.wall := by
    show RoadKind.comparison ≠ RoadKind.wall
    decide
  rw [ite_eq_right h]

theorem displacement_compCopy (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) :
    Gauges.displacement I (compCopy I o i) ω = i • I.periods (Gauges.transverse o) := by
  have h0 : ∀ z : ℤ × ℤ, Gauges.offsetVector I z ⟨0, I.plan.phaseSize.pos⟩ = 0 := by
    intro z
    simp [Gauges.offsetVector]
  have h1 : (compCopy I o i).1.2.1 = ⟨0, I.plan.phaseSize.pos⟩ := rfl
  simp only [Gauges.displacement, Gauges.nominalOrigin, copyOrigin_compCopy, phase_compCopy, h1, h0,
    add_zero]

theorem nominalOrigin_compCopy (I : Run P p S) (o : Fin 2) (i : ℤ) :
    Gauges.nominalOrigin I (compCopy I o i) = i • I.periods (Gauges.transverse o) := by
  simp only [Gauges.nominalOrigin, copyOrigin_compCopy, Gauges.offsetVector]
  simp [compCopy, ← Prod.mk_zero_zero]

theorem copyDirection_compCopy (I : Run P p S) (o : Fin 2) (i : ℤ) :
    Recipes.Integrator.copyDirection I (compCopy I o i) = direction I o := by
  rw [Recipes.Integrator.copyDirection, copyOrientation_compCopy]
  fin_cases o <;> rfl

/-! ### Walls (family one) -/

theorem periods_divisible_div (I : Run P p S)
    (hdiv : Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2) :
    ((I.plan.phaseSize : ℕ) : ℤ) ∣ (I.periods o).1 ∧ ((I.plan.phaseSize : ℕ) : ℤ) ∣ (I.periods o).2 := by
  have hi := Integrator.PhaseArithmetic.phaseExact_of_dvd I hdiv o.rev
  simpa only [Recipes.Primary.PhaseExact, Recipes.Primary.wallPeriod, Fin.rev_rev] using hi

theorem offsetVector_toPlane_div (I : Run P p S)
    (hdiv : Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2)
    (a : Fin (I.plan.phaseSize : ℕ)) :
    toPlane (Gauges.offsetVector I (I.periods o) a) =
      Gauges.phaseFraction I a • toPlane (I.periods o) := by
  obtain ⟨u, hu⟩ := (periods_divisible_div I hdiv o).1
  obtain ⟨v, hv⟩ := (periods_divisible_div I hdiv o).2
  have hm : ((I.plan.phaseSize : ℕ) : ℤ) ≠ 0 := by positivity
  have hq (t : ℤ) : (a.val : ℤ) * (((I.plan.phaseSize : ℕ) : ℤ) * t) /
      ((I.plan.phaseSize : ℕ) : ℤ) = (a.val : ℤ) * t := by
    rw [show (a.val : ℤ) * (((I.plan.phaseSize : ℕ) : ℤ) * t) =
      ((I.plan.phaseSize : ℕ) : ℤ) * ((a.val : ℤ) * t) by ring,
      Int.mul_ediv_cancel_left _ hm]
  have hmreal : (I.plan.phaseSize : ℝ) ≠ 0 := by positivity
  ext i
  fin_cases i
  · change (((a.val : ℤ) * (I.periods o).1 / ((I.plan.phaseSize : ℕ) : ℤ) : ℤ) : ℝ) =
      Gauges.phaseFraction I a * ((I.periods o).1 : ℝ)
    rw [hu, hq]
    simp only [Int.cast_mul, Int.cast_natCast, Gauges.phaseFraction]
    field_simp
  · change (((a.val : ℤ) * (I.periods o).2 / ((I.plan.phaseSize : ℕ) : ℤ) : ℤ) : ℝ) =
      Gauges.phaseFraction I a * ((I.periods o).2 : ℝ)
    rw [hv, hq]
    simp only [Int.cast_mul, Int.cast_natCast, Gauges.phaseFraction]
    field_simp

theorem phaseFraction_mem (I : Run P p S) (a : Fin (I.plan.phaseSize : ℕ)) :
    0 ≤ Gauges.phaseFraction I a ∧ Gauges.phaseFraction I a < 1 := by
  unfold Gauges.phaseFraction
  have hm : (0 : ℝ) < (I.plan.phaseSize : ℝ) := by positivity
  have ha : (a.val : ℝ) < (I.plan.phaseSize : ℝ) := by exact_mod_cast a.isLt
  exact ⟨div_nonneg (Nat.cast_nonneg _) hm.le, (div_lt_one hm).mpr ha⟩

/-- The wall displacement at phase `a`. -/
theorem meshV_wallPhaseOrigin (I : Run P p S)
    (hdiv : Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2) (j : ℤ)
    (a : Fin (I.plan.phaseSize : ℕ)) :
    meshV I o (toPlane (Gauges.nominalOrigin I (Gauges.wallCopy I (RealizedAccess.world o) j) +
      Gauges.offsetVector I (I.periods (Gauges.copyOrientation I
        (Gauges.wallCopy I (RealizedAccess.world o) j))) a)) =
      (j : ℝ) • Pi.single 0 1 + Gauges.phaseFraction I a • Pi.single 1 1 := by
  simp only [nominalOrigin_wallCopy, copyOrientation_wallCopy, RealizedAccess.world,
    Gauges.orientation_worldKey, R418.toPlane_add, meshV_add, meshV_zsmul_periods,
    offsetVector_toPlane_div I hdiv, meshV, comparisonFrame_scaled_smul,
    comparisonFrame_scaled_transverse]

theorem copyDirection_world_wall (I : Run P p S) (o : Fin 2) (j : ℤ) :
    Recipes.Integrator.copyDirection I (Gauges.wallCopy I (RealizedAccess.world o) j) =
      direction I (Gauges.transverse o) :=
  copyDirection_wall I _ o j

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
