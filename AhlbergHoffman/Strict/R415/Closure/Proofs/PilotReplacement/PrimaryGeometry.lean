/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.LinkData
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.RecordWindows
import Mathlib.Tactic

/-! # Primary-role coordinates near a slab

The primary world and the primary baseline completion have primary-role coordinates (their retained
bands lie in `|B| ≤ 3s < 6s`). A wall of an origin-zero world is transverse to the slabs: every
point of every window tube of wall `j` lies within `21` slabs of `j` (its phase offset is a multiple
of the transverse period, `Side.phase_divisor`). The slot, cut and link boxes lie within `4` slabs of
their column, the conditioning cells of a wall label within `R + 1` of its column (the phased
registration of wall `j` is exactly `j`), its reference wall at column `j + 4R`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Output AhlbergHoffman.Strict.R415.Closure.Improvement
  AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Roles -/

theorem roleOfKind_primary : roleOfKind WorldKind.primary = Role.primary := by decide

theorem roleOfKind_primaryBaseline : roleOfKind WorldKind.primaryBaseline = Role.primary := by decide

theorem retainedRegion_primaryKey (I : Run P p S) (o : Fin 2) :
    Gauges.retainedRegion I (primaryKey o) =
      {x | |transCoord I o x| ≤ 3 * (I.plan.g.s : ℝ)} := by
  have h1 : (primaryKey o).1 = WorldKind.primary := rfl
  simp only [Gauges.retainedRegion, h1, ite_true]
  ext x
  simp only [Set.mem_ofPred_eq, primaryKey, meshPoint_zero_key]

theorem retainedRegion_baselineKey (I : Run P p S) (o : Fin 2) :
    Gauges.retainedRegion I (baselineKey o) =
      {x | |transCoord I o x| ≤ 4 * ((I.plan.g.s : ℝ) / 1000)} := by
  have h1 : (baselineKey o).1 = WorldKind.primaryBaseline := rfl
  have h2 : WorldKind.primaryBaseline ≠ WorldKind.primary := by decide
  have h3 : ¬ (WorldKind.primaryBaseline = WorldKind.spare ∨
      WorldKind.primaryBaseline = WorldKind.spareBaseline) := by decide
  simp only [Gauges.retainedRegion, h1, h2, h3, ite_false, ite_true]
  ext x
  simp only [Set.mem_ofPred_eq, baselineKey, meshPoint_zero_key]

/-- An original weight whose endpoints have `|B| ≤ c < 6s` is primary-role. -/
theorem roleOf_original_primary (I : Run P p S) (o : Fin 2) {e : Edge} {c : ℝ}
    (hc : c < 6 * (I.plan.g.s : ℝ))
    (he : ∀ x y : ℤ × ℤ, e.1 = s(x, y) → |transCoord I o (toPlane x)| ≤ c ∧
      |transCoord I o (toPlane y)| ≤ c) :
    roleOf I o (.inl (none, e)) = Role.primary := by
  obtain ⟨x, y, hxy⟩ := edge_exists_mk e
  obtain ⟨hx, hy⟩ := he x y hxy
  have hmid : transCoord I o (Output.edgeMidpoint e) =
      (1 / 2 : ℝ) * (transCoord I o (toPlane x) + transCoord I o (toPlane y)) := by
    rw [edgeMidpoint_eq e hxy, transCoord_smul, transCoord_add]
  have hlt : transCoord I o (Output.edgeMidpoint e) < 6 * (I.plan.g.s : ℝ) := by
    rw [hmid]
    have := (abs_le.mp hx).2
    have := (abs_le.mp hy).2
    linarith
  simp only [roleOf, primitiveKey, Output.primitiveLocation, meshCoords, meshPoint_zero_key]
  simp only [transCoord] at hlt
  simp only [hlt, ite_true]

theorem roleOf_envCoord_primaryKey (I : Run P p S) (o : Fin 2) (e : Edge) :
    roleOf I o (World.environmentCoordinate (Gauges.retained I (primaryKey o)) (primaryKey o) e) =
      Role.primary := by
  by_cases he : e ∈ Gauges.retained I (primaryKey o)
  · simp only [World.environmentCoordinate, he, ite_true]
    refine roleOf_original_primary I o (c := 3 * (I.plan.g.s : ℝ)) (by linarith [s_pos I]) ?_
    intro x y hxy
    have h := he x y hxy
    rw [retainedRegion_primaryKey] at h
    exact h
  · simp only [World.environmentCoordinate, he, ite_false, roleOf, primitiveKey]
    exact roleOfKind_primary

theorem roleOf_envCoord_baselineKey (I : Run P p S) (o : Fin 2) (e : Edge) :
    roleOf I o (World.environmentCoordinate (Gauges.retained I (baselineKey o)) (baselineKey o) e) =
      Role.primary := by
  by_cases he : e ∈ Gauges.retained I (baselineKey o)
  · simp only [World.environmentCoordinate, he, ite_true]
    refine roleOf_original_primary I o (c := 4 * ((I.plan.g.s : ℝ) / 1000))
      (by linarith [s_pos I]) ?_
    intro x y hxy
    have h := he x y hxy
    rw [retainedRegion_baselineKey] at h
    exact h
  · simp only [World.environmentCoordinate, he, ite_false, roleOf, primitiveKey]
    exact roleOfKind_primaryBaseline

theorem roleOf_seed_primaryKey (I : Run P p S) (o : Fin 2) (r : RoadCopy I.periods I.plan.phaseSize)
    (hr : r.1.1 = primaryKey o) (i : I.U.Index) :
    roleOf I o (.inr (.inl (r, i))) = Role.primary := by
  simp only [roleOf, primitiveKey, hr]
  exact roleOfKind_primary

theorem roleOf_seed_baselineKey (I : Run P p S) (o : Fin 2) (r : RoadCopy I.periods I.plan.phaseSize)
    (hr : r.1.1 = baselineKey o) (i : I.U.Index) :
    roleOf I o (.inr (.inl (r, i))) = Role.primary := by
  simp only [roleOf, primitiveKey, hr]
  exact roleOfKind_primaryBaseline

theorem roleOf_phase_primaryKey (I : Run P p S) (o : Fin 2) (x : ℤ × ℤ) :
    roleOf I o (.inr (.inr (primaryKey o, x))) = Role.primary := by
  simp only [roleOf, primitiveKey]
  exact roleOfKind_primary

/-! ### Transverse tubes and wall origins -/

theorem slabCoord_of_tube_transverse (I : Run P p S) (o : Fin 2) {a b : ℝ} {x : Plane}
    (hx : (1 / (I.n : ℝ)) • x ∈ localityTube I (direction I (Gauges.transverse o)) a b) :
    |slabCoord I o x| ≤ 20 := by
  obtain ⟨t, -, hb⟩ := hx
  have h := abs_comparisonFrame_le I o ((1 / (I.n : ℝ)) • x - t • direction I (Gauges.transverse o)) 0
  have hd : comparisonFrame I o ((1 / (I.n : ℝ)) • x - t • direction I (Gauges.transverse o)) 0 =
      slabCoord I o x := by
    simp only [slabCoord, map_sub, map_smul, comparisonFrame_transverse, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    simp
  rw [hd] at h
  linarith

theorem slabCoord_edge_of_tube_transverse (I : Run P p S) (hI : Side I) (o : Fin 2) {a b : ℝ}
    {e : Edge} (he : e ∈ localityEdges I (direction I (Gauges.transverse o)) a b) (z : ℤ × ℤ) :
    |slabCoord I o (Output.edgeMidpoint (Bridge.edgeShift z e)) - slabCoord I o (toPlane z)| ≤ 21 := by
  obtain ⟨x, y, hxy, θ, ht⟩ := he
  have htb := slabCoord_of_tube_transverse I o ht
  have hadj : grid.Adj x y := by simpa only [hxy, SimpleGraph.mem_edgeSet] using e.property
  rw [edgeMidpoint_edgeShift, slabCoord_add, edgeMidpoint_eq e hxy]
  set d : Plane := (1 / 2 : ℝ) • (toPlane x + toPlane y) -
    ((1 - (θ : ℝ)) • toPlane x + (θ : ℝ) • toPlane y) with hd
  have hsplit : slabCoord I o ((1 / 2 : ℝ) • (toPlane x + toPlane y)) =
      slabCoord I o ((1 - (θ : ℝ)) • toPlane x + (θ : ℝ) • toPlane y) + slabCoord I o d := by
    rw [← slabCoord_add, hd, add_sub_cancel]
  have h1 := abs_comparisonFrame_le I o ((1 / (I.n : ℝ)) • d) 0
  have h2 := norm_frame_scaled_le I hI d
  have h3 := midpoint_sub_segment_norm_le_one hadj θ
  have hs := s_lt_quarter I
  have hs0 := s_pos I
  have hdd : |slabCoord I o d| ≤ 1 := by
    have h4 : (I.plan.g.s : ℝ) / 1000 * ‖d‖ ≤ 1 / 2 := by
      have : ‖d‖ ≤ 1 := h3
      nlinarith [norm_nonneg d]
    simp only [slabCoord] at h1 ⊢
    linarith
  rw [hsplit]
  have := abs_le.mp htb
  have := abs_le.mp hdd
  rw [abs_le]
  constructor <;> linarith

theorem slabCoord_private_of_tube_transverse (I : Run P p S) (o : Fin 2) {a b : ℝ} {i : I.U.Index}
    (hi : i ∈ localityPrivate I (direction I (Gauges.transverse o)) a b) (z : ℤ × ℤ) :
    |slabCoord I o (I.U.location (I.U.shift z i)) - slabCoord I o (toPlane z)| ≤ 20 := by
  have htb := slabCoord_of_tube_transverse I o hi
  rw [I.U.location_shift, slabCoord_add, add_sub_cancel_right]
  exact htb

theorem periods_divisible_side (I : Run P p S) (hI : Side I) (o : Fin 2) :
    ((I.plan.phaseSize : ℕ) : ℤ) ∣ (I.periods o).1 ∧
      ((I.plan.phaseSize : ℕ) : ℤ) ∣ (I.periods o).2 := by
  have hi := Recipes.Primary.phaseExact_of_dvd I hI.phase_divisor o.rev
  simpa only [Recipes.Primary.PhaseExact, Recipes.Primary.wallPeriod, Fin.rev_rev] using hi

theorem offsetVector_toPlane_side (I : Run P p S) (hI : Side I) (o : Fin 2)
    (a : Fin (I.plan.phaseSize : ℕ)) :
    toPlane (Gauges.offsetVector I (I.periods o) a) =
      Gauges.phaseFraction I a • toPlane (I.periods o) := by
  obtain ⟨u, hu⟩ := (periods_divisible_side I hI o).1
  obtain ⟨v, hv⟩ := (periods_divisible_side I hI o).2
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

theorem slabCoord_transverse_periods (I : Run P p S) (o : Fin 2) :
    slabCoord I o (toPlane (I.periods (Gauges.transverse o))) = 0 := by
  simp only [slabCoord, comparisonFrame_scaled_transverse]
  simp

/-- The translation of wall `j` of an origin-zero world at any phase sits at slab `j`. -/
theorem slabCoord_wallPhaseOrigin (I : Run P p S) (hI : Side I) (kind : WorldKind) (o : Fin 2)
    (j : ℤ) (b : Fin (I.plan.phaseSize : ℕ)) :
    slabCoord I o (toPlane (wallPhaseOrigin I (Gauges.worldKey kind o 0) j b)) = j := by
  simp only [wallPhaseOrigin, nominalOrigin_wallCopy, copyOrientation_wallCopy,
    Gauges.orientation_worldKey, R418.toPlane_add, slabCoord_add, slabCoord_zsmul_periods,
    offsetVector_toPlane_side I hI, slabCoord_smul, slabCoord_transverse_periods, mul_zero,
    add_zero]

theorem slabCoord_wall_phaseCoord (I : Run P p S) (kind : WorldKind) (o : Fin 2) (j : ℤ) :
    slabCoord I o (toPlane (Gauges.copyOrigin I (Gauges.wallCopy I (Gauges.worldKey kind o 0) j))) =
      j := by
  rw [copyOrigin_wallCopy, Gauges.orientation_worldKey, slabCoord_zsmul_periods]

/-! ### Boxes, cells and registrations of origin-zero worlds -/

theorem coordinates_zeroKey_fst (I : Run P p S) (kind : WorldKind) (o : Fin 2) (x : Plane) :
    (Links.coordinates I (Gauges.worldKey kind o 0) x).1 =
      (1 - (I.plan.g.s : ℝ)^2) * slabCoord I o x := by
  have hd := ne_of_gt (geometry_d_pos I)
  have h0 : toPlane (0 : ℤ × ℤ) = (0 : Plane) := by ext i; fin_cases i <;> simp [toPlane]
  have hm := meshPoint_zero_origin I kind o x
  rw [meshPoint_zero_key] at hm
  have hs : slabCoord I o x = networkFrame I.plan.g ((1 / (I.n : ℝ)) • x) o := congrArg Prod.fst hm
  rw [hs]
  simp only [Links.coordinates, Gauges.origin_worldKey, Gauges.orientation_worldKey, h0, sub_zero]
  fin_cases o
  · have h := abFrame_zero I.plan.g ((1 / (I.n : ℝ)) • x)
    change _ = _ * abFrame I.plan.g ((1 / (I.n : ℝ)) • x) 0
    rw [h]
    field_simp
    rfl
  · have h := abFrame_one I.plan.g ((1 / (I.n : ℝ)) • x)
    change _ = _ * abFrame I.plan.g ((1 / (I.n : ℝ)) • x) 1
    rw [h]
    field_simp
    rfl

/-- An edge of a coordinate box `[(c − 3) a₀, (c + 4) a₀] × …` of an origin-zero world lies within `4`
slabs of `c`. -/
theorem slabCoord_of_coordBox (I : Run P p S) (kind : WorldKind) (o : Fin 2) (c : ℝ)
    {x₁ y₀ y₁ : ℝ} (hx₁ : x₁ ≤ (c + 4) * (1 - (I.plan.g.s : ℝ)^2)) {e : Edge}
    (he : e ∈ coordBox I (Gauges.worldKey kind o 0) ((c - 3) * (1 - (I.plan.g.s : ℝ)^2)) x₁ y₀ y₁) :
    |slabCoord I o (Output.edgeMidpoint e) - c| ≤ 4 := by
  obtain ⟨x, y, hxy⟩ := edge_exists_mk e
  obtain ⟨hx1, -, hy1, -⟩ := he x y hxy
  have hd := geometry_d_pos I
  rw [coordinates_zeroKey_fst] at hx1 hy1
  have hxl : c - 3 ≤ slabCoord I o (toPlane x) := by
    by_contra hc
    push Not at hc
    nlinarith [hx1.1]
  have hxu : slabCoord I o (toPlane x) ≤ c + 4 := by
    by_contra hc
    push Not at hc
    nlinarith [hx1.2]
  have hyl : c - 3 ≤ slabCoord I o (toPlane y) := by
    by_contra hc
    push Not at hc
    nlinarith [hy1.1]
  have hyu : slabCoord I o (toPlane y) ≤ c + 4 := by
    by_contra hc
    push Not at hc
    nlinarith [hy1.2]
  rw [edgeMidpoint_eq e hxy, slabCoord_smul, slabCoord_add, abs_le]
  constructor <;> linarith

theorem slabCoord_of_zeroCell (I : Run P p S) (kind : WorldKind) (o : Fin 2)
    (a : Fin (I.plan.phaseSize : ℕ)) (q : I.Coord) {R : ℕ} {z : ℤ × ℤ}
    (hq : Gauges.cell I (Gauges.worldKey kind o 0) a q ∈ Fields.square R z) :
    |slabCoord I o (Output.primitiveLocation q) - z.1| ≤ R + 1 := by
  have h1 := hq.1
  simp only [Gauges.cell, meshPoint_zero_key, gauges_primitiveLocation_eq] at h1
  set X := slabCoord I o (Output.primitiveLocation q)
  have h2 : ((⌊X⌋ - z.1 : ℤ) : ℝ) ≤ R ∧ -(R : ℝ) ≤ ((⌊X⌋ - z.1 : ℤ) : ℝ) := by
    obtain ⟨h3, h4⟩ := abs_le.mp h1
    constructor
    · exact_mod_cast h4
    · exact_mod_cast h3
  have hf0 := Int.floor_le X
  have hf1 := Int.lt_floor_add_one X
  push_cast at h2
  rw [abs_le]
  constructor <;> linarith [h2.1, h2.2]

/-- The phased registration of every label of wall `j` of an origin-zero world is at column `j`. -/
theorem phasedRegistration_wall_fst (I : Run P p S) (hI : Side I) (kind : WorldKind) (o : Fin 2)
    (j K : ℤ) (a : Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) :
    (phasedRegistration I a (Gauges.worldKey kind o 0,
      Gauges.wallCopy I (Gauges.worldKey kind o 0) j, K, 0) ω).1 = j := by
  have hx : (Gauges.meshPoint I (Gauges.worldKey kind o 0)
      (phasedNominalPoint I (Gauges.worldKey kind o 0, Gauges.wallCopy I (Gauges.worldKey kind o 0) j,
        K, 0) ω)).1 = j := by
    rw [meshPoint_zero_key]
    simp only [phasedNominalPoint, Gauges.displacement, nominalOrigin_wallCopy,
      copyOrientation_wallCopy, Gauges.orientation_worldKey, R418.toPlane_add, slabCoord_add,
      offsetVector_toPlane_side I hI, slabCoord_smul, slabCoord_transverse_periods, mul_zero, add_zero,
      R418.toPlane_zsmul, slabCoord_periods, mul_one]
  change ⌈(Gauges.meshPoint I (labelWorld ((Gauges.worldKey kind o 0,
      Gauges.wallCopy I (Gauges.worldKey kind o 0) j, K, 0) : I.Λ)) _).1 - 1 / 2⌉ = j
  change ⌈(Gauges.meshPoint I (Gauges.worldKey kind o 0) _).1 - 1 / 2⌉ = j
  rw [hx]
  rw [Int.ceil_eq_iff]
  constructor <;> linarith

/-! ### The primary baseline as a world road -/

theorem phase_baselineCopy (I : Run P p S) (o : Fin 2) (ω : I.Ω) :
    Gauges.phase I (baselineCopy I o) ω = ⟨0, I.plan.phaseSize.pos⟩ := by
  have hne : (baselineCopy I o).1.2.2 ≠ RoadKind.wall := by
    simp only [baselineCopy, RoadKind.primary, RoadKind.wall]
    decide
  simp only [Gauges.phase, hne, ite_false]

theorem inputWorld_baselineCopy (I : Run P p S) (o : Fin 2) :
    Gauges.inputWorld I (baselineKey o) (baselineCopy I o) = baselineKey o := by
  unfold Gauges.inputWorld
  split_ifs <;> rfl

/-- The translation of the primary baseline: its copy's normalized origin. -/
def baselineShift (I : Run P p S) (o : Fin 2) : ℤ × ℤ :=
  Gauges.nominalOrigin I (baselineCopy I o) +
    Gauges.offsetVector I (I.periods (Gauges.copyOrientation I (baselineCopy I o)))
      ⟨0, I.plan.phaseSize.pos⟩

theorem baselineShift_eq (I : Run P p S) (o : Fin 2) :
    baselineShift I o = Gauges.copyOrigin I (baselineCopy I o) := by
  simp only [baselineShift, Gauges.nominalOrigin, offsetVector_zero, add_zero]
  have h : (baselineCopy I o).1.2.1 = ⟨0, I.plan.phaseSize.pos⟩ := rfl
  rw [h, offsetVector_zero, add_zero]

theorem slabCoord_baselineShift (I : Run P p S) (o : Fin 2) :
    slabCoord I o (toPlane (baselineShift I o)) ∈ Ico 0 1 := by
  rw [baselineShift_eq]
  have key : ∀ y : ℤ × ℤ, slabCoord I o (toPlane (Gauges.normalizedPosition I o y)) ∈ Ico 0 1 := by
    intro y
    set c := if o = 0 then (Gauges.periodCoordinates I y).1 else (Gauges.periodCoordinates I y).2
    have hn : Gauges.normalizedPosition I o y = y - ⌊c⌋ • I.periods o := rfl
    rw [hn, R418.toPlane_sub, R418.toPlane_zsmul, sub_eq_add_neg, slabCoord_add, ← neg_smul,
      slabCoord_smul, slabCoord_periods, slabCoord_toPlane]
    constructor
    · have := Int.floor_le c
      simp only [mul_one]
      linarith
    · have := Int.lt_floor_add_one c
      simp only [mul_one]
      linarith
  obtain rfl | rfl : o = 0 ∨ o = 1 := by fin_cases o <;> simp
  · exact key _
  · exact key _

theorem baselineRoad_eq_inputRoad (I : Run P p S) (o : Fin 2) (ω : I.Ω) :
    baselineRoad I o ω = World.road (inputRoad I o) (Gauges.retained I (baselineKey o)) (baselineKey o)
      (Gauges.seedCopy I (baselineCopy I o) (baselineShift I o)) (baselineShift I o) ω := by
  obtain rfl | rfl : o = 0 ∨ o = 1 := by fin_cases o <;> simp
  · simp only [baselineRoad, Gauges.road, phase_baselineCopy, Gauges.roadAtPhase,
      inputWorld_baselineCopy]
    rfl
  · simp only [baselineRoad, Gauges.road, phase_baselineCopy, Gauges.roadAtPhase,
      inputWorld_baselineCopy]
    rfl

theorem seedCopy_baseline_key (I : Run P p S) (o : Fin 2) (z : ℤ × ℤ) :
    (Gauges.seedCopy I (baselineCopy I o) z).1.1 = baselineKey o := rfl

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement
