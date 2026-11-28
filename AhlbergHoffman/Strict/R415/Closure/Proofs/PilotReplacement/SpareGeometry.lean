/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Improvement.Localized
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Side
public import AhlbergHoffman.Strict.R415.Recipes.Output.Foreign
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.TubeCoordinates
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.LocalRoadRecords
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.WallGeometry
import Mathlib.Tactic

/-! # Spare-role coordinates near a slab

Deterministic geometry of the slab supports of `Recipes/Output/Foreign.lean`: the slab coordinate of
an origin-zero world is the first `comparisonFrame` coordinate; the roles of the spare completion's
coordinates are `spare`; and the coordinates read by the spare road's window records, by the spare
box and by the phased spare gauges lie in `slotSupport … Role.spare j` for a structural radius.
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

/-! ### The slab coordinate -/

/-- The slab coordinate (first coordinate of the comparison frame of orientation `o`, scaled). -/
abbrev slabCoord (I : Run P p S) (o : Fin 2) (x : Plane) : ℝ :=
  comparisonFrame I o ((1 / (I.n : ℝ)) • x) 0

/-- The transverse coordinate of orientation `o`, scaled. -/
abbrev transCoord (I : Run P p S) (o : Fin 2) (x : Plane) : ℝ :=
  comparisonFrame I o ((1 / (I.n : ℝ)) • x) 1

theorem slabCoord_add (I : Run P p S) (o : Fin 2) (x y : Plane) :
    slabCoord I o (x + y) = slabCoord I o x + slabCoord I o y := by
  simp only [slabCoord, smul_add, map_add, Pi.add_apply]

theorem transCoord_add (I : Run P p S) (o : Fin 2) (x y : Plane) :
    transCoord I o (x + y) = transCoord I o x + transCoord I o y := by
  simp only [transCoord, smul_add, map_add, Pi.add_apply]

theorem slabCoord_smul (I : Run P p S) (o : Fin 2) (c : ℝ) (x : Plane) :
    slabCoord I o (c • x) = c * slabCoord I o x := by
  simp only [slabCoord, smul_comm (1 / (I.n : ℝ)) c x, map_smul, Pi.smul_apply, smul_eq_mul]

theorem transCoord_smul (I : Run P p S) (o : Fin 2) (c : ℝ) (x : Plane) :
    transCoord I o (c • x) = c * transCoord I o x := by
  simp only [transCoord, smul_comm (1 / (I.n : ℝ)) c x, map_smul, Pi.smul_apply, smul_eq_mul]

theorem meshPoint_zero_key (I : Run P p S) (kind : WorldKind) (o : Fin 2) (x : Plane) :
    Gauges.meshPoint I (Gauges.worldKey kind o 0) x = (slabCoord I o x, transCoord I o x) :=
  comparisonFrame_meshPoint I kind o x

theorem slab_eq_slabCoord (I : Run P p S) (o : Fin 2) (q : I.Coord) :
    slab I o q = slabCoord I o (Output.primitiveLocation q) := by
  simp only [slab, meshCoords, meshPoint_zero_key]

theorem slabCoord_periods (I : Run P p S) (o : Fin 2) :
    slabCoord I o (toPlane (I.periods o)) = 1 := by
  have hn : (I.n : ℝ) ≠ 0 := by positivity
  simp only [slabCoord, periods_toPlane, smul_smul, one_div, inv_mul_cancel₀ hn, one_smul,
    comparisonFrame_direction, Pi.single_eq_same]

theorem slabCoord_zsmul_periods (I : Run P p S) (o : Fin 2) (c : ℤ) :
    slabCoord I o (toPlane (c • I.periods o)) = c := by
  rw [R418.toPlane_zsmul, slabCoord_smul, slabCoord_periods, mul_one]

/-- The frame of a scaled lattice displacement is short (`Side.fine`). -/
theorem norm_frame_scaled_le (I : Run P p S) (hI : Side I) (d : Plane) :
    ‖I.plan.g.frame ((1 / (I.n : ℝ)) • d)‖ ≤ (I.plan.g.s : ℝ) / 1000 * ‖d‖ := by
  have hn : (0 : ℝ) < I.n := by positivity
  have hop := (I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ)).le_opNorm ((1 / (I.n : ℝ)) • d)
  have hf := hI.fine
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hn)] at hop
  have h1 : ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ * (1 / (I.n : ℝ) * ‖d‖) =
      ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ / (I.n : ℝ) * ‖d‖ := by ring
  have h2 := mul_le_mul_of_nonneg_right hf (norm_nonneg d)
  calc ‖I.plan.g.frame ((1 / (I.n : ℝ)) • d)‖
      = ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ)) ((1 / (I.n : ℝ)) • d)‖ := rfl
    _ ≤ _ := hop
    _ = _ := h1
    _ ≤ _ := h2

/-- A coordinate of the comparison frame is controlled by the frame. -/
theorem abs_comparisonFrame_le (I : Run P p S) (o : Fin 2) (x : Plane) (i : Fin 2) :
    |comparisonFrame I o x i| ≤ 2 * ‖I.plan.g.frame x‖ := by
  have h := (norm_le_pi_norm (comparisonFrame I o x) i).trans (norm_comparisonFrame_le I o x)
  simpa only [Real.norm_eq_abs] using h

/-- The slab coordinate of a point of the radius-10 tube of a window is within `20` of the window. -/
theorem slabCoord_of_tube (I : Run P p S) (o : Fin 2) {a b : ℝ} {x : Plane}
    (hx : (1 / (I.n : ℝ)) • x ∈ localityTube I (direction I o) a b) :
    ∃ t ∈ Icc a b, |slabCoord I o x - t| ≤ 20 := by
  obtain ⟨t, ht, hb⟩ := hx
  refine ⟨t, ht, ?_⟩
  have h := abs_comparisonFrame_le I o ((1 / (I.n : ℝ)) • x - t • direction I o) 0
  have hd : comparisonFrame I o ((1 / (I.n : ℝ)) • x - t • direction I o) 0 = slabCoord I o x - t := by
    simp only [slabCoord, map_sub, map_smul, comparisonFrame_direction, Pi.sub_apply, Pi.smul_apply,
      Pi.single_eq_same, smul_eq_mul, mul_one]
  rw [hd] at h
  linarith

/-! ### Roles of the spare completion's coordinates -/

theorem spareKey_fst (o : Fin 2) : (spareKey o).1 = WorldKind.spareBaseline := rfl

theorem roleOfKind_spareBaseline : roleOfKind WorldKind.spareBaseline = Role.spare := by
  decide

theorem retainedRegion_spareKey (I : Run P p S) (o : Fin 2) :
    Gauges.retainedRegion I (spareKey o) =
      {x | |transCoord I o x - 10 * (I.plan.g.s : ℝ)| ≤ 4 * ((I.plan.g.s : ℝ) / 1000)} := by
  have h1 : (spareKey o).1 ≠ WorldKind.primary := by rw [spareKey_fst]; decide
  have h2 : (spareKey o).1 = WorldKind.spare ∨ (spareKey o).1 = WorldKind.spareBaseline :=
    Or.inr (spareKey_fst o)
  simp only [Gauges.retainedRegion, h1, h2, ite_false, ite_true]
  ext x
  simp only [Set.mem_ofPred_eq, spareKey, meshPoint_zero_key]

theorem edgeMidpoint_mk (x y : ℤ × ℤ) (h : grid.Adj x y) :
    Output.edgeMidpoint (⟨s(x, y), h⟩ : Edge) = (1 / 2 : ℝ) • (toPlane x + toPlane y) := by
  simp only [Output.edgeMidpoint, Sym2.lift_mk]

/-- Every edge is an unordered pair of adjacent lattice points. -/
theorem edge_exists_mk (e : Edge) : ∃ x y : ℤ × ℤ, e.1 = s(x, y) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h x y => exact ⟨x, y, rfl⟩

theorem edgeMidpoint_eq (e : Edge) {x y : ℤ × ℤ} (h : e.1 = s(x, y)) :
    Output.edgeMidpoint e = (1 / 2 : ℝ) • (toPlane x + toPlane y) := by
  simp only [Output.edgeMidpoint, h, Sym2.lift_mk]

/-- A retained original weight of the spare completion lies on the spare side (`B ≥ 6s`). -/
theorem roleOf_original_spare (I : Run P p S) (o : Fin 2) {e : Edge}
    (he : e ∈ Gauges.retained I (spareKey o)) :
    roleOf I o (.inl (none, e)) = Role.spare := by
  obtain ⟨x, y, hxy⟩ := edge_exists_mk e
  obtain ⟨hx0, hy0⟩ := he x y hxy
  rw [retainedRegion_spareKey] at hx0 hy0
  have hx : |transCoord I o (toPlane x) - 10 * (I.plan.g.s : ℝ)| ≤ 4 * ((I.plan.g.s : ℝ) / 1000) :=
    hx0
  have hy : |transCoord I o (toPlane y) - 10 * (I.plan.g.s : ℝ)| ≤ 4 * ((I.plan.g.s : ℝ) / 1000) :=
    hy0
  have hs : (0 : ℝ) < I.plan.g.s := by exact_mod_cast I.plan.g.s_pos
  have hmid : transCoord I o (Output.edgeMidpoint e) =
      (1 / 2 : ℝ) * (transCoord I o (toPlane x) + transCoord I o (toPlane y)) := by
    rw [edgeMidpoint_eq e hxy, transCoord_smul, transCoord_add]
  have hx' := (abs_le.mp hx).1
  have hy' := (abs_le.mp hy).1
  have hge : ¬ transCoord I o (Output.edgeMidpoint e) < 6 * (I.plan.g.s : ℝ) := by
    rw [hmid]
    exact not_lt.mpr (by nlinarith)
  simp only [roleOf, primitiveKey, Output.primitiveLocation, meshCoords, meshPoint_zero_key]
  simp only [transCoord] at hge
  simp only [hge, ite_false]

theorem roleOf_envCoord_spare (I : Run P p S) (o : Fin 2) (e : Edge) :
    roleOf I o (World.environmentCoordinate (Gauges.retained I (spareKey o)) (spareKey o) e) =
      Role.spare := by
  by_cases he : e ∈ Gauges.retained I (spareKey o)
  · have hc : World.environmentCoordinate (U := I.U) (d := I.periods) (m := I.plan.phaseSize)
        (Gauges.retained I (spareKey o)) (spareKey o) e = .inl (none, e) := by
      simp only [World.environmentCoordinate, he, ite_true]
    rw [hc]
    exact roleOf_original_spare I o he
  · have hc : World.environmentCoordinate (U := I.U) (d := I.periods) (m := I.plan.phaseSize)
        (Gauges.retained I (spareKey o)) (spareKey o) e = .inl (some (spareKey o), e) := by
      simp only [World.environmentCoordinate, he, ite_false]
    rw [hc]
    simp only [roleOf, primitiveKey, spareKey_fst, roleOfKind_spareBaseline]

theorem roleOf_seed_spare (I : Run P p S) (o : Fin 2) (r : RoadCopy I.periods I.plan.phaseSize)
    (hr : r.1.1 = spareKey o) (i : I.U.Index) :
    roleOf I o (.inr (.inl (r, i))) = Role.spare := by
  simp only [roleOf, primitiveKey, hr, spareKey_fst, roleOfKind_spareBaseline]

theorem roleOf_phase_spare (I : Run P p S) (o : Fin 2) (x : ℤ × ℤ) :
    roleOf I o (.inr (.inr (spareKey o, x))) = Role.spare := by
  simp only [roleOf, primitiveKey, spareKey_fst, roleOfKind_spareBaseline]

/-- Both spare completions have spare role; their retained bands are equal. -/
theorem roleOf_envCoord_spareEither (I : Run P p S) (o : Fin 2) (w : WorldKey)
    (hw : w = spareKey o ∨ w = spareComparisonKey o) (e : Edge) :
    roleOf I o (World.environmentCoordinate (Gauges.retained I w) w e) = Role.spare := by
  rcases hw with rfl | rfl
  · exact roleOf_envCoord_spare I o e
  · by_cases he : e ∈ Gauges.retained I (spareComparisonKey o)
    · simp only [World.environmentCoordinate, he, ite_true]
      apply roleOf_original_spare I o
      exact he
    · simp only [World.environmentCoordinate, he, ite_false]
      simp [roleOf, primitiveKey, spareComparisonKey, Gauges.worldKey, roleOfKind,
        WorldKind.spare, WorldKind.primary, WorldKind.primaryBaseline]

theorem roleOf_seed_spareEither (I : Run P p S) (o : Fin 2)
    (r : RoadCopy I.periods I.plan.phaseSize)
    (hr : r.1.1 = spareKey o ∨ r.1.1 = spareComparisonKey o) (i : I.U.Index) :
    roleOf I o (.inr (.inl (r, i))) = Role.spare := by
  rcases hr with hr | hr
  · exact roleOf_seed_spare I o r hr i
  · simp [roleOf, primitiveKey, hr, spareComparisonKey, Gauges.worldKey, roleOfKind,
      WorldKind.spare, WorldKind.primary, WorldKind.primaryBaseline]

/-! ### Locations -/

theorem gauges_primitiveLocation_eq (I : Run P p S) (q : I.Coord) :
    Gauges.primitiveLocation I q = Output.primitiveLocation q := by
  rcases q with ⟨w, e⟩ | (⟨r, i⟩ | ⟨w, x⟩)
  · obtain ⟨x, y, hxy⟩ := edge_exists_mk e
    simp only [Gauges.primitiveLocation, Output.primitiveLocation, edgeMidpoint_eq e hxy, hxy,
      Sym2.lift_mk]
  · rfl
  · rfl

/-! ### Slab bounds -/

theorem s_lt_quarter (I : Run P p S) : (I.plan.g.s : ℝ) < 1 / 4 := by
  have h : ((I.plan.g.s : ℚ) : ℝ) < ((1 / 4 : ℚ) : ℝ) := Rat.cast_lt.mpr I.plan.g.s_lt
  norm_num at h
  exact h

theorem s_pos (I : Run P p S) : (0 : ℝ) < I.plan.g.s := by exact_mod_cast I.plan.g.s_pos

/-- The slab coordinate of a translated edge of the radius-10 tube of a window. -/
theorem slabCoord_edge_of_tube (I : Run P p S) (hI : Side I) (o : Fin 2) {a b : ℝ} {e : Edge}
    (he : e ∈ localityEdges I (direction I o) a b) (z : ℤ × ℤ) :
    ∃ t ∈ Icc a b, |slabCoord I o (Output.edgeMidpoint (Bridge.edgeShift z e)) -
      slabCoord I o (toPlane z) - t| ≤ 21 := by
  obtain ⟨x, y, hxy, θ, ht⟩ := he
  obtain ⟨t, htab, htb⟩ := slabCoord_of_tube I o ht
  refine ⟨t, htab, ?_⟩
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

/-- The slab coordinate of a translated private input of the radius-10 tube of a window. -/
theorem slabCoord_private_of_tube (I : Run P p S) (o : Fin 2) {a b : ℝ} {i : I.U.Index}
    (hi : i ∈ localityPrivate I (direction I o) a b) (z : ℤ × ℤ) :
    ∃ t ∈ Icc a b, |slabCoord I o (I.U.location (I.U.shift z i)) -
      slabCoord I o (toPlane z) - t| ≤ 20 := by
  obtain ⟨t, htab, htb⟩ := slabCoord_of_tube I o hi
  refine ⟨t, htab, ?_⟩
  rw [I.U.location_shift, slabCoord_add]
  have := abs_le.mp htb
  rw [abs_le]
  constructor <;> linarith

theorem envCoord_location (I : Run P p S) (T : Set Edge) (w : WorldKey) (e : Edge) :
    Output.primitiveLocation (World.environmentCoordinate (U := I.U) (d := I.periods)
      (m := I.plan.phaseSize) T w e) = Output.edgeMidpoint e := by
  by_cases he : e ∈ T <;> simp only [World.environmentCoordinate, he, ite_true, ite_false,
    Output.primitiveLocation]

theorem envCoord_mem_slotSupport (I : Run P p S) (o : Fin 2) (j : ℤ) {ρ : ℝ} {e : Edge}
    (hslab : |slabCoord I o (Output.edgeMidpoint e) - j| ≤ ρ) :
    World.environmentCoordinate (Gauges.retained I (spareKey o)) (spareKey o) e ∈
      slotSupport I o ρ Role.spare j := by
  refine ⟨roleOf_envCoord_spare I o e, ?_⟩
  rw [slab_eq_slabCoord, envCoord_location]
  exact hslab

theorem seed_mem_slotSupport (I : Run P p S) (o : Fin 2) (j : ℤ) {ρ : ℝ}
    (r : RoadCopy I.periods I.plan.phaseSize) (hr : r.1.1 = spareKey o) (i : I.U.Index)
    (hslab : |slabCoord I o (I.U.location i) - j| ≤ ρ) :
    (.inr (.inl (r, i)) : I.Coord) ∈ slotSupport I o ρ Role.spare j := by
  refine ⟨roleOf_seed_spare I o r hr i, ?_⟩
  rw [slab_eq_slabCoord]
  exact hslab

theorem phase_mem_slotSupport (I : Run P p S) (o : Fin 2) (j : ℤ) {ρ : ℝ} (x : ℤ × ℤ)
    (hslab : |slabCoord I o (toPlane x) - j| ≤ ρ) :
    (.inr (.inr (spareKey o, x)) : I.Coord) ∈ slotSupport I o ρ Role.spare j := by
  refine ⟨roleOf_phase_spare I o x, ?_⟩
  rw [slab_eq_slabCoord]
  exact hslab

theorem phase_mem_slotSupport_comparison (I : Run P p S) (o : Fin 2) (j : ℤ)
    {ρ : ℝ} (x : ℤ × ℤ) (hslab : |slabCoord I o (toPlane x) - j| ≤ ρ) :
    (.inr (.inr (spareComparisonKey o, x)) : I.Coord) ∈ slotSupport I o ρ Role.spare j := by
  refine ⟨?_, ?_⟩
  · simp [roleOf, primitiveKey, spareComparisonKey, Gauges.worldKey, roleOfKind,
      WorldKind.spare, WorldKind.primary, WorldKind.primaryBaseline]
  · rw [slab_eq_slabCoord]
    exact hslab

/-- The first `(v, B)` coordinate of the spare completion is `a₀` times the slab coordinate. -/
theorem coordinates_spareKey_fst (I : Run P p S) (o : Fin 2) (x : Plane) :
    (Links.coordinates I (spareKey o) x).1 = (1 - (I.plan.g.s : ℝ)^2) * slabCoord I o x := by
  have hd := ne_of_gt (geometry_d_pos I)
  have h0 : toPlane (0 : ℤ × ℤ) = (0 : Plane) := by ext i; fin_cases i <;> simp [toPlane]
  have hm := meshPoint_zero_origin I WorldKind.spareBaseline o x
  rw [meshPoint_zero_key] at hm
  have hs : slabCoord I o x = networkFrame I.plan.g ((1 / (I.n : ℝ)) • x) o := congrArg Prod.fst hm
  rw [hs]
  simp only [Links.coordinates, spareKey, Gauges.origin_worldKey, Gauges.orientation_worldKey, h0,
    sub_zero]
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

/-- Edges of the spare box of period `k` lie within `4` slabs of `k`. -/
theorem slabCoord_of_spareBox (I : Run P p S) (o : Fin 2) (k : ℤ) {e : Edge}
    (he : e ∈ spareBox I o k) : |slabCoord I o (Output.edgeMidpoint e) - k| ≤ 4 := by
  obtain ⟨x, y, hxy⟩ := edge_exists_mk e
  obtain ⟨hx1, -, hy1, -⟩ := he x y hxy
  have hd := geometry_d_pos I
  rw [coordinates_spareKey_fst] at hx1 hy1
  simp only [wallSpacing] at hx1 hy1
  have hxl : (k : ℝ) - 3 ≤ slabCoord I o (toPlane x) := by
    by_contra hc
    push Not at hc
    nlinarith [hx1.1]
  have hxu : slabCoord I o (toPlane x) ≤ (k : ℝ) + 4 := by
    by_contra hc
    push Not at hc
    nlinarith [hx1.2]
  have hyl : (k : ℝ) - 3 ≤ slabCoord I o (toPlane y) := by
    by_contra hc
    push Not at hc
    nlinarith [hy1.1]
  have hyu : slabCoord I o (toPlane y) ≤ (k : ℝ) + 4 := by
    by_contra hc
    push Not at hc
    nlinarith [hy1.2]
  rw [edgeMidpoint_eq e hxy, slabCoord_smul, slabCoord_add, abs_le]
  constructor <;> linarith

/-- A coordinate in the conditioning cell window of mesh `a` around `z` lies within `R + 1` slabs of
`z.1` (for the spare completion's mesh). -/
theorem slabCoord_of_cell (I : Run P p S) (o : Fin 2) (a : Fin (I.plan.phaseSize : ℕ))
    (q : I.Coord) {R : ℕ} {z : ℤ × ℤ} (hq : Gauges.cell I (spareKey o) a q ∈ Fields.square R z) :
    |slabCoord I o (Output.primitiveLocation q) - z.1| ≤ R + 1 := by
  have h1 := hq.1
  simp only [Gauges.cell, spareKey, meshPoint_zero_key, gauges_primitiveLocation_eq] at h1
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

/-- The phase key of a canonical wall of the spare completion sits at its column. -/
theorem slabCoord_wallCopy (I : Run P p S) (o : Fin 2) (c : ℤ) :
    slabCoord I o (toPlane (Gauges.copyOrigin I (Gauges.wallCopy I (spareKey o) c))) = c := by
  rw [copyOrigin_wallCopy, spareKey, Gauges.orientation_worldKey, slabCoord_zsmul_periods]

theorem slabCoord_wallCopy_comparison (I : Run P p S) (o : Fin 2) (c : ℤ) :
    slabCoord I o (toPlane (Gauges.copyOrigin I (Gauges.wallCopy I (spareComparisonKey o) c))) = c :=
  slabCoord_wallCopy I o c

/-- The slab coordinate in terms of the period coordinates. -/
theorem slabCoord_toPlane (I : Run P p S) (o : Fin 2) (y : ℤ × ℤ) :
    slabCoord I o (toPlane y) =
      if o = 0 then (Gauges.periodCoordinates I y).1 else (Gauges.periodCoordinates I y).2 := by
  have hm := meshPoint_zero_origin I WorldKind.primary o (toPlane y)
  rw [meshPoint_zero_key] at hm
  have hs := congrArg Prod.fst hm
  simp only at hs
  rw [hs]
  fin_cases o <;> rfl

/-- The spare road's translation (its copy's normalized origin) has slab coordinate in `[0, 1)`. -/
theorem slabCoord_spareOrigin (I : Run P p S) (o : Fin 2) :
    slabCoord I o (toPlane (Gauges.copyOrigin I (spareCopy I o))) ∈ Ico 0 1 := by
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
  fin_cases o
  · exact key _
  · exact key _

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement
