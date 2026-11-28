/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotGeometry.WallLocality
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.SpareGeometry
public import AhlbergHoffman.Strict.R415.Closure.Defs.CostPieces
import Mathlib.Tactic

/-! # Tracked roads in the coordinates of a world

The mesh coordinates of a world are its comparison frame read from its origin; there every road is
axis-parallel (walls along the second coordinate, the improved family along the first), and the
source's `(v, B)` coordinates are `((1 − s²) m₀, m₁ + s m₀)` (`coordinates_eq_mesh`). On the tracking
event a road vertex at clock `t` is within `2 s / 1000` of the nominal point in each mesh coordinate
(`mesh_tracked`), and consecutive clocks differ by at most `6 s / 1000` (`clock_step_le`). A window
edge has clocks in its window up to that step (`windowEdge_clocks`). For a canonical wall `j` of any
world this places every vertex at `v = columnCoordinate · (1 − s²)` and `B = wallHeight + clock`, up
to `2 s / 1000` and `3 s / 1000` (`wall_vertex_coords`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotGeometry

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Closure.Improvement
open AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
  (comparisonFrame comparisonFrame_direction comparisonFrame_transverse comparisonFrame_meshPoint
    comparisonFrame_scaled_period comparisonFrame_scaled_transverse direction)

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Mesh coordinates of a world -/

/-- The mesh coordinates of world `w`: its comparison frame, from its origin. -/
def mesh (I : Run P p S) (w : WorldKey) (x : Plane) : Fin 2 → ℝ :=
  comparisonFrame I (Gauges.orientation w) ((1 / (I.n : ℝ)) • (x - toPlane (Gauges.origin w)))

theorem toPlane_zero : toPlane (0 : ℤ × ℤ) = (0 : Plane) := by
  ext i; fin_cases i <;> simp [toPlane]

theorem meshPoint_eq_mesh (I : Run P p S) (w : WorldKey) (x : Plane) :
    Gauges.meshPoint I w x = (mesh I w x 0, mesh I w x 1) := by
  have hm : Gauges.meshPoint I w x = Gauges.meshPoint I
      (Gauges.worldKey WorldKind.primary (Gauges.orientation w) 0) (x - toPlane (Gauges.origin w)) := by
    simp only [Gauges.meshPoint, Gauges.origin_worldKey, Gauges.orientation_worldKey, toPlane_zero,
      sub_zero]
  rw [hm, comparisonFrame_meshPoint]
  rfl

theorem coordinates_eq_mesh (I : Run P p S) (w : WorldKey) (x : Plane) :
    Links.coordinates I w x =
      ((1 - (I.plan.g.s : ℝ) ^ 2) * mesh I w x 0,
        mesh I w x 1 + (I.plan.g.s : ℝ) * mesh I w x 0) := by
  rw [Links.coordinates_eq_meshPoint, meshPoint_eq_mesh]

theorem s_pos' (I : Run P p S) : (0 : ℝ) < I.plan.g.s := by exact_mod_cast I.plan.g.s_pos

theorem s_lt_quarter' (I : Run P p S) : (I.plan.g.s : ℝ) < 1 / 4 := by
  have h := (Rat.cast_lt (K := ℝ)).mpr I.plan.g.s_lt
  simpa using h

theorem wallSpacing_bounds (I : Run P p S) :
    (15 : ℝ) / 16 ≤ wallSpacing I ∧ wallSpacing I ≤ 1 := by
  have h0 := s_pos' I
  have h1 := s_lt_quarter' I
  constructor <;> simp only [wallSpacing] <;> nlinarith

/-! ### Tracked roads -/

/-- **A tracked road is within `2 s / 1000` of its nominal line in each mesh coordinate.** -/
theorem mesh_tracked (I : Run P p S) (w : WorldKey) (R : ParametrizedWalk) (D V : Plane)
    (ht : ∀ u : ℝ, ‖I.plan.g.frame ((1 / (I.n : ℝ)) • (walkPoint R u - D) - R.1.2 u • V)‖ ≤
      (I.plan.g.s : ℝ) / 1000)
    (u : ℝ) (i : Fin 2) :
    |mesh I w (walkPoint R u) i - mesh I w D i -
      R.1.2 u * comparisonFrame I (Gauges.orientation w) V i| ≤ 2 * ((I.plan.g.s : ℝ) / 1000) := by
  have h := PilotReplacement.abs_comparisonFrame_le I (Gauges.orientation w)
    ((1 / (I.n : ℝ)) • (walkPoint R u - D) - R.1.2 u • V) i
  have heq : comparisonFrame I (Gauges.orientation w)
      ((1 / (I.n : ℝ)) • (walkPoint R u - D) - R.1.2 u • V) i =
      mesh I w (walkPoint R u) i - mesh I w D i -
        R.1.2 u * comparisonFrame I (Gauges.orientation w) V i := by
    simp only [mesh, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smul_sub]
    ring
  rw [heq] at h
  linarith [ht u]

/-- **Consecutive clocks of a tracked road differ by at most `6 s / 1000`.** -/
theorem clock_step_le (I : Run P p S) (hI : Side I) (w : WorldKey) (R : ParametrizedWalk)
    (D V : Plane)
    (ht : ∀ u : ℝ, ‖I.plan.g.frame ((1 / (I.n : ℝ)) • (walkPoint R u - D) - R.1.2 u • V)‖ ≤
      (I.plan.g.s : ℝ) / 1000)
    (i : Fin 2) (hV : comparisonFrame I (Gauges.orientation w) V i = 1) (k : ℤ) :
    R.1.2 ((k : ℝ) + 1) - R.1.2 k ≤ 6 * ((I.plan.g.s : ℝ) / 1000) := by
  have h0 := mesh_tracked I w R D V ht k i
  have h1 := mesh_tracked I w R D V ht ((k : ℝ) + 1) i
  rw [hV, mul_one] at h0 h1
  have hk1 : walkPoint R ((k : ℝ) + 1) = toPlane (R.1.1 (k + 1)) := by
    rw [show ((k : ℝ) + 1) = ((k + 1 : ℤ) : ℝ) by push_cast; ring, Roads.walkPoint_int]
  have hk0 : walkPoint R (k : ℝ) = toPlane (R.1.1 k) := Roads.walkPoint_int R k
  rw [hk1] at h1
  rw [hk0] at h0
  have hstep : |mesh I w (toPlane (R.1.1 (k + 1))) i - mesh I w (toPlane (R.1.1 k)) i| ≤
      2 * ((I.plan.g.s : ℝ) / 1000) := by
    have hd := PilotReplacement.abs_comparisonFrame_le I (Gauges.orientation w)
      ((1 / (I.n : ℝ)) • (toPlane (R.1.1 (k + 1)) - toPlane (R.1.1 k))) i
    have hf := PilotReplacement.norm_frame_scaled_le I hI
      (toPlane (R.1.1 (k + 1)) - toPlane (R.1.1 k))
    rw [Roads.norm_toPlane_sub_of_adj (R.2.1 k), mul_one] at hf
    have heq : comparisonFrame I (Gauges.orientation w)
        ((1 / (I.n : ℝ)) • (toPlane (R.1.1 (k + 1)) - toPlane (R.1.1 k))) i =
        mesh I w (toPlane (R.1.1 (k + 1))) i - mesh I w (toPlane (R.1.1 k)) i := by
      simp only [mesh, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smul_sub]
      ring
    rw [heq] at hd
    linarith
  have a0 := abs_le.mp h0
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp hstep
  linarith [a0.1, a0.2, a1.1, a1.2, a2.1, a2.2]

/-- The clocks of a window edge lie in the window, at the far endpoint up to one step. -/
theorem windowEdge_clocks (R : ParametrizedWalk) {a b : ℝ} (hab : a ≤ b) {e : Edge}
    (he : e ∈ Closure.windowEdges R a b) :
    ∃ k : ℤ, e.1 = s(R.1.1 k, R.1.1 (k + 1)) ∧ R.1.2 k < b ∧ a ≤ R.1.2 ((k : ℝ) + 1) := by
  obtain ⟨k, h1, h2, hk⟩ := he
  have hcut := P1.cutParameter_mono R hab
  rw [min_eq_left hcut] at h1
  rw [max_eq_right hcut] at h2
  exact ⟨k, hk, (P1.lt_cutParameter_iff R b k).mp h2, (P1.cutParameter_le_iff R a _).mp h1.le⟩

/-- An edge whose two endpoints lie in a coordinate box belongs to it. -/
theorem mem_coordBox (I : Run P p S) (w : WorldKey) {x₀ x₁ y₀ y₁ : ℝ} {e : Edge}
    {a b : ℤ × ℤ} (he : e.1 = s(a, b))
    (ha : (Links.coordinates I w (toPlane a)).1 ∈ Icc x₀ x₁ ∧
      (Links.coordinates I w (toPlane a)).2 ∈ Icc y₀ y₁)
    (hb : (Links.coordinates I w (toPlane b)).1 ∈ Icc x₀ x₁ ∧
      (Links.coordinates I w (toPlane b)).2 ∈ Icc y₀ y₁) :
    e ∈ coordBox I w x₀ x₁ y₀ y₁ := by
  intro x y hxy
  rw [he] at hxy
  rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨ha.1, ha.2, hb.1, hb.2⟩
  · exact ⟨hb.1, hb.2, ha.1, ha.2⟩

/-! ### Canonical walls -/

theorem copyDirection_wallCopy' (I : Run P p S) (w : WorldKey) (j : ℤ) :
    Recipes.Integrator.copyDirection I (Gauges.wallCopy I w j) =
      direction I (Gauges.transverse (Gauges.orientation w)) := by
  rw [Recipes.Integrator.copyDirection,
    Recipes.Integrator.LinkCoding.MomentEstimates.copyOrientation_wallCopy]
  generalize Gauges.orientation w = o
  fin_cases o <;> rfl

theorem mesh_wallDirection (I : Run P p S) (w : WorldKey) (j : ℤ) :
    comparisonFrame I (Gauges.orientation w)
      (Recipes.Integrator.copyDirection I (Gauges.wallCopy I w j)) = Pi.single 1 1 := by
  rw [copyDirection_wallCopy', comparisonFrame_transverse]

theorem originColumn_eq_mesh (I : Run P p S) (w : WorldKey) :
    Gauges.originColumn I w =
      comparisonFrame I (Gauges.orientation w) ((1 / (I.n : ℝ)) • toPlane (Gauges.origin w)) 0 := by
  have h := comparisonFrame_meshPoint I WorldKind.primary (Gauges.orientation w)
    (toPlane (Gauges.origin w))
  have h1 := congrArg Prod.fst h
  simp only [Gauges.meshPoint, Gauges.origin_worldKey, Gauges.orientation_worldKey, toPlane_zero,
    sub_zero] at h1
  exact h1

/-- **The column of a wall's displacement is its column coordinate.** -/
theorem mesh_wallDisplacement (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (w : WorldKey) (j : ℤ) (ω : I.Ω) :
    mesh I w (toPlane (Gauges.displacement I (Gauges.wallCopy I w j) ω)) 0 =
      Links.columnCoordinate I w j := by
  simp only [Gauges.displacement,
    Recipes.Integrator.LinkCoding.MomentEstimates.nominalOrigin_wallCopy,
    Recipes.Integrator.LinkCoding.MomentEstimates.copyOrientation_wallCopy,
    R418.toPlane_add, R418.toPlane_zsmul, offsetVector_toPlane' I hdiv, mesh, Links.columnCoordinate,
    originColumn_eq_mesh, smul_sub, smul_add, map_sub, map_add, map_smul, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 := comparisonFrame_scaled_period I (Gauges.orientation w)
  have h2 := comparisonFrame_scaled_transverse I (Gauges.orientation w)
  rw [map_smul] at h1 h2
  have hs0 : (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 = 0 := by simp
  have e1 := congrFun h1 0
  have e2 := congrFun h2 0
  rw [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same] at e1
  rw [Pi.smul_apply, smul_eq_mul, hs0] at e2
  simp only [mul_comm (1 / (I.n : ℝ)), mul_assoc] at e1 e2 ⊢
  rw [e1, e2]
  ring

/-- The tracking condition of a canonical wall, from the simultaneous tracking event. -/
theorem wall_tracking (I : Run P p S) (w : WorldKey) (j : ℤ) (ω : I.Ω)
    (htrack : Closure.allRoadsTrack I ω) (u : ℝ) :
    ‖I.plan.g.frame ((1 / (I.n : ℝ)) •
        (walkPoint (Links.wall I w j ω) u -
          toPlane (Gauges.displacement I (Gauges.wallCopy I w j) ω)) -
        (Links.wall I w j ω).1.2 u • Recipes.Integrator.copyDirection I (Gauges.wallCopy I w j))‖ ≤
      (I.plan.g.s : ℝ) / 1000 :=
  htrack w (Gauges.wallCopy I w j) u

/-- **Vertices of a canonical wall on the tracking event**: `v` at its column, `B` at its height
plus its clock. -/
theorem wall_vertex_coords (I : Run P p S) (hI : Side I) (w : WorldKey) (j : ℤ) (ω : I.Ω)
    (htrack : Closure.allRoadsTrack I ω) (k : ℤ) :
    |(Links.coordinates I w (toPlane ((Links.wall I w j ω).1.1 k))).1 -
        Links.columnCoordinate I w j * wallSpacing I| ≤ 2 * ((I.plan.g.s : ℝ) / 1000) ∧
      |(Links.coordinates I w (toPlane ((Links.wall I w j ω).1.1 k))).2 -
        wallHeight I w j ω - (Links.wall I w j ω).1.2 k| ≤ 3 * ((I.plan.g.s : ℝ) / 1000) := by
  have hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) := hI.phase_divisor
  set W := Links.wall I w j ω
  set D := toPlane (Gauges.displacement I (Gauges.wallCopy I w j) ω)
  have ht := wall_tracking I w j ω htrack
  have h0 := mesh_tracked I w W D _ ht k 0
  have h1 := mesh_tracked I w W D _ ht k 1
  have hs0 : (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 = 0 := by simp
  have hs1 : (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = 1 := by simp
  rw [mesh_wallDirection, Roads.walkPoint_int] at h0 h1
  rw [hs0, mul_zero, sub_zero] at h0
  rw [hs1, mul_one] at h1
  rw [mesh_wallDisplacement I hdiv] at h0
  have hh : wallHeight I w j ω = mesh I w D 1 + (I.plan.g.s : ℝ) * Links.columnCoordinate I w j := by
    simp only [wallHeight, coordinates_eq_mesh, mesh_wallDisplacement I hdiv]
    rfl
  simp only [coordinates_eq_mesh]
  rw [hh]
  have hs0 := s_pos' I
  have hs1 := s_lt_quarter' I
  have hw := wallSpacing_bounds I
  have a0 := abs_le.mp h0
  have a1 := abs_le.mp h1
  constructor
  · rw [show wallSpacing I = 1 - (I.plan.g.s : ℝ) ^ 2 from rfl] at hw ⊢
    rw [abs_le]
    constructor <;> nlinarith [a0.1, a0.2]
  · rw [abs_le]
    constructor <;> nlinarith [a0.1, a0.2, a1.1, a1.2]

/-- The clock step of a canonical wall. -/
theorem wall_clock_step (I : Run P p S) (hI : Side I) (w : WorldKey) (j : ℤ) (ω : I.Ω)
    (htrack : Closure.allRoadsTrack I ω) (k : ℤ) :
    (Links.wall I w j ω).1.2 ((k : ℝ) + 1) - (Links.wall I w j ω).1.2 k ≤
      6 * ((I.plan.g.s : ℝ) / 1000) :=
  clock_step_le I hI w _ _ _ (wall_tracking I w j ω htrack) 1
    (by rw [mesh_wallDirection]; simp) k

/-- **The edges of a wall window lie within one unit beyond the window, in the wall's column.** -/
theorem wallWindow_coords (I : Run P p S) (hI : Side I) (w : WorldKey) (j : ℤ) (ω : I.Ω)
    (htrack : Closure.allRoadsTrack I ω) {a b : ℝ} (hab : a ≤ b) {e : Edge}
    (he : e ∈ Closure.windowEdges (Links.wall I w j ω) a b) :
    ∃ x y : ℤ × ℤ, e.1 = s(x, y) ∧ ∀ z ∈ ({x, y} : Set (ℤ × ℤ)),
      |(Links.coordinates I w (toPlane z)).1 - Links.columnCoordinate I w j * wallSpacing I| ≤
        2 * ((I.plan.g.s : ℝ) / 1000) ∧
      a - 9 * ((I.plan.g.s : ℝ) / 1000) ≤
        (Links.coordinates I w (toPlane z)).2 - wallHeight I w j ω ∧
      (Links.coordinates I w (toPlane z)).2 - wallHeight I w j ω ≤
        b + 9 * ((I.plan.g.s : ℝ) / 1000) := by
  obtain ⟨k, hk, hkb, hka⟩ := windowEdge_clocks _ hab he
  have hstep := wall_clock_step I hI w j ω htrack k
  have hmono := P1.clock_monotone (Links.wall I w j ω)
    (show (k : ℝ) ≤ (k : ℝ) + 1 by linarith)
  refine ⟨_, _, hk, fun z hz => ?_⟩
  rcases hz with rfl | hz
  · obtain ⟨c0, c1⟩ := wall_vertex_coords I hI w j ω htrack k
    refine ⟨c0, ?_, ?_⟩ <;> have := abs_le.mp c1 <;> linarith [this.1, this.2]
  · rw [Set.mem_singleton_iff] at hz
    subst hz
    obtain ⟨c0, c1⟩ := wall_vertex_coords I hI w j ω htrack (k + 1)
    have hk1 : ((k + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hk1] at c1
    refine ⟨c0, ?_, ?_⟩ <;> have := abs_le.mp c1 <;> linarith [this.1, this.2]

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotGeometry
