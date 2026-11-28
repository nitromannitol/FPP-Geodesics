/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotGeometry.TrackedRoads
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.SpareGauge
import Mathlib.Tactic

/-! # Read edges of the link, cut and spare costs lie in their boxes

On the tracking event:
* a wall window of nominal heights `[a, b]` has its vertices at the wall's column and at heights in
  `[a, b]` up to `9 s / 1000` (`wallWindow_coords`);
* a crossing edge has both endpoints within one lattice unit of a point of the crossing's band and
  strip (`crossingEdge_endpoints`), hence within `3 s / 1000` of them in `(v, B)`;
* the spare road is the improved road through its normalized origin, at height `10 s`.
Every box exceeds these sets by at least one unit.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotGeometry

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Closure.Improvement
open AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
  (comparisonFrame comparisonFrame_direction comparisonFrame_transverse comparisonFrame_scaled_period
    comparisonFrame_scaled_transverse direction)

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Nearby points -/

theorem coordinates_near (I : Run P p S) (hI : Side I) (w : WorldKey) {x q : Plane}
    (h : ‖x - q‖ ≤ 1) :
    |(Links.coordinates I w x).1 - (Links.coordinates I w q).1| ≤ 2 * ((I.plan.g.s : ℝ) / 1000) ∧
      |(Links.coordinates I w x).2 - (Links.coordinates I w q).2| ≤
        3 * ((I.plan.g.s : ℝ) / 1000) := by
  have hs0 := s_pos' I
  have hs1 := s_lt_quarter' I
  have hm (i : Fin 2) : |mesh I w x i - mesh I w q i| ≤ 2 * ((I.plan.g.s : ℝ) / 1000) := by
    have hd := PilotReplacement.abs_comparisonFrame_le I (Gauges.orientation w)
      ((1 / (I.n : ℝ)) • (x - q)) i
    have hf := PilotReplacement.norm_frame_scaled_le I hI (x - q)
    have heq : comparisonFrame I (Gauges.orientation w) ((1 / (I.n : ℝ)) • (x - q)) i =
        mesh I w x i - mesh I w q i := by
      simp only [mesh, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smul_sub]
      ring
    rw [heq] at hd
    have hf' : ‖I.plan.g.frame ((1 / (I.n : ℝ)) • (x - q))‖ ≤ (I.plan.g.s : ℝ) / 1000 :=
      hf.trans (mul_le_of_le_one_right (div_nonneg hs0.le (by norm_num)) h)
    linarith
  have h1s : 0 < 1 - (I.plan.g.s : ℝ) ^ 2 :=
    sub_pos.mpr (pow_lt_one₀ hs0.le (hs1.trans (by norm_num)) two_ne_zero)
  have h1s' : 1 - (I.plan.g.s : ℝ) ^ 2 ≤ 1 := by linarith only [sq_nonneg (I.plan.g.s : ℝ)]
  simp only [coordinates_eq_mesh]
  constructor
  · rw [show (1 - (I.plan.g.s : ℝ) ^ 2) * mesh I w x 0 - (1 - (I.plan.g.s : ℝ) ^ 2) * mesh I w q 0 =
      (1 - (I.plan.g.s : ℝ) ^ 2) * (mesh I w x 0 - mesh I w q 0) by ring, abs_mul,
      abs_of_pos h1s]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1s').trans (hm 0)
  · rw [show mesh I w x 1 + (I.plan.g.s : ℝ) * mesh I w x 0 -
      (mesh I w q 1 + (I.plan.g.s : ℝ) * mesh I w q 0) =
      (mesh I w x 1 - mesh I w q 1) + (I.plan.g.s : ℝ) * (mesh I w x 0 - mesh I w q 0) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hs0]
    have h2 := mul_le_mul_of_nonneg_left (hm 0) hs0.le
    have h3 := mul_le_mul_of_nonneg_left hs1.le hs0.le
    linarith only [hm 1, h2, h3, hs0]

/-- Both endpoints of a crossing edge are within one unit of a segment start point. -/
theorem crossingEdge_endpoints : ∀ {x y : MetricGraphPoint} (path : MetricGraphWalk x y)
    (e : Edge), e ∈ Closure.crossingEdges path →
      ∃ a b : ℤ × ℤ, e.1 = s(a, b) ∧ ∃ i : Fin (Links.segments path).length,
        ‖toPlane a - Links.segmentPoint ((Links.segments path).get i) 0‖ ≤ 1 ∧
        ‖toPlane b - Links.segmentPoint ((Links.segments path).get i) 0‖ ≤ 1
  | _, _, .nil _, e, he => by simp [Closure.crossingEdges] at he
  | x, _, .cons step tail, e, he => by
    rcases he with he | he
    · by_cases hf : step.startFraction = step.endFraction
      · simp [hf] at he
      · simp only [hf, ite_false, Set.mem_singleton_iff] at he
        subst he
        have hseg : Links.segmentPoint ((Links.segments (MetricGraphWalk.cons step tail)).get
            ⟨0, by simp [Links.segments]⟩) 0 = x.val := by
          simp [Links.segments, Links.segmentPoint]
        have hadj := Roads.norm_toPlane_sub_of_adj step.adjacent
        have hf0 := step.startFraction.2.1
        have hf1 := step.startFraction.2.2
        refine ⟨step.startVertex, step.endVertex, rfl, ⟨0, by simp [Links.segments]⟩, ?_, ?_⟩
        · rw [hseg, step.start_eq]
          have : toPlane step.startVertex - ((1 - (step.startFraction : ℝ)) • toPlane step.startVertex +
              (step.startFraction : ℝ) • toPlane step.endVertex) =
              (step.startFraction : ℝ) • (toPlane step.startVertex - toPlane step.endVertex) := by
            module
          rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg hf0, norm_sub_rev, hadj, mul_one]
          exact hf1
        · rw [hseg, step.start_eq]
          have : toPlane step.endVertex - ((1 - (step.startFraction : ℝ)) • toPlane step.startVertex +
              (step.startFraction : ℝ) • toPlane step.endVertex) =
              (1 - (step.startFraction : ℝ)) • (toPlane step.endVertex - toPlane step.startVertex) := by
            module
          rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), hadj, mul_one]
          linarith
    · obtain ⟨a, b, hab, i, h1, h2⟩ := crossingEdge_endpoints tail e he
      refine ⟨a, b, hab, ⟨i.val + 1, by simp [Links.segments]⟩, ?_, ?_⟩
      · simpa [Links.segments] using h1
      · simpa [Links.segments] using h2

/-! ### Links -/

/-- **The read edges of a link cost lie in its box.** -/
theorem linkCostEdges_subset_linkBox (I : Run P p S) (hI : Side I) (w : WorldKey) (j : ℤ)
    (row : ℝ) (ω : I.Ω) (htrack : Closure.allRoadsTrack I ω) :
    Closure.linkCostEdges I w j row ω ⊆ linkBox I w j row := by
  have hs0 := s_pos' I
  have hs1 := s_lt_quarter' I
  have hw := wallSpacing_bounds I
  have hw0 : (0 : ℝ) ≤ wallSpacing I := le_trans (by norm_num) hw.1
  intro e he
  rcases he with he | ⟨c, hc⟩
  · obtain ⟨b, hb⟩ := Set.mem_iUnion.mp he
    have hab : row - 2 - wallHeight I w (j + b.val) ω ≤ row + 2 - wallHeight I w (j + b.val) ω := by
      linarith
    obtain ⟨x, y, hxy, hz⟩ := wallWindow_coords I hI w (j + b.val) ω htrack hab hb
    have hcol : Links.columnCoordinate I w (j + b.val) =
        Links.columnCoordinate I w j + (b.val : ℝ) := by
      simp only [Links.columnCoordinate]; push_cast; ring
    have hb0 : (0 : ℝ) ≤ (b.val : ℝ) := Nat.cast_nonneg _
    have hb1 : (b.val : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp b.isLt
    have hzbox (z : ℤ × ℤ) (hzm : z ∈ ({x, y} : Set (ℤ × ℤ))) :
        (Links.coordinates I w (toPlane z)).1 ∈ Icc ((Links.columnCoordinate I w j - 3) * wallSpacing I)
          ((Links.columnCoordinate I w j + 4) * wallSpacing I) ∧
        (Links.coordinates I w (toPlane z)).2 ∈ Icc (row - 3) (row + 3) := by
      obtain ⟨c0, c1, c2⟩ := hz z hzm
      rw [hcol] at c0
      have a0 := abs_le.mp c0
      refine ⟨⟨by linarith only [a0.1, mul_nonneg hb0 hw0, hw.1, hs1],
        by linarith only [a0.2, mul_le_mul_of_nonneg_right hb1 hw0, hw.1, hs1]⟩, ⟨by linarith, by linarith⟩⟩
    exact mem_coordBox I w hxy (hzbox x (Or.inl rfl)) (hzbox y (Or.inr rfl))
  · obtain ⟨x, y, hxy, i, h1, h2⟩ := crossingEdge_endpoints c.path e hc
    have hst := c.strip i 0
    have hbd := abs_le.mp (c.band i 0)
    have hzbox (z : ℤ × ℤ)
        (hz : ‖toPlane z - Links.segmentPoint ((Links.segments c.path).get i) 0‖ ≤ 1) :
        (Links.coordinates I w (toPlane z)).1 ∈ Icc ((Links.columnCoordinate I w j - 3) * wallSpacing I)
          ((Links.columnCoordinate I w j + 4) * wallSpacing I) ∧
        (Links.coordinates I w (toPlane z)).2 ∈ Icc (row - 3) (row + 3) := by
      obtain ⟨d0, d1⟩ := coordinates_near I hI w hz
      have a0 := abs_le.mp d0
      have a1 := abs_le.mp d1
      simp only [wallSpacing] at hw ⊢
      refine ⟨⟨by linarith only [hst.1, a0.1, hw.1, hs0, hs1],
          by linarith only [hst.2, a0.2, hw.1, hs0, hs1]⟩,
        ⟨by linarith [hbd.1, a1.1], by linarith [hbd.2, a1.2]⟩⟩
    exact mem_coordBox I w hxy (hzbox x h1) (hzbox y h2)

/-! ### Cuts -/

theorem columnCoordinate_primaryKey' (I : Run P p S) (o : Fin 2) (j : ℤ) :
    Links.columnCoordinate I (primaryKey o) j = j :=
  Links.columnCoordinate_worldKey_zero I WorldKind.primary o j

/-- **The read edges of a cut lie in its box.** -/
theorem cutEdges_subset_cutBox (I : Run P p S) (hI : Side I) (o : Fin 2) (i : ℤ) (ω : I.Ω)
    (htrack : Closure.allRoadsTrack I ω) :
    Closure.windowEdges (primaryWall I o i ω)
        ((i : ℝ) * Recipes.Primary.slope I - 2 - wallHeight I (primaryKey o) i ω)
        ((i : ℝ) * Recipes.Primary.slope I + 2 - wallHeight I (primaryKey o) i ω) ⊆
      cutBox I (primaryKey o) i := by
  have hs0 := s_pos' I
  have hs1 := s_lt_quarter' I
  have hw := wallSpacing_bounds I
  intro e he
  have hab : (i : ℝ) * Recipes.Primary.slope I - 2 - wallHeight I (primaryKey o) i ω ≤
      (i : ℝ) * Recipes.Primary.slope I + 2 - wallHeight I (primaryKey o) i ω := by linarith
  obtain ⟨x, y, hxy, hz⟩ := wallWindow_coords I hI (primaryKey o) i ω htrack hab he
  have hzbox (z : ℤ × ℤ) (hzm : z ∈ ({x, y} : Set (ℤ × ℤ))) :
      (Links.coordinates I (primaryKey o) (toPlane z)).1 ∈
        Icc ((Links.columnCoordinate I (primaryKey o) i - 3) * wallSpacing I)
          ((Links.columnCoordinate I (primaryKey o) i + 3) * wallSpacing I) ∧
      (Links.coordinates I (primaryKey o) (toPlane z)).2 ∈
        Icc (Links.columnCoordinate I (primaryKey o) i * (I.plan.g.s : ℝ) - 3)
          (Links.columnCoordinate I (primaryKey o) i * (I.plan.g.s : ℝ) + 3) := by
    obtain ⟨c0, c1, c2⟩ := hz z hzm
    rw [columnCoordinate_primaryKey'] at c0 ⊢
    have a0 := abs_le.mp c0
    simp only [Recipes.Primary.slope] at c1 c2
    refine ⟨⟨by linarith only [a0.1, hw.1, hs1], by linarith only [a0.2, hw.1, hs1]⟩,
      ⟨by linarith, by linarith⟩⟩
  exact mem_coordBox I (primaryKey o) hxy (hzbox x (Or.inl rfl)) (hzbox y (Or.inr rfl))

/-! ### Roads of the improved family -/

theorem copyDirection_eq_direction (I : Run P p S) (r : RoadCopy I.periods I.plan.phaseSize)
    (o : Fin 2) (h : Gauges.copyOrientation I r = o) :
    Recipes.Integrator.copyDirection I r = direction I o := by
  rw [Recipes.Integrator.copyDirection, h]
  fin_cases o <;> rfl

/-- Vertices of a tracked road of the improved family of its world. -/
theorem improved_vertex_mesh (I : Run P p S) (w : WorldKey) (R : ParametrizedWalk) (D : Plane)
    (ht : ∀ u : ℝ, ‖I.plan.g.frame ((1 / (I.n : ℝ)) • (walkPoint R u - D) -
      R.1.2 u • direction I (Gauges.orientation w))‖ ≤ (I.plan.g.s : ℝ) / 1000) (k : ℤ) :
    |mesh I w (toPlane (R.1.1 k)) 0 - mesh I w D 0 - R.1.2 k| ≤ 2 * ((I.plan.g.s : ℝ) / 1000) ∧
      |mesh I w (toPlane (R.1.1 k)) 1 - mesh I w D 1| ≤ 2 * ((I.plan.g.s : ℝ) / 1000) := by
  have h0 := mesh_tracked I w R D _ ht k 0
  have h1 := mesh_tracked I w R D _ ht k 1
  have hs0 : (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 = 1 := by simp
  have hs1 : (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = 0 := by simp
  rw [comparisonFrame_direction, Roads.walkPoint_int] at h0 h1
  rw [hs0, mul_one] at h0
  rw [hs1, mul_zero, sub_zero] at h1
  exact ⟨h0, h1⟩

/-! ### The spare road -/

theorem transCoord_periods (I : Run P p S) (o : Fin 2) :
    PilotReplacement.transCoord I o (toPlane (I.periods o)) = 0 := by
  show comparisonFrame I o ((1 / (I.n : ℝ)) • toPlane (I.periods o)) 1 = 0
  rw [comparisonFrame_scaled_period]
  simp

theorem transCoord_normalizedPosition (I : Run P p S) (o : Fin 2) (y : ℤ × ℤ) :
    PilotReplacement.transCoord I o (toPlane (Gauges.normalizedPosition I o y)) =
      PilotReplacement.transCoord I o (toPlane y) := by
  rw [Gauges.normalizedPosition, R418.toPlane_sub, R418.toPlane_zsmul, sub_eq_add_neg,
    PilotReplacement.transCoord_add, ← neg_smul, PilotReplacement.transCoord_smul,
    transCoord_periods, mul_zero, add_zero]

theorem copyOrigin_spareCopy (I : Run P p S) (o : Fin 2) :
    Gauges.copyOrigin I (spareCopy I o) = Gauges.normalizedPosition I o (spareOrigin I o) := by
  obtain rfl | rfl : o = 0 ∨ o = 1 := by fin_cases o <;> simp
  · change Gauges.normalizedPosition I 0
      (Quotient.out ((spareOrigin I 0 : ℤ × ℤ) : RoadPosition (I.periods 0))) = _
    exact Recipes.Integrator.LinkCoding.MomentEstimates.normalizedPosition_congr I 0
      (Quotient.out_eq' _)
  · change Gauges.normalizedPosition I 1
      (Quotient.out ((spareOrigin I 1 : ℤ × ℤ) : RoadPosition (I.periods 1))) = _
    exact Recipes.Integrator.LinkCoding.MomentEstimates.normalizedPosition_congr I 1
      (Quotient.out_eq' _)

/-- **The spare road sits at height `10 s`.** -/
theorem transCoord_spareOrigin (I : Run P p S) (hI : Side I) (o : Fin 2) :
    PilotReplacement.transCoord I o (toPlane (Gauges.copyOrigin I (spareCopy I o))) =
      10 * (I.plan.g.s : ℝ) := by
  have hdiv : Primary.phaseDivisor I.plan ∣ (I.n : ℕ) := hI.phase_divisor
  have hex := Primary.phaseExact_of_dvd I hdiv o
  have hstep := Primary.phaseSize_smul_phaseStep I o hex
  have hm : (0 : ℝ) < ((I.plan.phaseSize : ℕ) : ℝ) := by positivity
  have hwall : PilotReplacement.transCoord I o (toPlane (Primary.wallPeriod I o)) = 1 := by
    have h := comparisonFrame_scaled_transverse I o
    have h1 := congrFun h 1
    have hrev : Primary.wallPeriod I o = I.periods (Gauges.transverse o) := by
      simp only [Primary.wallPeriod]
      congr 1
      fin_cases o <;> rfl
    rw [hrev]
    show comparisonFrame I o ((1 / (I.n : ℝ)) • toPlane (I.periods (Gauges.transverse o))) 1 = 1
    rw [h]
    simp
  have hT : ((I.plan.phaseSize : ℕ) : ℝ) *
      PilotReplacement.transCoord I o (toPlane (Primary.phaseStep I o)) = 1 := by
    rw [← hwall, ← hstep, R418.toPlane_zsmul, PilotReplacement.transCoord_smul]
    push_cast
    ring
  obtain ⟨q, hq⟩ := hI.rows
  have hsn : (Primary.sNumerator I : ℝ) = (I.plan.g.s : ℝ) * ((I.plan.phaseSize : ℕ) : ℝ) := by
    have h1 : Primary.sNumerator I = 128 * q := by
      simp only [Primary.sNumerator, hq]
      exact_mod_cast Int.floor_intCast (128 * q)
    have h2 : ((128 * q : ℤ) : ℝ) = (I.plan.g.s : ℝ) * ((I.plan.phaseSize : ℕ) : ℝ) := by
      have := congrArg (fun t : ℚ => (t : ℝ)) hq
      push_cast at this ⊢
      linarith
    rw [h1, h2]
  rw [copyOrigin_spareCopy, transCoord_normalizedPosition, spareOrigin, R418.toPlane_zsmul,
    PilotReplacement.transCoord_smul]
  push_cast
  rw [hsn]
  linear_combination (10 * (I.plan.g.s : ℝ)) * hT

/-- **The read edges of a spare period lie in its box.** -/
theorem spareEdges_subset_spareBox (I : Run P p S) (hI : Side I) (o : Fin 2) (i : ℤ) (ω : I.Ω)
    (htrack : Closure.allRoadsTrack I ω) :
    Closure.windowEdges (spareRoad I o ω) (i : ℝ) ((i : ℝ) + 1) ⊆ spareBox I o i := by
  have hs0 := s_pos' I
  have hs1 := s_lt_quarter' I
  have hw := wallSpacing_bounds I
  set R := spareRoad I o ω
  set D := toPlane (Gauges.displacement I (spareCopy I o) ω)
  have hori : Gauges.orientation (spareKey o) = o := Gauges.orientation_worldKey _ o 0
  have ht : ∀ u : ℝ, ‖I.plan.g.frame ((1 / (I.n : ℝ)) • (walkPoint R u - D) -
      R.1.2 u • direction I (Gauges.orientation (spareKey o)))‖ ≤ (I.plan.g.s : ℝ) / 1000 := by
    intro u
    have h := htrack (spareKey o) (spareCopy I o) u
    rw [copyDirection_eq_direction I _ o (PilotReplacement.copyOrientation_spareCopy I o)] at h
    rw [hori]
    exact h
  have hDdef : D = toPlane (Gauges.copyOrigin I (spareCopy I o)) := by
    simp only [D, PilotReplacement.displacement_spareCopy]
  have hmesh (x : Plane) : mesh I (spareKey o) x = comparisonFrame I o ((1 / (I.n : ℝ)) • x) := by
    simp only [mesh, spareKey, Gauges.orientation_worldKey, Gauges.origin_worldKey, toPlane_zero,
      sub_zero]
  have hD0 : mesh I (spareKey o) D 0 ∈ Ico (0 : ℝ) 1 := by
    rw [hmesh, hDdef]
    exact PilotReplacement.slabCoord_spareOrigin I o
  have hD1 : mesh I (spareKey o) D 1 = 10 * (I.plan.g.s : ℝ) := by
    rw [hmesh, hDdef]
    exact transCoord_spareOrigin I hI o
  intro e he
  obtain ⟨k, hk, hkb, hka⟩ := windowEdge_clocks R (by linarith) he
  have hstep := clock_step_le I hI (spareKey o) R D _ ht 0
    (by rw [comparisonFrame_direction]; simp) k
  have hmono := P1.clock_monotone R (show (k : ℝ) ≤ (k : ℝ) + 1 by linarith)
  have hzbox (z : ℤ) (hz0 : (i : ℝ) - 6 * ((I.plan.g.s : ℝ) / 1000) ≤ R.1.2 z)
      (hz1 : R.1.2 z ≤ (i : ℝ) + 1 + 6 * ((I.plan.g.s : ℝ) / 1000)) :
      (Links.coordinates I (spareKey o) (toPlane (R.1.1 z))).1 ∈
        Icc (((i : ℝ) - 3) * wallSpacing I) (((i : ℝ) + 4) * wallSpacing I) ∧
      (Links.coordinates I (spareKey o) (toPlane (R.1.1 z))).2 ∈
        Icc ((i : ℝ) * (I.plan.g.s : ℝ) + 10 * (I.plan.g.s : ℝ) - 3)
          ((i : ℝ) * (I.plan.g.s : ℝ) + 10 * (I.plan.g.s : ℝ) + 4) := by
    obtain ⟨m0, m1⟩ := improved_vertex_mesh I (spareKey o) R D ht z
    rw [hD1] at m1
    have a0 := abs_le.mp m0
    have a1 := abs_le.mp m1
    simp only [coordinates_eq_mesh]
    simp only [wallSpacing] at hw ⊢
    have hlo : (i : ℝ) - 1 ≤ mesh I (spareKey o) (toPlane (R.1.1 z)) 0 := by
      linarith only [a0.1, hD0.1, hz0, hs1]
    have hhi : mesh I (spareKey o) (toPlane (R.1.1 z)) 0 ≤ (i : ℝ) + 3 := by
      linarith only [a0.2, hD0.2, hz1, hs1]
    have hW0 : (0 : ℝ) ≤ 1 - (I.plan.g.s : ℝ) ^ 2 := le_trans (by norm_num) hw.1
    refine ⟨⟨by linarith only [mul_le_mul_of_nonneg_left hlo hW0, hW0],
        by linarith only [mul_le_mul_of_nonneg_left hhi hW0, hW0]⟩,
      ⟨by linarith only [a1.1, mul_le_mul_of_nonneg_left hlo hs0.le, hs0, hs1],
        by linarith only [a1.2, mul_le_mul_of_nonneg_left hhi hs0.le, hs0, hs1]⟩⟩
  have hk1 : ((k + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  exact mem_coordBox I (spareKey o) hk
    (hzbox k (by linarith) (by linarith))
    (hzbox (k + 1) (by rw [hk1]; linarith) (by rw [hk1]; linarith))

/-! ### Transitions -/

theorem coordBox_mono (I : Run P p S) (w : WorldKey) {x₀ x₁ y₀ y₁ x₀' x₁' y₀' y₁' : ℝ}
    (h0 : x₀' ≤ x₀) (h1 : x₁ ≤ x₁') (h2 : y₀' ≤ y₀) (h3 : y₁ ≤ y₁') :
    coordBox I w x₀ x₁ y₀ y₁ ⊆ coordBox I w x₀' x₁' y₀' y₁' := by
  intro e he x y hxy
  obtain ⟨a1, a2, a3, a4⟩ := he x y hxy
  exact ⟨⟨h0.trans a1.1, a1.2.trans h1⟩, ⟨h2.trans a2.1, a2.2.trans h3⟩,
    ⟨h0.trans a3.1, a3.2.trans h1⟩, ⟨h2.trans a4.1, a4.2.trans h3⟩⟩

theorem copyOrientation_baselineCopy' (I : Run P p S) (o : Fin 2) :
    Gauges.copyOrientation I (baselineCopy I o) = o := by
  fin_cases o <;> rfl

theorem periodCoordinates_zero (I : Run P p S) : Gauges.periodCoordinates I 0 = (0, 0) := by
  simp only [Gauges.periodCoordinates, toPlane_zero, smul_zero, map_zero, Pi.zero_apply]

theorem copyOrigin_baselineCopy (I : Run P p S) (o : Fin 2) :
    Gauges.copyOrigin I (baselineCopy I o) = 0 := by
  have h0 : Gauges.normalizedPosition I o 0 = 0 := by
    simp only [Gauges.normalizedPosition, periodCoordinates_zero, ite_self, Int.floor_zero,
      zero_smul, sub_zero]
  obtain rfl | rfl : o = 0 ∨ o = 1 := by fin_cases o <;> simp
  · change Gauges.normalizedPosition I 0
      (Quotient.out ((0 : ℤ × ℤ) : RoadPosition (I.periods 0))) = _
    rw [Recipes.Integrator.LinkCoding.MomentEstimates.normalizedPosition_congr I 0
      (Quotient.out_eq' _), h0]
  · change Gauges.normalizedPosition I 1
      (Quotient.out ((0 : ℤ × ℤ) : RoadPosition (I.periods 1))) = _
    rw [Recipes.Integrator.LinkCoding.MomentEstimates.normalizedPosition_congr I 1
      (Quotient.out_eq' _), h0]

theorem phase_baselineCopy' (I : Run P p S) (o : Fin 2) (ω : I.Ω) :
    Gauges.phase I (baselineCopy I o) ω = ⟨0, I.plan.phaseSize.pos⟩ := by
  have hne : (baselineCopy I o).1.2.2 ≠ RoadKind.wall := by
    simp only [baselineCopy, RoadKind.primary, RoadKind.wall]
    decide
  simp only [Gauges.phase, hne, ite_false]

theorem displacement_baselineCopy (I : Run P p S) (o : Fin 2) (ω : I.Ω) :
    Gauges.displacement I (baselineCopy I o) ω = 0 := by
  have h : (baselineCopy I o).1.2.1 = ⟨0, I.plan.phaseSize.pos⟩ := rfl
  simp only [Gauges.displacement, Gauges.nominalOrigin, phase_baselineCopy', h,
    PilotReplacement.offsetVector_zero, add_zero, copyOrigin_baselineCopy]

/-- Mesh coordinates in the transition world: the canonical ones shifted by `i` columns. -/
theorem mesh_transitionKey (I : Run P p S) (o side : Fin 2) (i : ℤ) (x : Plane) :
    mesh I (transitionKey I o side i) x 0 = mesh I (primaryKey o) x 0 - i ∧
      mesh I (transitionKey I o side i) x 1 = mesh I (primaryKey o) x 1 := by
  have heq : mesh I (transitionKey I o side i) x =
      mesh I (primaryKey o) x - (i : ℝ) • (Pi.single 0 1 : Fin 2 → ℝ) := by
    simp only [mesh, transitionKey, Gauges.transitionWorld, primaryKey, Gauges.orientation_worldKey,
      Gauges.origin_worldKey, toPlane_zero, sub_zero]
    rw [R418.toPlane_zsmul, smul_sub, map_sub, smul_comm (1 / (I.n : ℝ)) (i : ℝ),
      map_smul (comparisonFrame I o) (i : ℝ), comparisonFrame_scaled_period]
  rw [heq]
  simp

/-- **The read edges of a transition lie in its box.** -/
theorem transitionCostEdges_subset (I : Run P p S) (hI : Side I) (o side : Fin 2) (i : ℤ)
    (ω : I.Ω) (htrack : Closure.allRoadsTrack I ω) :
    Closure.transitionCostEdges I o side i ω ⊆ transitionBox I o side i := by
  have hs0 := s_pos' I
  have hs1 := s_lt_quarter' I
  have hw := wallSpacing_bounds I
  have hw0 : (0 : ℝ) ≤ wallSpacing I := le_trans (by norm_num) hw.1
  set TK := transitionKey I o side i
  have hTKo : Gauges.orientation TK = o := Gauges.orientation_worldKey _ o _
  -- roads of the improved family read in the transition world
  have himproved (R : ParametrizedWalk) (r : RoadCopy I.periods I.plan.phaseSize) (w' : WorldKey)
      (hR : R = Gauges.road I w' r ω) (hro : Gauges.copyOrientation I r = o)
      (c₀ c₁ : ℝ) (hc0 : mesh I (primaryKey o) (toPlane (Gauges.displacement I r ω)) 0 ∈ Icc 0 1)
      (hc1 : mesh I (primaryKey o) (toPlane (Gauges.displacement I r ω)) 1 ∈ Icc c₀ c₁)
      (hcc0 : -3 - 13 * (I.plan.g.s : ℝ) ≤ c₀) (hcc1 : c₁ ≤ 3 + 12 * (I.plan.g.s : ℝ)) {e : Edge}
      (he : e ∈ Closure.windowEdges R ((i : ℝ) - 66) ((i : ℝ) + 66)) :
      e ∈ transitionBox I o side i := by
    have ht : ∀ u : ℝ, ‖I.plan.g.frame ((1 / (I.n : ℝ)) • (walkPoint R u -
        toPlane (Gauges.displacement I r ω)) - R.1.2 u • direction I (Gauges.orientation TK))‖ ≤
        (I.plan.g.s : ℝ) / 1000 := by
      intro u
      have h := htrack w' r u
      rw [copyDirection_eq_direction I r o hro, ← hR] at h
      rw [hTKo]
      exact h
    obtain ⟨k, hk, hkb, hka⟩ := windowEdge_clocks R (by linarith) he
    have hstep := clock_step_le I hI TK R _ _ ht 0
      (by rw [hTKo, comparisonFrame_direction]; simp) k
    have hmono := P1.clock_monotone R (show (k : ℝ) ≤ (k : ℝ) + 1 by linarith)
    have hzbox (z : ℤ) (hz0 : (i : ℝ) - 66 - 6 * ((I.plan.g.s : ℝ) / 1000) ≤ R.1.2 z)
        (hz1 : R.1.2 z ≤ (i : ℝ) + 66 + 6 * ((I.plan.g.s : ℝ) / 1000)) :
        (Links.coordinates I TK (toPlane (R.1.1 z))).1 ∈
          Icc (-70 * wallSpacing I) (70 * wallSpacing I) ∧
        (Links.coordinates I TK (toPlane (R.1.1 z))).2 ∈
          Icc (-(80 * (I.plan.g.s : ℝ)) - 3) (80 * (I.plan.g.s : ℝ) + 3) := by
      obtain ⟨m0, m1⟩ := improved_vertex_mesh I TK R _ ht z
      obtain ⟨d0, d1⟩ := mesh_transitionKey I o side i (toPlane (Gauges.displacement I r ω))
      rw [d0] at m0
      rw [d1] at m1
      have a0 := abs_le.mp m0
      have a1 := abs_le.mp m1
      simp only [coordinates_eq_mesh]
      simp only [wallSpacing] at hw ⊢
      have hlo : -(661 / 10 : ℝ) ≤ mesh I TK (toPlane (R.1.1 z)) 0 := by
        linarith only [a0.1, hc0.1, hz0, hs1]
      have hhi : mesh I TK (toPlane (R.1.1 z)) 0 ≤ 671 / 10 := by
        linarith only [a0.2, hc0.2, hz1, hs1]
      have hW0 : (0 : ℝ) ≤ 1 - (I.plan.g.s : ℝ) ^ 2 := le_trans (by norm_num) hw.1
      refine ⟨⟨by linarith only [mul_le_mul_of_nonneg_left hlo hW0, hW0],
          by linarith only [mul_le_mul_of_nonneg_left hhi hW0, hW0]⟩,
        ⟨by linarith only [a1.1, hc1.1, hcc0, mul_le_mul_of_nonneg_left hlo hs0.le, hs0, hs1],
          by linarith only [a1.2, hc1.2, hcc1, mul_le_mul_of_nonneg_left hhi hs0.le, hs0, hs1]⟩⟩
    have hk1 : ((k + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    exact mem_coordBox I TK hk (hzbox k (by linarith) (by linarith))
      (hzbox (k + 1) (by rw [hk1]; linarith) (by rw [hk1]; linarith))
  have hmesh0 (x : Plane) : mesh I (primaryKey o) x = comparisonFrame I o ((1 / (I.n : ℝ)) • x) := by
    simp only [mesh, primaryKey, Gauges.orientation_worldKey, Gauges.origin_worldKey, toPlane_zero,
      sub_zero]
  intro e he
  rcases he with ((he | he) | he) | he
  · -- the primary baseline
    refine himproved (baselineRoad I o ω) (baselineCopy I o) (baselineKey o) rfl
      (copyOrientation_baselineCopy' I o) 0 0 ?_ ?_ (by linarith only [hs0]) (by linarith only [hs0]) he
    · rw [hmesh0, displacement_baselineCopy, toPlane_zero]; simp
    · rw [hmesh0, displacement_baselineCopy, toPlane_zero]; simp
  · -- the spare baseline
    have hsp := PilotReplacement.slabCoord_spareOrigin I o
    have hst := transCoord_spareOrigin I hI o
    refine himproved (spareRoad I o ω) (spareCopy I o) (spareKey o) rfl
      (PilotReplacement.copyOrientation_spareCopy I o) (10 * (I.plan.g.s : ℝ))
      (10 * (I.plan.g.s : ℝ)) ?_ ?_ (by linarith only [hs0]) (by linarith only [hs0]) he
    · rw [hmesh0, PilotReplacement.displacement_spareCopy]
      exact ⟨hsp.1, hsp.2.le⟩
    · rw [hmesh0, PilotReplacement.displacement_spareCopy]
      exact ⟨hst.ge, hst.le⟩
  · -- the chain walls
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp he
    set j := transitionStart side i + 1 + (t.val : ℤ) with hj
    have hab : -80 * (I.plan.g.s : ℝ) - 2 - wallHeight I TK j ω ≤
        80 * (I.plan.g.s : ℝ) + 2 - wallHeight I TK j ω := by linarith
    obtain ⟨x, y, hxy, hz⟩ := wallWindow_coords I hI TK j ω htrack hab ht
    have hcol : Links.columnCoordinate I TK j = (j : ℝ) - i :=
      Links.columnCoordinate_transitionWorld I o side i j
    have hji : |(j : ℝ) - i| ≤ 63 := by
      have ht63 := t.isLt
      have : |j - i| ≤ 63 := by
        rw [hj]
        simp only [transitionStart]
        split_ifs <;> rw [abs_le] <;> constructor <;> omega
      exact_mod_cast this
    have hzbox (z : ℤ × ℤ) (hzm : z ∈ ({x, y} : Set (ℤ × ℤ))) :
        (Links.coordinates I TK (toPlane z)).1 ∈ Icc (-70 * wallSpacing I) (70 * wallSpacing I) ∧
        (Links.coordinates I TK (toPlane z)).2 ∈
          Icc (-(80 * (I.plan.g.s : ℝ)) - 3) (80 * (I.plan.g.s : ℝ) + 3) := by
      obtain ⟨c0, c1, c2⟩ := hz z hzm
      rw [hcol] at c0
      have a0 := abs_le.mp c0
      have aj := abs_le.mp hji
      refine ⟨⟨by linarith only [a0.1, mul_le_mul_of_nonneg_right aj.1 hw0, hw.1, hs1],
        by linarith only [a0.2, mul_le_mul_of_nonneg_right aj.2 hw0, hw.1, hs1]⟩, ⟨by linarith, by linarith⟩⟩
    exact mem_coordBox I TK hxy (hzbox x (Or.inl rfl)) (hzbox y (Or.inr rfl))
  · -- the chain links
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp he
    set j := transitionStart side i + 1 + (t.val : ℤ) with hj
    have hl := linkCostEdges_subset_linkBox I hI TK j (transitionRow I side i j) ω htrack ht
    have hcol : Links.columnCoordinate I TK j = (j : ℝ) - i :=
      Links.columnCoordinate_transitionWorld I o side i j
    have ht62 := t.isLt
    have hjr : -62 ≤ j - i ∧ j - i ≤ 62 := by
      rw [hj]
      simp only [transitionStart]
      split_ifs <;> constructor <;> omega
    have hjr' : (-62 : ℝ) ≤ (j : ℝ) - i ∧ (j : ℝ) - i ≤ 62 := by
      constructor <;> [exact_mod_cast hjr.1; exact_mod_cast hjr.2]
    have hrow : |transitionRow I side i j| ≤ 80 * (I.plan.g.s : ℝ) := by
      have hjr2 : (side = 0 → (1 : ℝ) ≤ (j : ℝ) - i) ∧ (side ≠ 0 → (j : ℝ) - i ≤ -1) := by
        rw [hj]
        simp only [transitionStart]
        constructor
        · intro h0; rw [ite_eq_left h0]; push_cast; linarith [(show (0 : ℝ) ≤ t.val from Nat.cast_nonneg _)]
        · intro h1; rw [ite_eq_right h1]
          have : (t.val : ℝ) ≤ 61 := by exact_mod_cast Nat.lt_succ_iff.mp ht62
          push_cast; linarith
      simp only [transitionRow, transitionRowAbs, Recipes.Primary.slope,
        Deterministic.Slots.incomingRow, Deterministic.Slots.outgoingRow]
      have p1 := mul_nonneg hs0.le (sub_nonneg.mpr hjr'.2)
      have p2 := mul_nonneg hs0.le (show (0 : ℝ) ≤ (j : ℝ) - i + 62 by linarith [hjr'.1])
      rw [abs_le]
      split_ifs with h0
      · constructor <;> linarith only [p1, p2, hs0]
      · push_cast
        constructor <;> linarith only [p1, p2, hs0]
    simp only [linkBox, hcol] at hl
    have ar := abs_le.mp hrow
    refine coordBox_mono I TK ?_ ?_ ?_ ?_ hl
    · linarith only [mul_le_mul_of_nonneg_right hjr'.1 hw0, hw0]
    · linarith only [mul_le_mul_of_nonneg_right hjr'.2 hw0, hw0]
    · linarith [ar.1]
    · linarith [ar.2]

/-! ### Darts of lattice walks -/

theorem getVert_copy' {V : Type*} {G : SimpleGraph V} {u v u' v' : V} (p : G.Walk u v)
    (hu : u = u') (hv : v = v') (n : ℕ) : (p.copy hu hv).getVert n = p.getVert n := by
  subst hu hv
  rfl

theorem mem_darts_of_mem_copy {V : Type*} {G : SimpleGraph V} {u v u' v' : V} {p : G.Walk u v}
    {hu : u = u'} {hv : v = v'} {d : G.Dart} (h : d ∈ (p.copy hu hv).darts) : d ∈ p.darts := by
  subst hu hv
  exact h

theorem mem_darts_append {V : Type*} {G : SimpleGraph V} {u v w : V} {p : G.Walk u v}
    {q : G.Walk v w} {d : G.Dart} (h : d ∈ (p.append q).darts) : d ∈ p.darts ∨ d ∈ q.darts := by
  rw [SimpleGraph.Walk.darts_append, List.mem_append] at h
  exact h

theorem exists_dart_of_getVert {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (γ : G.Walk u v) (k : ℕ), k < γ.length →
      ∃ d ∈ γ.darts, d.fst = γ.getVert k ∧ d.snd = γ.getVert (k + 1)
  | _, _, .nil, k, hk => by simp at hk
  | _, _, .cons h q, 0, _ => ⟨⟨(_, _), h⟩, by simp, by simp, by simp [SimpleGraph.Walk.getVert_zero]⟩
  | _, _, .cons h q, k + 1, hk => by
    obtain ⟨d, hd, h1, h2⟩ := exists_dart_of_getVert q k (by simp at hk; omega)
    exact ⟨d, by simp [hd], by simpa [SimpleGraph.Walk.getVert_cons_succ] using h1,
      by simpa [SimpleGraph.Walk.getVert_cons_succ] using h2⟩

theorem exists_getVert_of_dart {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (γ : G.Walk u v) (d : G.Dart), d ∈ γ.darts →
      ∃ k < γ.length, d.fst = γ.getVert k ∧ d.snd = γ.getVert (k + 1)
  | _, _, .nil, d, hd => by simp at hd
  | _, _, .cons h q, d, hd => by
    rw [SimpleGraph.Walk.darts_cons, List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact ⟨0, by simp, by simp [SimpleGraph.Walk.getVert_zero], by simp [SimpleGraph.Walk.getVert_zero]⟩
    · obtain ⟨k, hk, h1, h2⟩ := exists_getVert_of_dart q d hd
      exact ⟨k + 1, by simp; omega, by simpa [SimpleGraph.Walk.getVert_cons_succ] using h1,
        by simpa [SimpleGraph.Walk.getVert_cons_succ] using h2⟩

theorem candidateEdges_dart {x y : ℤ × ℤ} (γ : grid.Walk x y) {e : Edge}
    (he : e ∈ Closure.candidateEdges γ) : ∃ d ∈ γ.darts, e.1 = s(d.fst, d.snd) := by
  obtain ⟨k, hk⟩ := he
  obtain ⟨d, hd, h1, h2⟩ := exists_dart_of_getVert γ k.val k.isLt
  exact ⟨d, hd, by rw [hk, h1, h2]⟩

theorem forwardPortion_dart (R : ParametrizedWalk) (l r : ℤ) (h : l ≤ r) {d : grid.Dart}
    (hd : d ∈ (Deterministic.Slots.forwardPortion R l r h).darts) :
    ∃ k : ℤ, l ≤ k ∧ k < r ∧ d.fst = R.1.1 k ∧ d.snd = R.1.1 (k + 1) := by
  obtain ⟨k, hk, h1, h2⟩ := exists_getVert_of_dart _ d hd
  rw [Deterministic.Slots.forwardPortion_length] at hk
  have hg (m : ℕ) (hm : m ≤ (r - l).toNat) :
      (Deterministic.Slots.forwardPortion R l r h).getVert m = R.1.1 (l + m) := by
    rw [Deterministic.Slots.forwardPortion, getVert_copy']
    exact P1.occurrenceWalk_getVert R l _ m hm
  rw [hg k hk.le] at h1
  rw [hg (k + 1) hk] at h2
  have hrl : ((r - l).toNat : ℤ) = r - l := Int.toNat_of_nonneg (by omega)
  have hk' : (k : ℤ) < r - l := by rw [← hrl]; exact_mod_cast hk
  refine ⟨l + k, by omega, by omega, h1, ?_⟩
  rw [h2]
  push_cast
  ring_nf

/-! ### Primary slots -/

/-- A vertex of the box of primary slot `i`. -/
def SlotVertex (I : Run P p S) (o : Fin 2) (i : ℤ) (z : ℤ × ℤ) : Prop :=
  (Links.coordinates I (primaryKey o) (toPlane z)).1 ∈
      Icc (((i : ℝ) - 3) * wallSpacing I) (((i : ℝ) + 4) * wallSpacing I) ∧
    (Links.coordinates I (primaryKey o) (toPlane z)).2 ∈
      Icc ((i : ℝ) * (I.plan.g.s : ℝ) - 3) ((i : ℝ) * (I.plan.g.s : ℝ) + 4)

theorem mem_slotBox_of (I : Run P p S) (o : Fin 2) (i : ℤ) {e : Edge} {a b : ℤ × ℤ}
    (he : e.1 = s(a, b)) (ha : SlotVertex I o i a) (hb : SlotVertex I o i b) :
    e ∈ slotBox I (primaryKey o) i := by
  simp only [slotBox, columnCoordinate_primaryKey']
  exact mem_coordBox I (primaryKey o) he ha hb

theorem baseline_tracking (I : Run P p S) (o : Fin 2) (ω : I.Ω)
    (htrack : Closure.allRoadsTrack I ω) (u : ℝ) :
    ‖I.plan.g.frame ((1 / (I.n : ℝ)) • (walkPoint (baselineRoad I o ω) u - toPlane 0) -
      (baselineRoad I o ω).1.2 u • direction I (Gauges.orientation (primaryKey o)))‖ ≤
      (I.plan.g.s : ℝ) / 1000 := by
  have h := htrack (baselineKey o) (baselineCopy I o) u
  rw [copyDirection_eq_direction I _ o (copyOrientation_baselineCopy' I o),
    displacement_baselineCopy] at h
  rw [show Gauges.orientation (primaryKey o) = o from Gauges.orientation_worldKey _ o 0]
  exact h

theorem baseline_clock_step (I : Run P p S) (hI : Side I) (o : Fin 2) (ω : I.Ω)
    (htrack : Closure.allRoadsTrack I ω) (k : ℤ) :
    (baselineRoad I o ω).1.2 ((k : ℝ) + 1) - (baselineRoad I o ω).1.2 k ≤
      6 * ((I.plan.g.s : ℝ) / 1000) :=
  clock_step_le I hI (primaryKey o) _ _ _ (baseline_tracking I o ω htrack) 0
    (by rw [show Gauges.orientation (primaryKey o) = o from Gauges.orientation_worldKey _ o 0,
      comparisonFrame_direction]; simp) k

theorem baseline_vertex_slot (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω)
    (htrack : Closure.allRoadsTrack I ω) (k : ℤ)
    (h0 : (i : ℝ) - 2 ≤ (baselineRoad I o ω).1.2 k) (h1 : (baselineRoad I o ω).1.2 k ≤ (i : ℝ) + 3) :
    SlotVertex I o i ((baselineRoad I o ω).1.1 k) := by
  have hs0 := s_pos' I
  have hs1 := s_lt_quarter' I
  have hw := wallSpacing_bounds I
  obtain ⟨m0, m1⟩ := improved_vertex_mesh I (primaryKey o) _ _ (baseline_tracking I o ω htrack) k
  have hz : mesh I (primaryKey o) (toPlane 0) = 0 := by
    simp only [mesh, primaryKey, Gauges.origin_worldKey, toPlane_zero, sub_zero, smul_zero, map_zero]
  rw [hz] at m0 m1
  simp only [Pi.zero_apply, sub_zero] at m0 m1
  have a0 := abs_le.mp m0
  have a1 := abs_le.mp m1
  unfold SlotVertex
  simp only [coordinates_eq_mesh]
  simp only [wallSpacing] at hw ⊢
  have hlo : (i : ℝ) - 3 ≤ mesh I (primaryKey o) (toPlane ((baselineRoad I o ω).1.1 k)) 0 := by
    linarith only [a0.1, h0, hs1]
  have hhi : mesh I (primaryKey o) (toPlane ((baselineRoad I o ω).1.1 k)) 0 ≤ (i : ℝ) + 4 := by
    linarith only [a0.2, h1, hs1]
  have hW0 : (0 : ℝ) ≤ 1 - (I.plan.g.s : ℝ) ^ 2 := le_trans (by norm_num) hw.1
  refine ⟨⟨(mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left hlo hW0),
      (mul_le_mul_of_nonneg_left hhi hW0).trans_eq (mul_comm _ _)⟩,
    ⟨by linarith only [a1.1, mul_le_mul_of_nonneg_left hlo hs0.le, hs0, hs1],
      by linarith only [a1.2, mul_le_mul_of_nonneg_left hhi hs0.le, hs0, hs1]⟩⟩

theorem wall_vertex_slot (I : Run P p S) (hI : Side I) (o : Fin 2) (i : ℤ) (ω : I.Ω)
    (htrack : Closure.allRoadsTrack I ω) (j : ℤ) (hj : j = i ∨ j = i + 1) (k : ℤ)
    (h0 : (i : ℝ) * (I.plan.g.s : ℝ) - 5 / 2 ≤
      wallHeight I (primaryKey o) j ω + (primaryWall I o j ω).1.2 k)
    (h1 : wallHeight I (primaryKey o) j ω + (primaryWall I o j ω).1.2 k ≤
      (i : ℝ) * (I.plan.g.s : ℝ) + 7 / 2) :
    SlotVertex I o i ((primaryWall I o j ω).1.1 k) := by
  simp only [primaryWall] at h0 h1 ⊢
  have hs0 := s_pos' I
  have hs1 := s_lt_quarter' I
  have hw := wallSpacing_bounds I
  have hw0 : (0 : ℝ) ≤ wallSpacing I := le_trans (by norm_num) hw.1
  obtain ⟨c0, c1⟩ := wall_vertex_coords I hI (primaryKey o) j ω htrack k
  rw [columnCoordinate_primaryKey'] at c0
  have a0 := abs_le.mp c0
  have a1 := abs_le.mp c1
  have hj0 : (i : ℝ) ≤ (j : ℝ) := by rcases hj with rfl | rfl <;> push_cast <;> linarith
  have hj1 : (j : ℝ) ≤ (i : ℝ) + 1 := by rcases hj with rfl | rfl <;> push_cast <;> linarith
  unfold SlotVertex
  refine ⟨⟨by linarith only [a0.1, mul_le_mul_of_nonneg_right hj0 hw0, hw.1, hs1],
    by linarith only [a0.2, mul_le_mul_of_nonneg_right hj1 hw0, hw.1, hs1]⟩,
    ⟨by linarith [a1.1], by linarith [a1.2]⟩⟩

theorem route_dart_slot (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) {a b : ℤ}
    (q : grid.Walk ((Links.wall I (primaryKey o) i ω).1.1 a)
      ((Links.wall I (primaryKey o) (i + 1) ω).1.1 b))
    (c : Links.Crossing I (primaryKey o) i (Recipes.Primary.primaryRow I i) ω)
    (hseg : Links.segments c.path = Output.walkSegments q) {d : grid.Dart} (hd : d ∈ q.darts) :
    SlotVertex I o i d.fst ∧ SlotVertex I o i d.snd := by
  have hs0 := s_pos' I
  have hs1 := s_lt_quarter' I
  have hw := wallSpacing_bounds I
  have hm : (toPlane d.fst, toPlane d.snd) ∈ Links.segments c.path := by
    rw [hseg]
    exact List.mem_map_of_mem hd
  obtain ⟨n, hn⟩ := List.mem_iff_get.mp hm
  have hp0 : Links.segmentPoint ((Links.segments c.path).get n) 0 = toPlane d.fst := by
    rw [hn]; simp [Links.segmentPoint]
  have hp1 : Links.segmentPoint ((Links.segments c.path).get n) 1 = toPlane d.snd := by
    rw [hn]; simp [Links.segmentPoint]
  have hb0 := abs_le.mp (c.band n 0)
  have hb1 := abs_le.mp (c.band n 1)
  have hst0 := c.strip n 0
  have hst1 := c.strip n 1
  rw [hp0] at hb0 hst0
  rw [hp1] at hb1 hst1
  rw [columnCoordinate_primaryKey'] at hst0 hst1
  simp only [Recipes.Primary.primaryRow, Recipes.Primary.slope] at hb0 hb1
  unfold SlotVertex
  simp only [wallSpacing] at hw ⊢
  exact ⟨⟨⟨by linarith only [hst0.1, hw.1, hs0, hs1], by linarith only [hst0.2, hw.1, hs0, hs1]⟩,
      ⟨by linarith only [hb0.1, hs0, hs1], by linarith only [hb0.2, hs0, hs1]⟩⟩,
    ⟨⟨by linarith only [hst1.1, hw.1, hs0, hs1], by linarith only [hst1.2, hw.1, hs0, hs1]⟩,
      ⟨by linarith only [hb1.1, hs0, hs1], by linarith only [hb1.2, hs0, hs1]⟩⟩⟩

/-- The clock of a total cut occurrence is within one unit of its nominal height. -/
theorem cutOccurrence_clock (I : Run P p S) (hI : Side I) (o : Fin 2) (ω : I.Ω)
    (htrack : Closure.allRoadsTrack I ω) (W : ParametrizedWalk) (t off : ℝ) :
    t - 1 ≤ (baselineRoad I o ω).1.2 (Deterministic.Slots.primaryCutOccurrence (baselineRoad I o ω) W t
      (Recipes.Primary.slope I) off (Recipes.Primary.cutRadius I) (Recipes.Primary.heightRadius I)) ∧
    (baselineRoad I o ω).1.2 (Deterministic.Slots.primaryCutOccurrence (baselineRoad I o ω) W t
      (Recipes.Primary.slope I) off (Recipes.Primary.cutRadius I) (Recipes.Primary.heightRadius I)) ≤
      t + 1 := by
  have hs0 := s_pos' I
  have hs1 := s_lt_quarter' I
  have hcr : Recipes.Primary.cutRadius I ≤ 1 := by
    simp only [Recipes.Primary.cutRadius, Recipes.Primary.slope]; linarith
  set R := baselineRoad I o ω
  rcases Deterministic.Slots.primaryCutOccurrence_clock_or_fallback R W t (Recipes.Primary.slope I)
    off (Recipes.Primary.cutRadius I) (Recipes.Primary.heightRadius I) with h | h
  · exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · rw [h]
    have hc := P1.clock_cutParameter R t
    have hle : cutParameter R t ≤ (⌈cutParameter R t⌉ : ℝ) := Int.le_ceil _
    have hlo := P1.clock_monotone R hle
    have hfl : (⌈cutParameter R t⌉ : ℝ) ≤ (⌊cutParameter R t⌋ : ℝ) + 1 := by
      have := Int.ceil_le_floor_add_one (cutParameter R t)
      exact_mod_cast this
    have hhi := P1.clock_monotone R hfl
    have hstep := baseline_clock_step I hI o ω htrack ⌊cutParameter R t⌋
    have hfl2 := P1.clock_monotone R (Int.floor_le (cutParameter R t))
    rw [hc] at hlo hfl2
    constructor <;> linarith

theorem baselinePiece_dart_slot (I : Run P p S) (hI : Side I) (o : Fin 2) (i : ℤ) (ω : I.Ω)
    (htrack : Closure.allRoadsTrack I ω) {d : grid.Dart}
    (hd : d ∈ (Deterministic.Slots.totalPrimaryBaseline (baselineRoad I o ω) (Output.walls I o ω)
      (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I) (Recipes.Primary.heightRadius I)
      (Output.offsets I o ω) (Recipes.Output.two_cutRadius_lt_one I) i).darts) :
    SlotVertex I o i d.fst ∧ SlotVertex I o i d.snd := by
  obtain ⟨k, hk0, hk1, h1, h2⟩ := forwardPortion_dart _ _ _ _ hd
  set R := baselineRoad I o ω
  have hl := cutOccurrence_clock I hI o ω htrack (Output.walls I o ω i) (i : ℝ) (Output.offsets I o ω i)
  have hr := cutOccurrence_clock I hI o ω htrack (Output.walls I o ω (i + 1)) ((i + 1 : ℤ) : ℝ)
    (Output.offsets I o ω (i + 1))
  push_cast at hr
  have m0 := P1.clock_monotone R (show ((Deterministic.Slots.primaryCutOccurrence R
    (Output.walls I o ω i) (i : ℝ) (Recipes.Primary.slope I) (Output.offsets I o ω i)
    (Recipes.Primary.cutRadius I) (Recipes.Primary.heightRadius I) : ℤ) : ℝ) ≤ (k : ℝ) by
      exact_mod_cast hk0)
  have m1 := P1.clock_monotone R (show ((k + 1 : ℤ) : ℝ) ≤ ((Deterministic.Slots.primaryCutOccurrence R
    (Output.walls I o ω (i + 1)) ((i + 1 : ℤ) : ℝ) (Recipes.Primary.slope I) (Output.offsets I o ω (i + 1))
    (Recipes.Primary.cutRadius I) (Recipes.Primary.heightRadius I) : ℤ) : ℝ) by exact_mod_cast hk1)
  have m2 := P1.clock_monotone R (show (k : ℝ) ≤ ((k + 1 : ℤ) : ℝ) by push_cast; linarith)
  push_cast at m1 m2
  rw [h1, h2]
  constructor
  · exact baseline_vertex_slot I o i ω htrack k (by linarith [hl.1]) (by linarith [hr.2])
  · refine baseline_vertex_slot I o i ω htrack (k + 1) ?_ ?_ <;> push_cast <;> linarith [hl.1, hr.2]

/-- The selected vertex-ended link, when present, is a lattice walk with the segments of a crossing. -/
theorem route_of_bind (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (sel : Option Output.RelCode) {a b : ℤ} {p : SIPath}
    (h : sel.bind (fun κ => if hκ : Output.VertexEligible I w j row ω κ then
      some (((Output.absCode I w j row ω κ).1, (Output.absCode I w j row ω κ).2.1),
        (⟨_, _, hκ.choose⟩ : SIPath)) else none) = some ((a, b), p)) :
    ∃ (q : grid.Walk ((Links.wall I w j ω).1.1 a) ((Links.wall I w (j + 1) ω).1.1 b))
      (c : Links.Crossing I w j row ω), p = ⟨_, _, q⟩ ∧ c.leftOccurrence = a ∧
        c.rightOccurrence = b ∧ Links.segments c.path = Output.walkSegments q := by
  cases sel with
  | none => simp at h
  | some κ =>
    simp only [Option.bind_some] at h
    split_ifs at h with hκ
    obtain ⟨c, -, hl, hr, hseg⟩ := hκ.choose_spec
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨hκ.choose, c, rfl, hl, hr, hseg⟩

theorem heightRadius_le (I : Run P p S) : Recipes.Primary.heightRadius I ≤ 1 / 2 := by
  have hs0 := s_pos' I
  have hs1 := s_lt_quarter' I
  simp only [Recipes.Primary.heightRadius, Recipes.Primary.cutRadius, Recipes.Primary.slope]
  have h := mul_le_mul (show 1 + (I.plan.g.s : ℝ) ≤ 2 by linarith only [hs1])
    (show 8 * ((I.plan.g.s : ℝ) / 1000) ≤ 1 / 4 by linarith only [hs1])
    (by linarith only [hs0]) (by norm_num)
  exact h.trans (by norm_num)

theorem heightRadius_nonneg (I : Run P p S) : 0 ≤ Recipes.Primary.heightRadius I := by
  have hs0 := s_pos' I
  simp only [Recipes.Primary.heightRadius, Recipes.Primary.cutRadius, Recipes.Primary.slope]
  positivity

/-- The clock of a wall at its link occurrence is within `s/25` of the link row. -/
theorem wall_clock_center (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) :
    (Links.wall I w j ω).1.2 (Links.center I w j row ω) = row - wallHeight I w j ω :=
  P1.clock_cutParameter _ _

/-- **Darts of the crossing candidates of a primary slot lie in its box.** -/
theorem crossingCandidate_dart_slot (I : Run P p S) (hI : Side I) (o : Fin 2) (i : ℤ) (ω : I.Ω)
    (htrack : Closure.allRoadsTrack I ω) (q : Option ((ℤ × ℤ) × SIPath))
    (hq : ∀ a b p, q = some ((a, b), p) →
      ∃ (qw : grid.Walk ((Links.wall I (primaryKey o) i ω).1.1 a)
        ((Links.wall I (primaryKey o) (i + 1) ω).1.1 b))
        (c : Links.Crossing I (primaryKey o) i (Recipes.Primary.primaryRow I i) ω),
        p = ⟨_, _, qw⟩ ∧ c.leftOccurrence = a ∧ c.rightOccurrence = b ∧
          Links.segments c.path = Output.walkSegments qw)
    {d : grid.Dart}
    (hd : d ∈ (Deterministic.Slots.totalPrimaryCrossing (baselineRoad I o ω) (Output.walls I o ω)
      (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I) (Recipes.Primary.heightRadius I)
      (Output.offsets I o ω) (Recipes.Output.two_cutRadius_lt_one I) i q).darts) :
    SlotVertex I o i d.fst ∧ SlotVertex I o i d.snd := by
  have hs0 := s_pos' I
  have hs1 := s_lt_quarter' I
  have hδ := heightRadius_le I
  have hδ0 := heightRadius_nonneg I
  rcases q with _ | ⟨⟨a, b⟩, p⟩
  · exact baselinePiece_dart_slot I hI o i ω htrack hd
  · obtain ⟨qw, c, rfl, hl, hr, hseg⟩ := hq a b _ rfl
    simp only [Deterministic.Slots.totalPrimaryCrossing] at hd
    split_ifs at hd with h₀ h₁ ht
    · have hrow : Recipes.Primary.primaryRow I i = ((i : ℝ) + 1 / 2) * (I.plan.g.s : ℝ) := rfl
      rcases mem_darts_append (mem_darts_of_mem_copy hd) with hd | hd
      rcases mem_darts_append hd with hd | hd
      rotate_left
      replace hd := mem_darts_of_mem_copy hd
      rotate_right
      · -- the attachment along wall `i`
        obtain ⟨l, hl_eq⟩ : ∃ l : ℤ, l = (P1.canonicalWindowPair _ _ _ _
            ⟨(baselineRoad I o ω, Output.walls I o ω i), h₀⟩).2 := ⟨_, rfl⟩
        have hlo : (i : ℝ) * Recipes.Primary.slope I - Output.offsets I o ω i -
            Recipes.Primary.heightRadius I ≤ (Output.walls I o ω i).1.2 l := by
          rw [hl_eq]
          exact (P1.canonicalWindowPair_spec _ _ _ _
            ⟨(baselineRoad I o ω, Output.walls I o ω i), h₀⟩).1.2.2.1
        obtain ⟨k, hk0, hk1, e1, e2⟩ := forwardPortion_dart _ _ _ _ hd
        rw [← hl_eq] at hk0
        have hwin := abs_le.mp c.left_window
        rw [hl, wall_clock_center, hrow] at hwin
        have hWi : Output.walls I o ω i = Links.wall I (primaryKey o) i ω := rfl
        have hh : Output.offsets I o ω i = wallHeight I (primaryKey o) i ω := rfl
        rw [hWi, hh] at hlo
        rw [hWi] at e1 e2
        simp only [Recipes.Primary.slope] at hlo
        set W := Links.wall I (primaryKey o) i ω
        have m0 := P1.clock_monotone W (show (l : ℝ) ≤ (k : ℝ) by exact_mod_cast hk0)
        have m1 := P1.clock_monotone W (show ((k + 1 : ℤ) : ℝ) ≤ (a : ℝ) by exact_mod_cast hk1)
        have m2 := P1.clock_monotone W (show (k : ℝ) ≤ ((k + 1 : ℤ) : ℝ) by push_cast; linarith)
        rw [e1, e2]
        constructor
        · exact wall_vertex_slot I hI o i ω htrack i (Or.inl rfl) k
            (by simp only [primaryWall]; linarith)
            (by simp only [primaryWall]; linarith only [hwin.1, hwin.2, m1, m2, hs0, hs1])
        · exact wall_vertex_slot I hI o i ω htrack i (Or.inl rfl) (k + 1)
            (by simp only [primaryWall]; linarith)
            (by simp only [primaryWall]; linarith only [hwin.1, hwin.2, m1, hs0, hs1])
      · exact route_dart_slot I o i ω qw c hseg hd
      · -- the attachment along wall `i + 1`
        obtain ⟨r, hr_eq⟩ : ∃ r : ℤ, r = (P1.canonicalWindowPair _ _ _ _
            ⟨(baselineRoad I o ω, Output.walls I o ω (i + 1)), h₁⟩).2 := ⟨_, rfl⟩
        have hhi : (Output.walls I o ω (i + 1)).1.2 r ≤
            ((i + 1 : ℤ) : ℝ) * Recipes.Primary.slope I - Output.offsets I o ω (i + 1) +
              Recipes.Primary.heightRadius I := by
          rw [hr_eq]
          exact (P1.canonicalWindowPair_spec _ _ _ _
            ⟨(baselineRoad I o ω, Output.walls I o ω (i + 1)), h₁⟩).1.2.2.2.1
        obtain ⟨k, hk0, hk1, e1, e2⟩ := forwardPortion_dart _ _ _ _ hd
        rw [← hr_eq] at hk1
        have hwin := abs_le.mp c.right_window
        rw [hr, wall_clock_center, hrow] at hwin
        have hWi : Output.walls I o ω (i + 1) = Links.wall I (primaryKey o) (i + 1) ω := rfl
        have hh : Output.offsets I o ω (i + 1) = wallHeight I (primaryKey o) (i + 1) ω := rfl
        rw [hWi, hh] at hhi
        rw [hWi] at e1 e2
        simp only [Recipes.Primary.slope] at hhi
        push_cast at hhi
        set W := Links.wall I (primaryKey o) (i + 1) ω
        have m0 := P1.clock_monotone W (show (b : ℝ) ≤ (k : ℝ) by exact_mod_cast hk0)
        have m1 := P1.clock_monotone W (show ((k + 1 : ℤ) : ℝ) ≤ (r : ℝ) by exact_mod_cast hk1)
        have m2 := P1.clock_monotone W (show (k : ℝ) ≤ ((k + 1 : ℤ) : ℝ) by push_cast; linarith)
        rw [e1, e2]
        constructor
        · exact wall_vertex_slot I hI o i ω htrack (i + 1) (Or.inr rfl) k
            (by simp only [primaryWall]; linarith only [hwin.1, hwin.2, m0, hs0, hs1])
            (by simp only [primaryWall]; linarith)
        · exact wall_vertex_slot I hI o i ω htrack (i + 1) (Or.inr rfl) (k + 1)
            (by simp only [primaryWall]; linarith only [hwin.1, hwin.2, m0, m2, hs0, hs1])
            (by simp only [primaryWall]; linarith)
    · exact baselinePiece_dart_slot I hI o i ω htrack hd
    · exact baselinePiece_dart_slot I hI o i ω htrack hd
    · exact baselinePiece_dart_slot I hI o i ω htrack hd

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The read edges of a primary slot lie in its box.** -/
theorem slotCostEdges_subset_slotBox (I : Run P p S) (hI : Side I) (o : Fin 2) (i : ℤ) (ω : I.Ω)
    (htrack : Closure.allRoadsTrack I ω) :
    Closure.slotCostEdges hPF hp hMoment hμ I o i ω ⊆ slotBox I (primaryKey o) i := by
  have hs0 := s_pos' I
  have hs1 := s_lt_quarter' I
  intro e he
  rcases he with ((((he | he) | he) | he) | he)
  · -- the baseline window
    obtain ⟨k, hk, hkb, hka⟩ := windowEdge_clocks _ (by linarith) he
    have hstep := baseline_clock_step I hI o ω htrack k
    have hmono := P1.clock_monotone (baselineRoad I o ω) (show (k : ℝ) ≤ (k : ℝ) + 1 by linarith)
    have hk1 : ((k + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    exact mem_slotBox_of I o i hk
      (baseline_vertex_slot I o i ω htrack k (by linarith) (by linarith))
      (baseline_vertex_slot I o i ω htrack (k + 1) (by rw [hk1]; linarith) (by rw [hk1]; linarith))
  · -- the wall windows
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp he
    have hab : (i : ℝ) * Recipes.Primary.slope I - 2 - wallHeight I (primaryKey o) (i + b.val) ω ≤
        (i : ℝ) * Recipes.Primary.slope I + 3 - wallHeight I (primaryKey o) (i + b.val) ω := by
      linarith
    obtain ⟨k, hk, hkb, hka⟩ := windowEdge_clocks _ hab hb
    have hstep := wall_clock_step I hI (primaryKey o) (i + b.val) ω htrack k
    have hmono := P1.clock_monotone (Links.wall I (primaryKey o) (i + b.val) ω)
      (show (k : ℝ) ≤ (k : ℝ) + 1 by linarith)
    have hj : i + (b.val : ℤ) = i ∨ i + (b.val : ℤ) = i + 1 := by
      have := b.isLt
      interval_cases h : b.val <;> simp
    simp only [Recipes.Primary.slope, primaryWall] at hkb hka
    have hk1 : ((k + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    refine mem_slotBox_of I o i hk ?_ ?_
    · exact wall_vertex_slot I hI o i ω htrack _ hj k
        (by simp only [primaryWall]; linarith) (by simp only [primaryWall]; linarith)
    · refine wall_vertex_slot I hI o i ω htrack _ hj (k + 1) ?_ ?_ <;>
        simp only [primaryWall] <;> rw [hk1] <;> linarith
  · -- the baseline candidate
    obtain ⟨d, hd, hed⟩ := candidateEdges_dart _ he
    obtain ⟨h1, h2⟩ := baselinePiece_dart_slot I hI o i ω htrack hd
    exact mem_slotBox_of I o i hed h1 h2
  · -- the crossing candidate
    obtain ⟨d, hd, hed⟩ := candidateEdges_dart _ he
    obtain ⟨h1, h2⟩ := crossingCandidate_dart_slot I hI o i ω htrack
      (Output.primaryRoute hPF hp hMoment hμ I o i ω)
      (fun a b p h => route_of_bind I (primaryKey o) i (Recipes.Primary.primaryRow I i) ω
        (Output.selectedCode hPF hp hMoment hμ I (primaryKey o) i (Recipes.Primary.primaryRow I i) ω) h)
      hd
    exact mem_slotBox_of I o i hed h1 h2
  · -- the localized crossing candidate
    obtain ⟨d, hd, hed⟩ := candidateEdges_dart _ he
    obtain ⟨h1, h2⟩ := crossingCandidate_dart_slot I hI o i ω htrack
      (Output.localPrimaryRoute hPF hp hMoment hμ I o i ω)
      (fun a b p h => route_of_bind I (primaryKey o) i (Recipes.Primary.primaryRow I i) ω
        (Output.localSelectedCode hPF hp hMoment hμ I (primaryKey o) i
          (Recipes.Primary.primaryRow I i) ω) h)
      hd
    exact mem_slotBox_of I o i hed h1 h2

/-- **On the tracking event every edge a localized cost reads lies in its box.** -/
theorem costPieceEdges_subset (I : Run P p S) (hI : Side I) (ω : I.Ω)
    (htrack : Closure.allRoadsTrack I ω) (piece : Closure.CostPiece) :
    Closure.costPieceEdges hPF hp hMoment hμ I ω piece ⊆ Closure.costPieceBox I piece := by
  cases piece with
  | link w j row => exact linkCostEdges_subset_linkBox I hI w j row ω htrack
  | slot o i => exact slotCostEdges_subset_slotBox hPF hp hMoment hμ I hI o i ω htrack
  | cut o i => exact cutEdges_subset_cutBox I hI o i ω htrack
  | transition o side i => exact transitionCostEdges_subset I hI o side i ω htrack
  | spare o i => exact spareEdges_subset_spareBox I hI o i ω htrack

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotGeometry
