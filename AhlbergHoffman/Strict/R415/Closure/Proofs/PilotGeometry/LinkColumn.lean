/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotGeometry.WallLocality
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.LinkData
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts.LinkMeasurability
public import AhlbergHoffman.Strict.R415.Closure.Defs.CostPieces
public import AhlbergHoffman.Strict.R415.Closure.Defs.LinkSupport
import Mathlib.Tactic

/-! # A local representative of an entire phased link column

The phased link infimum is `infOf` of its data (`phasedInfimum_eq_infOf`): the two walls, their
centers, the two phased marked-gauge sequences and the environment. A crossing cost reads the
environment only on the edges of the two walls and on the crossing edges of its path
(`costOf_congr`). For two samples agreeing on the column strip of radius `linkColumnRadius`:

* the walls agree (`wall_eq_of_agree`), hence so do their phases and centers;
* the phased marked gauges agree (their supports lie in the strip, `phasedSupport_subset_column`);
* on the tracking event of the two walls every wall edge lies within `24` columns, and every
  crossing edge lies within `5` columns, by the deterministic strip condition of a crossing.

So the whole row sequence at the sample merged with a fixed exterior is a measurable function of
the strip that equals the row sequence on the tracking event (`measurable_link_column`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotGeometry

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
open AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
  (comparisonFrame norm_comparisonFrame_le comparisonFrame_meshPoint direction wallPhaseOrigin)

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### The edges read by a crossing cost -/

/-- The edge of a walk at index `k`. -/
def walkEdge (R : ParametrizedWalk) (k : ℤ) : Edge := ⟨s(R.1.1 k, R.1.1 (k + 1)), R.2.1 k⟩

theorem costPrimitive_congr {env₁ env₂ : Config} {R : ParametrizedWalk}
    (hR : ∀ k, env₁ (walkEdge R k) = env₂ (walkEdge R k)) :
    Roads.costPrimitive env₁ R = Roads.costPrimitive env₂ R := by
  unfold Roads.costPrimitive
  congr 1
  funext k
  exact congrArg (fun t : ℝ≥0 => (t : ℝ)) (hR k)

theorem rawOccurrenceCost_congr (h : Plane →L[ℝ] ℝ) {env₁ env₂ : Config} {R : ParametrizedWalk}
    (hR : ∀ k, env₁ (walkEdge R k) = env₂ (walkEdge R k)) (u v : ℝ) :
    P2.rawOccurrenceCost h env₁ R u v = P2.rawOccurrenceCost h env₂ R u v := by
  simp only [P2.rawOccurrenceCost, P2.signedOccurrencePrimitive, costPrimitive_congr hR]

theorem interpolatedGauge_congr (h : Plane →L[ℝ] ℝ) {env₁ env₂ : Config} {R : ParametrizedWalk}
    (hR : ∀ k, env₁ (walkEdge R k) = env₂ (walkEdge R k)) (g : ℤ → ℝ) (u : ℝ) :
    P2.interpolatedGauge h env₁ R g u = P2.interpolatedGauge h env₂ R g u := by
  simp only [P2.interpolatedGauge, P2.gaugeInPeriod, P2.correctedPeriod,
    rawOccurrenceCost_congr h hR]

theorem metricGraphWalkCost_congr {env₁ env₂ : Config} :
    ∀ {x y : MetricGraphPoint} (path : MetricGraphWalk x y),
      (∀ e ∈ Closure.crossingEdges path, env₁ e = env₂ e) →
        metricGraphWalkCost env₁ path = metricGraphWalkCost env₂ path
  | _, _, .nil _, _ => rfl
  | _, _, .cons step tail, h => by
    have ht := metricGraphWalkCost_congr tail fun e he => h e (Or.inr he)
    simp only [metricGraphWalkCost, ht]
    congr 1
    unfold metricGraphStepCost
    by_cases hf : step.startFraction = step.endFraction
    · rw [hf, sub_self, nnnorm_zero, zero_mul, zero_mul]
    · rw [h _ (Or.inl (by simp only [hf, ite_false, Set.mem_singleton_iff]))]

theorem costOf_congr (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) {env₁ env₂ : Config}
    (g₀ g₁ : ℤ → ℝ) (W₀ W₁ : ParametrizedWalk) (c₀ c₁ : ℝ)
    (h0 : ∀ k, env₁ (walkEdge W₀ k) = env₂ (walkEdge W₀ k))
    (h1 : ∀ k, env₁ (walkEdge W₁ k) = env₂ (walkEdge W₁ k))
    (c : PilotReplacement.CrossingOf I w j row W₀ W₁ c₀ c₁)
    (hc : ∀ e ∈ Closure.crossingEdges c.path, env₁ e = env₂ e) :
    PilotReplacement.costOf I w j row env₁ g₀ g₁ W₀ W₁ c₀ c₁ c =
      PilotReplacement.costOf I w j row env₂ g₀ g₁ W₀ W₁ c₀ c₁ c := by
  unfold PilotReplacement.costOf
  rw [rawOccurrenceCost_congr I.f.h h0, rawOccurrenceCost_congr I.f.h h1,
    metricGraphWalkCost_congr c.path hc, interpolatedGauge_congr I.f.h h0,
    interpolatedGauge_congr I.f.h h1]

theorem infOf_congr_env (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) {env₁ env₂ : Config}
    (g₀ g₁ : ℤ → ℝ) (W₀ W₁ : ParametrizedWalk) (c₀ c₁ : ℝ)
    (h0 : ∀ k, env₁ (walkEdge W₀ k) = env₂ (walkEdge W₀ k))
    (h1 : ∀ k, env₁ (walkEdge W₁ k) = env₂ (walkEdge W₁ k))
    (hc : ∀ c : PilotReplacement.CrossingOf I w j row W₀ W₁ c₀ c₁,
      ∀ e ∈ Closure.crossingEdges c.path, env₁ e = env₂ e) :
    PilotReplacement.infOf I w j row env₁ g₀ g₁ W₀ W₁ c₀ c₁ =
      PilotReplacement.infOf I w j row env₂ g₀ g₁ W₀ W₁ c₀ c₁ := by
  unfold PilotReplacement.infOf
  exact iInf_congr fun c => by rw [costOf_congr I w j row g₀ g₁ W₀ W₁ c₀ c₁ h0 h1 c (hc c)]

/-! ### Geometry of the read edges -/

theorem primitiveLocation_environmentCoordinate (I : Run P p S) (T : Set Edge) (w : WorldKey)
    (e : Edge) (a b : ℤ × ℤ) (he : e.1 = s(a, b)) :
    Gauges.primitiveLocation I (World.environmentCoordinate T w e) =
      (1 / 2 : ℝ) • (toPlane a + toPlane b) := by
  change Sym2.lift _ e.1 = _
  rw [he]
  rfl

/-- A primitive whose mesh column is within `C` of `j` has its cell column within `C + 1`. -/
theorem cell_column_le (I : Run P p S) (kind : WorldKind) (o : Fin 2) (j : ℤ) (i : I.Coord)
    (C : ℤ)
    (h : |comparisonFrame I o ((1 / (I.n : ℝ)) • Gauges.primitiveLocation I i) 0 - j| ≤ C) :
    |(Gauges.cell I (Gauges.worldKey kind o 0) ⟨0, I.plan.phaseSize.pos⟩ i).1 - j| ≤ C + 1 := by
  set x := comparisonFrame I o ((1 / (I.n : ℝ)) • Gauges.primitiveLocation I i) 0
  have hcell : (Gauges.cell I (Gauges.worldKey kind o 0) ⟨0, I.plan.phaseSize.pos⟩ i).1 = ⌊x⌋ := by
    simp only [Gauges.cell, comparisonFrame_meshPoint]
    rfl
  rw [hcell]
  have hx := abs_le.mp h
  have h0 := Int.floor_le x
  have h1 := Int.lt_floor_add_one x
  have hl : ((j - C - 1 : ℤ) : ℝ) < (⌊x⌋ : ℝ) + 1 := by push_cast; linarith only [hx.1, h1]
  have hu : (⌊x⌋ : ℝ) ≤ ((j + C : ℤ) : ℝ) := by push_cast; linarith only [hx.2, h0]
  have hl' : j - C - 1 < ⌊x⌋ + 1 := by exact_mod_cast hl
  have hu' : ⌊x⌋ ≤ j + C := by exact_mod_cast hu
  exact abs_le.mpr ⟨by omega, by omega⟩

theorem copyDirection_wallCopy (I : Run P p S) (kind : WorldKind) (o : Fin 2) (j : ℤ) :
    Recipes.Integrator.copyDirection I (Gauges.wallCopy I (Gauges.worldKey kind o 0) j) =
      direction I (Gauges.transverse o) := by
  rw [Recipes.Integrator.copyDirection, copyOrientation_eq_transverse]
  fin_cases o <;> rfl

/-- **On the tracking event every edge of a canonical wall lies within `23` columns.** -/
theorem wall_edge_column (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (kind : WorldKind) (o : Fin 2) (j : ℤ) (ω : I.Ω) (T : Set Edge) (w' : WorldKey)
    (htrack : ∀ u : ℝ,
      ‖I.plan.g.frame ((1 / (I.n : ℝ)) •
        (walkPoint (Links.wall I (Gauges.worldKey kind o 0) j ω) u -
          toPlane (Gauges.displacement I (Gauges.wallCopy I (Gauges.worldKey kind o 0) j) ω)) -
        (Links.wall I (Gauges.worldKey kind o 0) j ω).1.2 u •
          Recipes.Integrator.copyDirection I (Gauges.wallCopy I (Gauges.worldKey kind o 0) j))‖ ≤
        (I.plan.g.s : ℝ) / 1000)
    (k : ℤ) :
    |(Gauges.cell I (Gauges.worldKey kind o 0) ⟨0, I.plan.phaseSize.pos⟩
      (World.environmentCoordinate T w' (walkEdge (Links.wall I (Gauges.worldKey kind o 0) j ω) k))).1 -
        j| ≤ 23 := by
  set W := Links.wall I (Gauges.worldKey kind o 0) j ω
  set b := Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o 0) j) ω
  have hmid : walkPoint W ((k : ℝ) + 1 / 2) = (1 / 2 : ℝ) • (toPlane (W.1.1 k) + toPlane (W.1.1 (k + 1))) := by
    have hf : ⌊(k : ℝ) + 1 / 2⌋ = k := by
      rw [Int.floor_eq_iff]; constructor <;> linarith
    simp only [walkPoint, hf]
    module
  have hloc := primitiveLocation_environmentCoordinate I T w' (walkEdge W k) (W.1.1 k) (W.1.1 (k + 1)) rfl
  have ht := htrack ((k : ℝ) + 1 / 2)
  rw [hmid, copyDirection_wallCopy] at ht
  have hdisp : Gauges.displacement I (Gauges.wallCopy I (Gauges.worldKey kind o 0) j) ω =
      wallPhaseOrigin I (Gauges.worldKey kind o 0) j b := rfl
  rw [hdisp] at ht
  have hs : (I.plan.g.s : ℝ) < 1 / 4 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr I.plan.g.s_lt
    simpa using h
  have hs0 : (0 : ℝ) < I.plan.g.s := by exact_mod_cast I.plan.g.s_pos
  set X : Plane := (1 / (I.n : ℝ)) • ((1 / 2 : ℝ) • (toPlane (W.1.1 k) + toPlane (W.1.1 (k + 1))) -
      toPlane (wallPhaseOrigin I (Gauges.worldKey kind o 0) j b)) -
    W.1.2 ((k : ℝ) + 1 / 2) • direction I (Gauges.transverse o) with hXdef
  have hX : |comparisonFrame I o X 0| ≤ 2 * ((I.plan.g.s : ℝ) / 1000) := by
    have h := (norm_le_pi_norm (comparisonFrame I o X) 0).trans
      ((norm_comparisonFrame_le I o X).trans (mul_le_mul_of_nonneg_left ht (by norm_num)))
    rwa [Real.norm_eq_abs] at h
  refine cell_column_of_tube I hdiv kind o j b _ (W.1.2 ((k : ℝ) + 1 / 2)) ?_
  rw [hloc]
  have hlin : comparisonFrame I o ((1 / (I.n : ℝ)) •
        ((1 / 2 : ℝ) • (toPlane (W.1.1 k) + toPlane (W.1.1 (k + 1))))) 0 -
      comparisonFrame I o ((1 / (I.n : ℝ)) •
        toPlane (wallPhaseOrigin I (Gauges.worldKey kind o 0) j b)) 0 -
      W.1.2 ((k : ℝ) + 1 / 2) * comparisonFrame I o (direction I (Gauges.transverse o)) 0 =
      comparisonFrame I o X 0 := by
    simp only [hXdef, map_sub, map_smul, smul_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hlin]
  nlinarith

/-- The crossing edges of a metric-graph walk lie within one unit of a segment start point. -/
theorem crossingEdge_near_segment : ∀ {x y : MetricGraphPoint} (path : MetricGraphWalk x y)
    (e : Edge), e ∈ Closure.crossingEdges path →
      ∃ a b : ℤ × ℤ, e.1 = s(a, b) ∧ ∃ i : Fin (Links.segments path).length,
        ‖(1 / 2 : ℝ) • (toPlane a + toPlane b) -
          Links.segmentPoint ((Links.segments path).get i) 0‖ ≤ 1
  | _, _, .nil _, e, he => by simp [Closure.crossingEdges] at he
  | x, _, .cons step tail, e, he => by
    rcases he with he | he
    · by_cases hf : step.startFraction = step.endFraction
      · simp [hf] at he
      · simp only [hf, ite_false, Set.mem_singleton_iff] at he
        subst he
        refine ⟨step.startVertex, step.endVertex, rfl, ⟨0, by simp [Links.segments]⟩, ?_⟩
        have hseg : Links.segmentPoint ((Links.segments (MetricGraphWalk.cons step tail)).get
            ⟨0, by simp [Links.segments]⟩) 0 = x.val := by
          simp [Links.segments, Links.segmentPoint]
        rw [hseg, step.start_eq]
        exact Recipes.Integrator.LinkCoding.MomentEstimates.midpoint_sub_segment_norm_le_one
          step.adjacent step.startFraction
    · obtain ⟨a, b, hab, i, hi⟩ := crossingEdge_near_segment tail e he
      refine ⟨a, b, hab, ⟨i.val + 1, by simp [Links.segments]⟩, ?_⟩
      simpa [Links.segments] using hi

/-- **Every crossing edge lies within `5` columns of the link**, by the strip condition. -/
theorem crossingEdge_column (I : Run P p S)
    (hfine : 100 * (1 + ‖I.plan.g.frame.toContinuousLinearMap‖) ≤ (I.n : ℝ))
    (kind : WorldKind) (o : Fin 2) (j : ℤ) (row : ℝ) (W₀ W₁ : ParametrizedWalk) (c₀ c₁ : ℝ)
    (c : PilotReplacement.CrossingOf I (Gauges.worldKey kind o 0) j row W₀ W₁ c₀ c₁)
    (e : Edge) (he : e ∈ Closure.crossingEdges c.path) (T : Set Edge) (w' : WorldKey) :
    |(Gauges.cell I (Gauges.worldKey kind o 0) ⟨0, I.plan.phaseSize.pos⟩
      (World.environmentCoordinate T w' e)).1 - j| ≤ 5 := by
  obtain ⟨a, b, hab, i, hi⟩ := crossingEdge_near_segment c.path e he
  set q := Links.segmentPoint ((Links.segments c.path).get i) 0
  have hstrip := c.strip i 0
  rw [Links.columnCoordinate_worldKey_zero, Links.coordinates_eq_meshPoint,
    comparisonFrame_meshPoint] at hstrip
  simp only at hstrip
  set X := comparisonFrame I o ((1 / (I.n : ℝ)) • q) 0
  have hs0 : (0 : ℝ) < I.plan.g.s := by exact_mod_cast I.plan.g.s_pos
  have hs1 : (I.plan.g.s : ℝ) < 1 / 4 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr I.plan.g.s_lt
    simpa using h
  have hden : (15 : ℝ) / 16 ≤ 1 - (I.plan.g.s : ℝ) ^ 2 := by nlinarith
  have hXl : (j : ℝ) - 1 ≤ X := by nlinarith [hstrip.1]
  have hXu : X ≤ (j : ℝ) + 2 := by nlinarith [hstrip.2]
  rw [← sub_nonneg] at hi
  have hfr := norm_frame_scaled_le_one' I hfine (sub_nonneg.mp hi |> fun h => by
    simpa only [norm_sub_rev] using h)
  have hcf := (norm_comparisonFrame_le I o _).trans (mul_le_mul_of_nonneg_left hfr (by norm_num))
  have hcf0 := (norm_le_pi_norm _ 0).trans hcf
  simp only [smul_sub, map_sub, Pi.sub_apply, Real.norm_eq_abs] at hcf0
  have hloc := primitiveLocation_environmentCoordinate I T w' e a b hab
  apply cell_column_le I kind o j _ 4
  rw [hloc]
  have h2 := abs_le.mp hcf0
  exact abs_le.mpr ⟨by push_cast; linarith [h2.1, h2.2], by push_cast; linarith [h2.1, h2.2]⟩

/-! ### Column strips -/

theorem columnSupport_mono (I : Run P p S) (w : WorldKey) {j j' : ℤ} {D D' : ℕ}
    (h : |j' - j| + D' ≤ D) :
    Gauges.columnSupport I w j' D' ⊆ Gauges.columnSupport I w j D := by
  intro i hi
  change |(Gauges.cell I w ⟨0, I.plan.phaseSize.pos⟩ i).1 - j'| ≤ D' at hi
  change |(Gauges.cell I w ⟨0, I.plan.phaseSize.pos⟩ i).1 - j| ≤ D
  have := abs_sub_le (Gauges.cell I w ⟨0, I.plan.phaseSize.pos⟩ i).1 j' j
  linarith

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem phasedInfimum_eq_infOf (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) :
    Closure.Improvement.phasedInfimum hPF hp hMoment hμ I w j row ω =
      PilotReplacement.infOf I w j row (Gauges.environment I w ω)
        (Closure.Improvement.phasedMarkedGauge hPF hp hMoment hμ I w j ω)
        (Closure.Improvement.phasedMarkedGauge hPF hp hMoment hμ I w (j + 1) ω)
        (Links.wall I w j ω) (Links.wall I w (j + 1) ω)
        (Links.center I w j row ω) (Links.center I w (j + 1) row ω) := by
  unfold Closure.Improvement.phasedInfimum PilotReplacement.infOf
  exact ((PilotReplacement.crossingEquiv I w j row ω).iInf_congr fun _ => rfl)

/-- **Two samples agreeing on the link column strip have the same row values on the tracking
event of the two walls.** -/
theorem phasedRowValue_eq_of_agree (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100 * (1 + ‖I.plan.g.frame.toContinuousLinearMap‖) ≤ (I.n : ℝ))
    (o : Fin 2) (j : ℤ) {x ω : I.Ω}
    (hxJ : ∀ i ∈ Gauges.columnSupport I (Gauges.worldKey WorldKind.primary o 0) j
      (Closure.linkColumnRadius I), x i = ω i)
    (h0 : ∀ u : ℝ,
      ‖I.plan.g.frame ((1 / (I.n : ℝ)) •
        (walkPoint (Links.wall I (Gauges.worldKey WorldKind.primary o 0) j ω) u -
          toPlane (Gauges.displacement I
            (Gauges.wallCopy I (Gauges.worldKey WorldKind.primary o 0) j) ω)) -
        (Links.wall I (Gauges.worldKey WorldKind.primary o 0) j ω).1.2 u •
          Recipes.Integrator.copyDirection I
            (Gauges.wallCopy I (Gauges.worldKey WorldKind.primary o 0) j))‖ ≤
        (I.plan.g.s : ℝ) / 1000)
    (h1 : ∀ u : ℝ,
      ‖I.plan.g.frame ((1 / (I.n : ℝ)) •
        (walkPoint (Links.wall I (Gauges.worldKey WorldKind.primary o 0) (j + 1) ω) u -
          toPlane (Gauges.displacement I
            (Gauges.wallCopy I (Gauges.worldKey WorldKind.primary o 0) (j + 1)) ω)) -
        (Links.wall I (Gauges.worldKey WorldKind.primary o 0) (j + 1) ω).1.2 u •
          Recipes.Integrator.copyDirection I
            (Gauges.wallCopy I (Gauges.worldKey WorldKind.primary o 0) (j + 1)))‖ ≤
        (I.plan.g.s : ℝ) / 1000)
    (k : ℤ) :
    Closure.Improvement.phasedRowValue hPF hp hMoment hμ I
        (Gauges.worldKey WorldKind.primary o 0) j k x =
      Closure.Improvement.phasedRowValue hPF hp hMoment hμ I
        (Gauges.worldKey WorldKind.primary o 0) j k ω := by
  set w := Gauges.worldKey WorldKind.primary o 0
  set D := Closure.linkColumnRadius I
  set R := Closure.Improvement.phasedRadius I
  have hD : D = 4 * R + 3 + 32 := rfl
  have hD23 : 23 ≤ D := by omega
  have hJ1 : Gauges.columnSupport I w (j + 1) 23 ⊆ Gauges.columnSupport I w j D :=
    columnSupport_mono I w (by simp only [add_sub_cancel_left, abs_one]; push_cast; omega)
  -- walls
  have hw0 : Links.wall I w j x = Links.wall I w j ω :=
    wall_eq_of_agree I hdiv hfine WorldKind.primary o j hD23 hxJ
  have hw1 : Links.wall I w (j + 1) x = Links.wall I w (j + 1) ω :=
    wall_eq_of_agree I hdiv hfine WorldKind.primary o (j + 1) le_rfl fun i hi => hxJ i (hJ1 hi)
  -- phases and centers
  have hkey (j' : ℤ) (hj' : |j' - j| ≤ 1) :
      x (Access.phaseCoord I (Gauges.phaseKey I (Gauges.wallCopy I w j'))) =
        ω (Access.phaseCoord I (Gauges.phaseKey I (Gauges.wallCopy I w j'))) := by
    refine hxJ _ ?_
    change |(Gauges.cell I w ⟨0, I.plan.phaseSize.pos⟩
      (Access.phaseCoord I (Gauges.phaseKey I (Gauges.wallCopy I w j')))).1 - j| ≤ D
    rw [Gauges.cell_phaseKey_wallCopy]
    exact hj'.trans (by exact_mod_cast (by omega : 1 ≤ D))
  have hph0 := Proofs.PilotPorts.phase_eq_of_key I _ x ω (hkey j (by simp))
  have hph1 := Proofs.PilotPorts.phase_eq_of_key I _ x ω (hkey (j + 1) (by simp))
  set row : ℝ := (k : ℝ) / (I.plan.phaseSize : ℝ)
  have hc0 : Links.center I w j row x = Links.center I w j row ω := by
    simp only [Links.center, Gauges.displacement, hw0, hph0]
  have hc1 : Links.center I w (j + 1) row x = Links.center I w (j + 1) row ω := by
    simp only [Links.center, Gauges.displacement, hw1, hph1]
  -- gauges
  have hgauge (j' : ℤ) (hj' : |j' - j| ≤ 1) :
      Closure.Improvement.phasedMarkedGauge hPF hp hMoment hμ I w j' x =
        Closure.Improvement.phasedMarkedGauge hPF hp hMoment hμ I w j' ω := by
    funext r
    refine Proofs.PilotPorts.phasedGauge_dependsOn hPF hp hMoment hμ I hdiv _ x ω fun i hi => hxJ i ?_
    have hs := Proofs.PilotPorts.phasedSupport_subset_column I WorldKind.primary o j' r hi
    refine columnSupport_mono I w ?_ hs
    have : Closure.phasedColumnRadius I = 4 * R + 3 := rfl
    rw [this]
    push_cast
    omega
  have hg0 := hgauge j (by simp)
  have hg1 := hgauge (j + 1) (by simp)
  -- the environment on the read edges
  have henv (e : Edge) (he : |(Gauges.cell I w ⟨0, I.plan.phaseSize.pos⟩
      (World.environmentCoordinate (Gauges.retained I w) w e)).1 - j| ≤ D) :
      Gauges.environment I w x e = Gauges.environment I w ω e :=
    hxJ _ he
  unfold Closure.Improvement.phasedRowValue
  rw [phasedInfimum_eq_infOf, phasedInfimum_eq_infOf, hw0, hw1, hc0, hc1, hg0, hg1]
  congr 1
  apply infOf_congr_env
  · intro r
    apply henv
    exact (wall_edge_column I hdiv WorldKind.primary o j ω _ _ h0 r).trans (by exact_mod_cast hD23)
  · intro r
    apply henv
    have h23 := wall_edge_column I hdiv WorldKind.primary o (j + 1) ω (Gauges.retained I w) w h1 r
    have := abs_sub_le (Gauges.cell I w ⟨0, I.plan.phaseSize.pos⟩
      (World.environmentCoordinate (Gauges.retained I w) w
        (walkEdge (Links.wall I w (j + 1) ω) r))).1 (j + 1) j
    have h1' : |j + 1 - j| = 1 := by simp
    linarith
  · intro c e he
    apply henv
    exact (crossingEdge_column I hfine WorldKind.primary o j row _ _ _ _ c e he _ _).trans
      (by exact_mod_cast (by omega : 5 ≤ D))

/-- **A measurable representative of the entire phased link column.** -/
theorem measurable_link_column (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100 * (1 + ‖I.plan.g.frame.toContinuousLinearMap‖) ≤ (I.n : ℝ))
    (o : Fin 2) (j : ℤ) :
    ∃ Y : I.Ω → ℤ → ℝ,
      Measurable[World.observation (Gauges.columnSupport I (Gauges.worldKey WorldKind.primary o 0) j
        (Closure.linkColumnRadius I))] Y ∧
      Y =ᵐ[I.Q F] (fun ω k => Closure.Improvement.phasedRowValue hPF hp hMoment hμ I
        (Gauges.worldKey WorldKind.primary o 0) j k ω) := by
  set w := Gauges.worldKey WorldKind.primary o 0
  set J := Gauges.columnSupport I w j (Closure.linkColumnRadius I)
  let y₀ : I.Ω := Classical.choice (nonempty_of_isProbabilityMeasure (I.Q F))
  have hmerge : Measurable[World.observation J] (fun x : I.Ω => Access.merge J x y₀) := by
    refine @measurable_pi_iff _ _ _ (World.observation J) _ _ |>.2 fun i => ?_
    by_cases hi : i ∈ J
    · simp only [Access.merge, hi, ite_true]
      exact World.measurable_coordinate hi
    · simp only [Access.merge, hi, ite_false]
      exact @measurable_const _ _ _ (World.observation J) _
  refine ⟨fun ω k => Closure.Improvement.phasedRowValue hPF hp hMoment hμ I w j k
    (Access.merge J ω y₀), ?_, ?_⟩
  · refine @measurable_pi_iff _ _ _ (World.observation J) _ _ |>.2 fun k => ?_
    exact (Proofs.PilotPorts.measurable_toReal_phasedInfimum hPF hp hMoment hμ I w j _).comp hmerge
  · filter_upwards [Recipes.Integrator.ae_road_tracking hPF I w (Gauges.wallCopy I w j),
      Recipes.Integrator.ae_road_tracking hPF I w (Gauges.wallCopy I w (j + 1))] with ω h0 h1
    funext k
    exact phasedRowValue_eq_of_agree hPF hp hMoment hμ I hdiv hfine o j
      (fun i hi => by simp only [Access.merge]; exact ite_eq_left hi) h0 h1 k

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotGeometry
