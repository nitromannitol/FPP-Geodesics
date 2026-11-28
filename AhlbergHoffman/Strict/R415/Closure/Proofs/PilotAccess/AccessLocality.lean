/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.AccessNear
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.WorldLocal
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.SpareGeometry
import Mathlib.Tactic

/-! # Locality of the near labels of an access cell

Two samples agreeing on the declared neighbourhood of a cell give every near label: the same phase
(`phase_copy_agree`), road records that agree on a window up to an index shift (`windowShift_near`,
`AdmissibleRoad.locality`), the same weights on the edges traversed by the first sample's road when
it tracks its nominal line (`env_agree_near`), and the same marked gauges (the
gauge of a comparison copy does not read its own phase coordinate, `phasedGauge_congr_access`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Access AhlbergHoffman.Strict.R415.Closure
  AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
  AhlbergHoffman.Strict.R415.Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Coordinates -/

theorem location_envCoord (I : Run P p S) (T : Set Edge) (w : WorldKey) (e : Edge) :
    Gauges.primitiveLocation I (World.environmentCoordinate T w e) = Output.edgeMidpoint e := by
  rw [PilotReplacement.gauges_primitiveLocation_eq]
  rfl

theorem envCoord_spatial (I : Run P p S) (T : Set Edge) (w : WorldKey) (e : Edge) :
    (World.environmentCoordinate T w e : I.Coord) ∈ spatialSet I := by
  intro k h
  cases h

theorem seed_spatial (I : Run P p S) (r : RoadCopy I.periods I.plan.phaseSize) (i : I.U.Index) :
    (.inr (.inl (r, i)) : I.Coord) ∈ spatialSet I := by
  intro k h
  cases h

theorem edgeMidpoint_edgeAt (R : ParametrizedWalk) (k : ℤ) :
    Output.edgeMidpoint (edgeAt R k) = walkPoint R ((k : ℝ) + 1 / 2) := by
  rw [PilotReplacement.edgeMidpoint_eq (edgeAt R k) rfl]
  have hfl : ⌊(k : ℝ) + 1 / 2⌋ = k := by
    rw [Int.floor_eq_iff]; constructor <;> linarith
  simp only [walkPoint, hfl]
  rw [show (k : ℝ) + 1 / 2 - (k : ℝ) = 1 / 2 by ring]
  module

/-! ### Phases and roads -/

theorem phase_copy_agree (I : Run P p S) (o : Fin 2) {Lr R : ℕ} (c : ℤ × ℤ) {ℓ : RoadLabel}
    (hℓ : ℓ ∈ nearLabels Lr c) (hLR : Lr ≤ R) {x x' : I.Ω}
    (hagree : ∀ q ∈ RealizedAccess.neighborhood I o R c, x q = x' q) :
    Gauges.phase I (RealizedAccess.copy I o ℓ) x = Gauges.phase I (RealizedAccess.copy I o ℓ) x' := by
  by_cases hf : ℓ.family = 1
  · rw [copy_of_family_eq I o ℓ hf]
    apply PilotReplacement.phase_congr
    apply hagree
    apply wallPhase_mem_neighborhood
    have h := index_of_mem_nearLabels hℓ
    have hf0 : ℓ.family ≠ 0 := by rw [hf]; decide
    rw [ite_eq_right hf0] at h
    exact h.trans (by exact_mod_cast hLR)
  · rw [copy_of_family_ne I o ℓ hf, phase_compCopy, phase_compCopy]

theorem roadAtPhase_eq_world (I : Run P p S) (w : WorldKey) (r : RoadCopy I.periods I.plan.phaseSize)
    (a : Fin (I.plan.phaseSize : ℕ)) :
    Gauges.roadAtPhase I w r a = World.road
      (Recipes.Integrator.LocalComparison.inputRoad I (Gauges.copyOrientation I r))
      (Gauges.retained I (Gauges.inputWorld I w r)) (Gauges.inputWorld I w r)
      (Gauges.seedCopy I r (Gauges.nominalOrigin I r +
        Gauges.offsetVector I (I.periods (Gauges.copyOrientation I r)) a))
      (Gauges.nominalOrigin I r + Gauges.offsetVector I (I.periods (Gauges.copyOrientation I r)) a) := by
  obtain ⟨r1, r2⟩ := r
  cases r2 <;> rfl

theorem copyDirection_eq_direction (I : Run P p S) (r : RoadCopy I.periods I.plan.phaseSize) :
    Recipes.Integrator.copyDirection I r =
      Recipes.Integrator.LocalComparison.direction I (Gauges.copyOrientation I r) := by
  unfold Recipes.Integrator.copyDirection
  generalize Gauges.copyOrientation I r = o
  fin_cases o <;> rfl

theorem road_eq_roadAtPhase (I : Run P p S) (o : Fin 2) (ℓ : RoadLabel) (x : I.Ω) :
    RealizedAccess.road I o ℓ x = Gauges.roadAtPhase I (RealizedAccess.world o)
      (RealizedAccess.copy I o ℓ) (Gauges.phase I (RealizedAccess.copy I o ℓ) x) x := rfl

/-! ### Window shifts of near roads -/

theorem nominal_add_offset_phase (I : Run P p S) (r : RoadCopy I.periods I.plan.phaseSize)
    (ω : I.Ω) :
    Gauges.nominalOrigin I r + Gauges.offsetVector I (I.periods (Gauges.copyOrientation I r))
      (Gauges.phase I r ω) = Gauges.displacement I r ω := rfl

/-- **Window shifts of near roads.** -/
theorem windowShift_near (I : Run P p S)
    (hdiv : Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (hfine : Fine I) (o : Fin 2)
    {Lr R : ℕ} (c : ℤ × ℤ) {ℓ : RoadLabel} (hℓ : ℓ ∈ nearLabels Lr c) (hLR : Lr ≤ R) {x x' : I.Ω}
    (hagree : ∀ q ∈ RealizedAccess.neighborhood I o R c, x q = x' q) {a₀ b₀ M : ℝ} (hab : a₀ < b₀)
    (ha : |a₀ - RealizedAccess.centerLevel I o ℓ c x| ≤ M)
    (hb : |b₀ - RealizedAccess.centerLevel I o ℓ c x| ≤ M) (hR : M + Lr + 21 + 1 ≤ R) :
    ∃ d, PilotReplacement.WindowShift (RealizedAccess.road I o ℓ x) (RealizedAccess.road I o ℓ x')
      a₀ b₀ d := by
  have hph := phase_copy_agree I o c hℓ hLR hagree
  have hdir : comparisonFrame I o (Recipes.Integrator.LocalComparison.direction I
      (Gauges.copyOrientation I (RealizedAccess.copy I o ℓ))) = Pi.single (labAxis ℓ) 1 := by
    rw [← copyDirection_eq_direction]
    exact comparisonFrame_copyDirection I o ℓ
  have htt : ∀ t ∈ Icc a₀ b₀, |t - RealizedAccess.centerLevel I o ℓ c x| ≤ M := by
    intro t ht
    rw [abs_le] at ha hb ⊢
    constructor <;> linarith [ht.1, ht.2, ha.1, hb.2]
  rw [road_eq_roadAtPhase, road_eq_roadAtPhase, ← hph, roadAtPhase_eq_world,
    nominal_add_offset_phase]
  refine PilotReplacement.worldRoad_windowShift I _ _ _ _ _ hab _ ?_ ?_ x x' hagree
  · intro e he
    obtain ⟨x₁, y₁, hxy, θ, t, ht, htube⟩ := he
    have hadj : grid.Adj x₁ y₁ := by simpa only [hxy, SimpleGraph.mem_edgeSet] using e.property
    refine near_mem_neighborhood I hdiv o c hℓ x (envCoord_spatial I _ _ _) (htt t ht) ?_ hR
    intro i
    rw [location_envCoord, Output.edgeMidpoint_edgeShift, meshV_add,
      PilotReplacement.edgeMidpoint_eq e hxy]
    have h1 := meshV_near I o hdir htube i
    have h2 := abs_meshV_le_fine I hfine o ((1 / 2 : ℝ) • (toPlane x₁ + toPlane y₁) -
      ((1 - (θ : ℝ)) • toPlane x₁ + (θ : ℝ) • toPlane y₁)) i
    have h3 := midpoint_sub_segment_norm_le_one hadj θ
    rw [meshV_sub] at h2
    simp only [Pi.add_apply, Pi.sub_apply] at h2 ⊢
    have h4 := abs_le.mp h1
    have h5 := abs_le.mp h2
    rw [abs_le]
    constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
  · intro i hi
    obtain ⟨t, ht, htube⟩ := hi
    refine near_mem_neighborhood I hdiv o c hℓ x (seed_spatial I _ _) (htt t ht) ?_ hR
    intro j
    change |meshV I o (I.U.location (I.U.shift _ i)) j - _ - _| ≤ _
    rw [I.U.location_shift, meshV_add]
    have h1 := meshV_near I o hdir htube j
    simp only [Pi.add_apply]
    have h4 := abs_le.mp h1
    rw [abs_le]
    constructor <;> linarith [h4.1, h4.2]

/-! ### Weights on the traversed edges -/

/-- **Under tracking, the weights on the edges traversed by a near road agree.** -/
theorem env_agree_near (I : Run P p S)
    (hdiv : Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (hfine : Fine I) (o : Fin 2)
    {Lr R : ℕ} (c : ℤ × ℤ) {ℓ : RoadLabel} (hℓ : ℓ ∈ nearLabels Lr c) {x x' : I.Ω}
    (hagree : ∀ q ∈ RealizedAccess.neighborhood I o R c, x q = x' q)
    (htr : ∀ u, ‖I.plan.g.frame ((1 / (I.n : ℝ)) • (walkPoint (RealizedAccess.road I o ℓ x) u -
      toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)) -
        (RealizedAccess.road I o ℓ x).1.2 u •
          Recipes.Integrator.copyDirection I (RealizedAccess.copy I o ℓ))‖ ≤ (I.plan.g.s : ℝ) / 1000)
    {A₀ B₀ M : ℝ} (hA : |A₀ - RealizedAccess.centerLevel I o ℓ c x| ≤ M)
    (hB : |B₀ - RealizedAccess.centerLevel I o ℓ c x| ≤ M)
    (hR : M + 1 + Lr + 1 / 10 + 1 ≤ R) (k : ℤ)
    (hk1 : ⌊cutParameter (RealizedAccess.road I o ℓ x) A₀⌋ ≤ k)
    (hk2 : k ≤ ⌈P1.lastParameter (RealizedAccess.road I o ℓ x) B₀⌉) :
    RealizedAccess.environment I o x' (edgeAt (RealizedAccess.road I o ℓ x) k) =
      RealizedAccess.environment I o x (edgeAt (RealizedAccess.road I o ℓ x) k) := by
  set Rd := RealizedAccess.road I o ℓ x with hRd
  -- mesh tracking of the road
  have htc : ∀ u i, |meshV I o (walkPoint Rd u) i -
      meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)) i -
        Rd.1.2 u * (Pi.single (labAxis ℓ) (1 : ℝ) : Fin 2 → ℝ) i| ≤ 1 / 10 := by
    intro u i
    have h := tracking_components I o Rd (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)
      (Recipes.Integrator.copyDirection I (RealizedAccess.copy I o ℓ)) (labAxis ℓ)
      (comparisonFrame_copyDirection I o ℓ) _ htr u i
    exact h.trans (twice_tracking_radius_le I)
  have hax : ∀ u, |meshV I o (walkPoint Rd u) (labAxis ℓ) -
      meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)) (labAxis ℓ) -
        Rd.1.2 u| ≤ 1 / 10 := by
    intro u
    have h := htc u (labAxis ℓ)
    simpa only [Pi.single_eq_same, mul_one] using h
  -- the clock at the edge's midpoint parameter
  set u := (k : ℝ) + 1 / 2 with hu_def
  have hcl1 : A₀ - 1 ≤ Rd.1.2 u := by
    have hc : cutParameter Rd A₀ - 1 < (k : ℝ) := by
      have := Int.lt_floor_add_one (cutParameter Rd A₀)
      have hk1' : (⌊cutParameter Rd A₀⌋ : ℝ) ≤ k := by exact_mod_cast hk1
      linarith
    by_cases hu : cutParameter Rd A₀ ≤ u
    · have := (P1.cutParameter_le_iff Rd A₀ u).mp hu
      linarith
    · push Not at hu
      have h1 := clock_le_of_track I hfine o hax hu.le (by linarith)
      rw [P1.clock_cutParameter] at h1
      linarith
  have hcl2 : Rd.1.2 u ≤ B₀ + 1 := by
    have hk2' : (k : ℝ) ≤ ⌈P1.lastParameter Rd B₀⌉ := by exact_mod_cast hk2
    have hc : (k : ℝ) < P1.lastParameter Rd B₀ + 1 := by
      have := Int.ceil_lt_add_one (P1.lastParameter Rd B₀)
      linarith
    by_cases hu : u ≤ P1.lastParameter Rd B₀
    · have := (P1.le_lastParameter_iff Rd B₀ u).mp hu
      linarith
    · push Not at hu
      have h1 := clock_le_of_track I hfine o hax hu.le (by linarith)
      rw [P1.clock_lastParameter] at h1
      linarith
  have ht : |Rd.1.2 u - RealizedAccess.centerLevel I o ℓ c x| ≤ M + 1 := by
    rw [abs_le] at hA hB ⊢
    constructor <;> linarith [hA.1, hB.2]
  have hmem := near_mem_neighborhood I hdiv o c hℓ x
    (envCoord_spatial I (Gauges.retained I (RealizedAccess.world o)) (RealizedAccess.world o)
      (edgeAt Rd k)) ht (fun i => by
        rw [location_envCoord, edgeMidpoint_edgeAt]
        exact htc u i) hR
  exact (hagree _ hmem).symm

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
