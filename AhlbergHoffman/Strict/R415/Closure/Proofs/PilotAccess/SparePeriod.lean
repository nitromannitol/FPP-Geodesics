/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.AccessTransport
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.RoadReuse
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.Integrability
import Mathlib.Tactic

/-! # Spare periods in the original weights

Under tracking, every edge of the spare road meets its nominal tracking tube at its midpoint
(`edgeAt_mem_trackingEdges`). The tube argument (`PilotPrimary.spare_tube_own`) puts that tube in
the spare band, which the fresh spare comparison retains (`PilotPrimary.retained_spareComparison`). So
the spare environment and the original weights agree on every edge of the spare road, and the
corrected spare periods in the original weights are `β` times the spare field (`ae_sparePeriod_eq`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Closure AhlbergHoffman.Strict.R415.Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

theorem beta_pos (I : Run P p S) : 0 < I.β := lt_of_lt_of_le I.hc₀ I.lower

theorem walkPoint_mid (R : ParametrizedWalk) (i : ℤ) :
    walkPoint R ((i : ℝ) + 1 / 2) =
      (1 - (1 / 2 : ℝ)) • toPlane (R.1.1 i) + (1 / 2 : ℝ) • toPlane (R.1.1 (i + 1)) := by
  have hfl : ⌊(i : ℝ) + 1 / 2⌋ = i := by
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  simp only [walkPoint, hfl]
  rw [show (i : ℝ) + 1 / 2 - (i : ℝ) = 1 / 2 by ring]

theorem displacement_spareCopy (I : Run P p S) (o : Fin 2) (ω : I.Ω) :
    Gauges.displacement I (spareCopy I o) ω = Gauges.nominalOrigin I (spareCopy I o) := by
  have hph : Gauges.phase I (spareCopy I o) ω = ⟨0, I.plan.phaseSize.pos⟩ := by
    unfold Gauges.phase
    have h : (spareCopy I o).1.2.2 ≠ RoadKind.wall := by
      show RoadKind.spare ≠ RoadKind.wall
      decide
    rw [ite_eq_right h]
  rw [Gauges.displacement, hph, PilotPrimary.offsetVector_zero, add_zero]

/-- Under tracking, every edge of a road meets its nominal tracking tube. -/
theorem edgeAt_mem_trackingEdges (I : Run P p S) (o : Fin 2) (ω : I.Ω)
    (htr : ∀ u, ‖I.plan.g.frame ((1 / (I.n : ℝ)) •
      (walkPoint (spareRoad I o ω) u - toPlane (Gauges.displacement I (spareCopy I o) ω)) -
        (spareRoad I o ω).1.2 u • Recipes.Integrator.copyDirection I (spareCopy I o))‖ ≤
      (I.plan.g.s : ℝ) / 1000) (i : ℤ) :
    edgeAt (spareRoad I o ω) i ∈ Gauges.trackingEdges I (spareCopy I o) := by
  refine ⟨_, _, rfl, (spareRoad I o ω).1.2 ((i : ℝ) + 1 / 2),
    ⟨1 / 2, by norm_num, by norm_num⟩, ?_⟩
  have h := htr ((i : ℝ) + 1 / 2)
  rw [walkPoint_mid, displacement_spareCopy] at h
  exact h

/-- **The corrected spare periods in the original weights are `β` times the spare field.** -/
theorem ae_sparePeriod_eq (hPF : IsIIDWeights P F) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ) (I : Run P p S)
    (hI : Side I) (o : Fin 2) :
    ∀ᵐ ω ∂I.Q F, ∀ k, P2.correctedPeriod I.f.h (World.weights ω) (spareRoad I o ω)
        (fun m => spareGauge hPF hp hMoment hμ I o m ω) k =
      I.β * spare hPF hp hMoment hμ I o k ω := by
  filter_upwards [Recipes.Integrator.ae_road_tracking hPF I (spareKey o) (spareCopy I o)] with ω hω
  intro k
  have hedge : ∀ i : ℤ, World.weights ω (edgeAt (spareRoad I o ω) i) =
      spareEnvironment I o ω (edgeAt (spareRoad I o ω) i) := by
    intro i
    have hmem : edgeAt (spareRoad I o ω) i ∈ Gauges.retained I (spareComparisonKey o) := by
      rw [PilotPrimary.retained_spareComparison]
      exact PilotPrimary.spare_tube_own I hI o (edgeAt_mem_trackingEdges I o ω hω i)
    simp only [World.weights, spareEnvironment, Gauges.environment, World.environment,
      World.environmentCoordinate]
    rw [ite_eq_left hmem]
  have hmono : cutParameter (spareRoad I o ω) (k : ℝ) ≤
      cutParameter (spareRoad I o ω) ((k : ℝ) + 1) :=
    P1.cutParameter_mono _ (by linarith)
  unfold spare
  rw [mul_div_cancel₀ _ (beta_pos I).ne']
  simp only [P2.correctedPeriod]
  rw [rawOccurrenceCost_env_congr I.f.h (spareRoad I o ω)
    (K₀ := ⌊cutParameter (spareRoad I o ω) (k : ℝ)⌋)
    (K₁ := ⌈cutParameter (spareRoad I o ω) ((k : ℝ) + 1)⌉)
    (fun i _ _ => hedge i) (Int.floor_le _) (hmono.trans (Int.le_ceil _))
    ((Int.floor_le _).trans hmono) (Int.le_ceil _)]

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
