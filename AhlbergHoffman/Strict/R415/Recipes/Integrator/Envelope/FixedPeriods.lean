/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Access.Collection.Envelope
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.PhaseIntervals

/-! # Actual access period means at every deterministic phase assignment

Fixing all phases leaves every weight and private road input unchanged.
The raw period therefore has the original rule's signed period mean.
No gauge comparison hypothesis or conditional-expectation version is used.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.Envelope

open AhlbergHoffman.Strict.R415.Integrator Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

theorem environment_withPhases (I : Run P p S) (T : Set Edge) (w : WorldKey)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) :
    World.environment T w (Access.withPhases I π ω) = World.environment T w ω := by
  funext e
  change Access.withPhases I π ω (.inl _) = ω (.inl _)
  rfl

theorem worldRoad_withPhases (I : Run P p S) {v : Plane} {r₀ : ℝ}
    (R : AdmissibleRoad P I.n I.plan.g.frame v r₀ I.U) (T : Set Edge) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (z : ℤ × ℤ)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) :
    World.road R T w r z (Access.withPhases I π ω) = World.road R T w r z ω := by
  have he := environment_withPhases I T w π ω
  change P1.translateRoad (R.rule (Shape.shift z (World.environment T w (Access.withPhases I π ω)),
      fun i => Access.withPhases I π ω (.inr (.inl (r,I.U.shift z i))))) z = _
  rw [he]
  rfl

def fixedPhase (I : Run P p S) (r : RoadCopy I.periods I.plan.phaseSize)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) : Fin (I.plan.phaseSize : ℕ) :=
  if r.1.2.2 = RoadKind.wall then π (r.1.1,Gauges.copyOrigin I r) else ⟨0,I.plan.phaseSize.pos⟩

theorem phase_withPhases (I : Run P p S) (r : RoadCopy I.periods I.plan.phaseSize)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) :
    Gauges.phase I r (Access.withPhases I π ω) = fixedPhase I r π := by
  unfold Gauges.phase fixedPhase
  split_ifs <;> rfl

theorem roadAtPhase_withPhases (I : Run P p S) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (a : Fin (I.plan.phaseSize : ℕ))
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) :
    Gauges.roadAtPhase I w r a (Access.withPhases I π ω) = Gauges.roadAtPhase I w r a ω := by
  rw [LocalComparison.roadAtPhase_eq_raw]
  exact worldRoad_withPhases I _ _ _ _ _ π ω

theorem road_withPhases (I : Run P p S) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) :
    Gauges.road I w r (Access.withPhases I π ω) =
      Gauges.roadAtPhase I w r (fixedPhase I r π) ω := by
  rw [Gauges.road, phase_withPhases, roadAtPhase_withPhases]

variable (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

end AhlbergHoffman.Strict.R415.Recipes.Integrator.Envelope
