/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.Envelope.RawGeometry

/-! # Raw signed cost envelopes and their translated metric deficits

Every sample and every integral is on I.Ω.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.Envelope

open AhlbergHoffman.Strict.R415.Integrator Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

theorem rawOccurrenceCost_translate (h : Plane →L[ℝ] ℝ) (env : Config)
    (R : ParametrizedWalk) (z : ℤ × ℤ) (u v : ℝ) :
    P2.rawOccurrenceCost h env (P1.translateRoad R z) u v =
      P2.rawOccurrenceCost h (Shape.shift z env) R u v := by
  have he : costPrimitive env (P1.translateRoad R z) = costPrimitive (Shape.shift z env) R := by
    funext k
    apply congrArg (fun w : ℤ → ℝ => integerPrimitive w k)
    funext j
    simpa only [add_zero] using edgeWeight_reindex env (R := P1.translateRoad R z) (S := R) 0 z
      (fun i => by simp only [add_zero]; rfl) j
  unfold P2.rawOccurrenceCost P2.signedOccurrencePrimitive
  rw [he,P1.walkPoint_translate,P1.walkPoint_translate]
  simp only [map_add]
  ring

theorem rawOccurrenceCost_recenter (h : Plane →L[ℝ] ℝ) (env : Config)
    (R : ParametrizedWalk) (z : ℤ × ℤ) (u v : ℝ) :
    P2.rawOccurrenceCost h (Shape.shift z env) (P1.translateRoad R (-z)) u v =
      P2.rawOccurrenceCost h env R u v := by
  rw [rawOccurrenceCost_translate,Shape.shift_shift,add_neg_cancel,Shape.shift_zero]

end AhlbergHoffman.Strict.R415.Recipes.Integrator.Envelope
