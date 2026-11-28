/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.Envelope.FixedPeriods
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.Envelope.Interpolation

/-! # Deterministic marked windows at fixed phases -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.Envelope

open AhlbergHoffman.Strict.R415.Integrator Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

def windowSpan (L : ℕ) : ℕ := 2*L+2

theorem nearLabels_card_le (R : ℕ) (c : ℤ × ℤ) :
    (Access.nearLabels R c).card ≤ 2*(2*R+1) := by
  have h := Finset.card_image_le (f := fun q : Fin 2 × ℤ =>
    (⟨q.1,(if q.1 = 0 then c.2 else c.1)+q.2⟩ : Access.RoadLabel))
    (s := Finset.univ ×ˢ Finset.Icc (-(R : ℤ)) R)
  have hcard : (Finset.Icc (-(R : ℤ)) R).card = 2*R+1 := by
    rw [Int.card_Icc]
    omega
  calc (Access.nearLabels R c).card ≤ (Finset.univ ×ˢ Finset.Icc (-(R : ℤ)) R).card := h
    _ = 2*(2*R+1) := by rw [Finset.card_product,Finset.card_univ,Fintype.card_fin,hcard]

end AhlbergHoffman.Strict.R415.Recipes.Integrator.Envelope
