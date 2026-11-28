/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.Envelope.RawBounds

/-! # Simultaneous raw cost bounds on actual fixed-phase access windows

Selected intervals need no independence.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.Envelope

open AhlbergHoffman.Strict.R415.Integrator Roads

variable {μ : PlaneNorm}

theorem raw_window_bound_of_box (f : FlatFace μ) (env : Config) (R : ParametrizedWalk)
    (A : ℤ) (M : ℕ) (n : ℕ) (b C₀ : ℝ) (hC : 0 ≤ C₀)
    (hbox : Access.InRoadBox R (cutParameter R A) (cutParameter R (A+M+1 : ℤ)) n b C₀)
    {u v : ℝ}
    (hu : R.1.2 u ∈ Icc (A : ℝ) ((A+M : ℤ) : ℝ))
    (hv : R.1.2 v ∈ Icc (A : ℝ) ((A+M : ℤ) : ℝ)) :
    |P2.rawOccurrenceCost f.h env R u v| ≤
      P2.rawOccurrenceCost f.h env R (cutParameter R A) (cutParameter R (A+M+1 : ℤ)) +
        4*allPairsLowerDeficit μ env n b C₀ := by
  have hcuts (x : ℝ) (hx : R.1.2 x ∈ Icc (A : ℝ) ((A+M : ℤ) : ℝ)) :
      cutParameter R A ≤ x ∧ x ≤ cutParameter R (A+M+1 : ℤ) := by
    refine ⟨(P1.cutParameter_le_iff R A x).mpr hx.1, ?_⟩
    apply le_of_lt
    apply (P1.lt_cutParameter_iff R (A+M+1 : ℤ) x).mpr
    exact hx.2.trans_lt (by push_cast; linarith)
  have hab : cutParameter R A ≤ cutParameter R (A+M+1 : ℤ) :=
    monotone_cutParameter R (by exact_mod_cast (show A ≤ A+M+1 by omega))
  have hfull := (Access.rawOccurrenceCost_subinterval f env R hbox le_rfl hab le_rfl).1
  have hK := AllPairs.allPairsLowerDeficit_nonneg μ env n b hC
  have hq := Access.abs_le_add_two_mul_of_neg_le hK hfull
  rcases le_total u v with huv | hvu
  · have hs := (Access.rawOccurrenceCost_subinterval f env R hbox (hcuts u hu).1 huv (hcuts v hv).2).2.2
    linarith only [hs,hq]
  · have hs := (Access.rawOccurrenceCost_subinterval f env R hbox (hcuts v hv).1 hvu (hcuts u hu).2).2.2
    have he : |P2.rawOccurrenceCost f.h env R u v| = |P2.rawOccurrenceCost f.h env R v u| :=
      abs_sub_comm _ _
    rw [he]
    linarith only [hs,hq]

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {S : Schedule μ}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]

end AhlbergHoffman.Strict.R415.Recipes.Integrator.Envelope
