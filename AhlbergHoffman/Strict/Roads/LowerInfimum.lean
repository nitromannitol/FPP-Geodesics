/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.Lower
public import AhlbergHoffman.Strict.Statements.Roads.RoadInfimum

/-! # Positive lower bound for the `EReal` road infimum

Every actual road pair has the
uniform positive mean bound. An empty admissible class retains infimum top.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Roads

theorem exists_roadInfimum_lower
    {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1/2 : ℝ≥0∞))
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) (f : FlatFace μ) :
    ∃ η c : ℝ, 0 < η ∧ 0 < c ∧ ∀ g : RoadGeometry f,
      ‖g.frame.symm (Pi.single 0 1)-f.a‖ < η →
      ‖g.frame.symm (Pi.single 1 1)-f.b‖ < η → (g.s : ℝ) < η →
        ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → (c : EReal) ≤ roadInfimum P f g n := by
  obtain ⟨η, c, hη, hc, hbound⟩ := exists_uniform_rectangle_mean_lower hPF p hp hMoment hAtom hμ f
  refine ⟨η, c, hη, hc, ?_⟩
  intro g ha hb hs
  obtain ⟨N, hN⟩ := hbound g ha hb hs
  refine ⟨N, ?_⟩
  intro n hn
  unfold roadInfimum
  apply le_sInf
  rintro β ⟨U, RA, RB, rfl⟩
  apply EReal.coe_le_coe_iff.mpr
  simpa only [rectangleMean, signedPeriod, roadCut, Int.cast_zero, zero_add] using hN n hn U RA RB

end AhlbergHoffman.Strict.Roads
