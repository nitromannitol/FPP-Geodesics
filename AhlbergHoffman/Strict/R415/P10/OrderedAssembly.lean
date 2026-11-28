/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P10.Assembly
public import AhlbergHoffman.Strict.R415.P10.Improvement.MeanBudget
public import AhlbergHoffman.Strict.R415.P7.Links.Matched

/-! # `D`, `s`, `ε` precede geometry, scale and the input road

This assembly takes the
uniform physical construction as a hypothesis, then discharges the
entire choice of structural dilation, rational `s`, small `ε`, finite infima,
rescaling, and positive strict contraction factor.
-/

public noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.P10

local instance orderedOutputSampleMeasurable (U : PrivateField) : MeasurableSpace U.Sample := U.sampleMeasurable

/-- All numerical choices and the infimum and rescaling integrations are
supplied in the proof. The physical construction is a single expanded
hypothesis, with constants before every road and scale. -/
theorem contractionProperty_of_uniform_local_construction
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (p : ℝ) (hp : 1 < p) (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1/2 : ℝ≥0∞)) (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (hlocal : ∀ f : FlatFace μ, ∃ CTr ROut C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ D : ℕ+, 1000*CTr ≤ (D : ℝ) → ROut ≤ 10*(D : ℝ) →
      ∀ η : ℝ, 0 < η → ∀ s : ℚ, 0 < s → (s : ℝ) < min η (1/10) →
      ∀ ε : ℝ, 0 < ε → (D : ℝ)*C₁*s < 1/4 → (D : ℝ)*ε < 1/4 →
      ∃ g : RoadGeometry f, g.s = s ∧
        ‖g.frame.symm (Pi.single 0 1)-f.a‖ < η ∧
        ‖g.frame.symm (Pi.single 1 1)-f.b‖ < η ∧
      ∀ C : ℝ, 0 < C → ∀ c₀ : ℝ, 0 < c₀ → ∃ q N : ℕ+,
      ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n →
      ∀ r : RoadPair P f g n, c₀ ≤ pairMean P f g n r →
        pairMean P f g n r ≤ 2*C*(n : ℝ)^initializationExponent p →
      ∃ U : PrivateField,
      ∃ RA : RoadWithInputRadius P n g.frame (Roads.directionA g) (CTr*(g.s : ℝ)) ROut U,
      ∃ RB : RoadWithInputRadius P n g.frame (Roads.directionB g) (CTr*(g.s : ℝ)) ROut U,
        (∀ i : ℤ, (∫ q, ruleSignedPeriod f.h q.1 (RA.rule q) i
          ∂P.prod (Measure.infinitePi U.law)) ≤ (C₁*(s : ℝ)+ε)*pairMean P f g n r) ∧
        (∀ i : ℤ, (∫ q, ruleSignedPeriod f.h q.1 (RB.rule q) i
          ∂P.prod (Measure.infinitePi U.law)) ≤ (C₁*(s : ℝ)+ε)*pairMean P f g n r)) :
    ContractionProperty P μ := by
  apply contractionProperty_of_output_roads P F hPF p hp hMoment hAtom μ hμ
  intro f η hη
  obtain ⟨CTr,ROut,C₁,hC,hbuild⟩ := hlocal f
  obtain ⟨D,hD,hL⟩ := exists_structural_dilation CTr ROut
  obtain ⟨s,hs,hsη,ε,hε,hsD,hεD,_hpos,hhalf⟩ := exists_small_contraction_parameters D C₁ η hC hη
  obtain ⟨g,hgs,ha,hb,hbuild'⟩ := hbuild D hD hL η hη s hs hsη ε hε hsD hεD
  refine ⟨D,g,ha,hb,?_,CTr,ROut,C₁*(s : ℝ)+ε,hD,hL,
    add_nonneg (mul_nonneg hC (by exact_mod_cast hs.le)) hε.le,hhalf,hbuild'⟩
  rw [hgs]
  exact hsη.trans_le (min_le_left _ _)

end AhlbergHoffman.Strict.R415.P10
