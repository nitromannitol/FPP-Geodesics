/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P10.Contraction
public import AhlbergHoffman.Strict.R415.P10.Improvement.Bounds
public import AhlbergHoffman.Strict.R415.P10.Improvement.Choices
public import AhlbergHoffman.Strict.R415.P10.Rescaling.Means

/-! # Assembly of the contraction with the physical construction as hypothesis

All the bounds, the moment reduction, finite
infima, near-minimizers and physical period rescaling are discharged here.
The one hypothesis is the physical construction, written in full on the actual physical
road.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.P10

local instance assemblyOutputSampleMeasurable (U : PrivateField) : MeasurableSpace U.Sample := U.sampleMeasurable

/-- Composition under the hypothesis that the physical roads are constructed.
`D` and the geometry precede `n` and every input road, and the
initialization prefactor is fixed before the output threshold. -/
theorem contractionProperty_of_output_roads
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (p : ℝ) (hp : 1 < p) (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1/2 : ℝ≥0∞)) (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (hphysical : ∀ (f : FlatFace μ) (η : ℝ), 0 < η →
      ∃ D : ℕ+, ∃ g : RoadGeometry f,
        ‖g.frame.symm (Pi.single 0 1)-f.a‖ < η ∧
        ‖g.frame.symm (Pi.single 1 1)-f.b‖ < η ∧ (g.s : ℝ) < η ∧
      ∃ CTr ROut rate : ℝ,
        1000*CTr ≤ (D : ℝ) ∧ ROut ≤ 10*(D : ℝ) ∧ 0 ≤ rate ∧ (D : ℝ)*rate < 1/2 ∧
      ∀ C : ℝ, 0 < C → ∀ c₀ : ℝ, 0 < c₀ → ∃ q N : ℕ+,
      ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n →
      ∀ r : RoadPair P f g n, c₀ ≤ pairMean P f g n r →
        pairMean P f g n r ≤ 2*C*(n : ℝ)^initializationExponent p →
      ∃ U : PrivateField,
      ∃ RA : RoadWithInputRadius P n g.frame (Roads.directionA g) (CTr*(g.s : ℝ)) ROut U,
      ∃ RB : RoadWithInputRadius P n g.frame (Roads.directionB g) (CTr*(g.s : ℝ)) ROut U,
        (∀ i : ℤ, (∫ q, ruleSignedPeriod f.h q.1 (RA.rule q) i
          ∂P.prod (Measure.infinitePi U.law)) ≤ rate*pairMean P f g n r) ∧
        (∀ i : ℤ, (∫ q, ruleSignedPeriod f.h q.1 (RB.rule q) i
          ∂P.prod (Measure.infinitePi U.law)) ≤ rate*pairMean P f g n r)) :
    ContractionProperty P μ := by
  apply contractionProperty_of_uniformRoadImprovement P
    (fun f g n => Roads.roadInfimum_nonneg hPF p hp hMoment hμ f g n)
  intro f η hη
  obtain ⟨η₀,c₀,hη₀,hc₀,hbounds⟩ := exists_uniform_road_bounds hPF p hp hMoment hAtom hμ f
  obtain ⟨D,g,ha,hb,hs,CTr,ROut,rate,hD,hL,hrate,hhalf,hbuild⟩ :=
    hphysical f (min η η₀) (lt_min hη hη₀)
  have haη := ha.trans_le (min_le_left _ _)
  have hbη := hb.trans_le (min_le_left _ _)
  have hsη := hs.trans_le (min_le_left _ _)
  obtain ⟨C,hC,q₁,N₁,hbound⟩ := hbounds g (ha.trans_le (min_le_right _ _))
    (hb.trans_le (min_le_right _ _)) (hs.trans_le (min_le_right _ _))
  obtain ⟨q₂,N₂,hbuild'⟩ := hbuild C hC c₀ hc₀
  refine ⟨D,g,haη,hbη,hsη,q₁*q₂,max N₁ N₂,C,c₀,initializationExponent p,(D : ℝ)*rate,
    hC,hc₀,initializationExponent_lt_one hp,mul_nonneg (by positivity) hrate,hhalf,?_⟩
  intro n hn hnN
  have hn₁ : (q₁ : ℕ) ∣ (n : ℕ) := dvd_trans (dvd_mul_right _ _) hn
  have hn₂ : (q₂ : ℕ) ∣ (n : ℕ) := dvd_trans (dvd_mul_left _ _) hn
  obtain ⟨hA,hB,hlo,hhi⟩ := hbound n hn₁ ((le_max_left _ _).trans hnN)
  refine ⟨hA,hB,hlo,hhi,fun r hr => ?_⟩
  have hrlo : c₀ ≤ pairMean P f g n r :=
    EReal.coe_le_coe_iff.1 (hlo.trans (roadInfimum_le_pairMean P f g n r))
  obtain ⟨U,RA,RB,hmeanA,hmeanB⟩ := hbuild' n hn₂ ((le_max_right _ _).trans hnN) r hrlo hr
  exact exists_rescaled_roadPair f g D CTr ROut rate (pairMean P f g n r) hD hL RA RB hmeanA hmeanB

end AhlbergHoffman.Strict.R415.P10
