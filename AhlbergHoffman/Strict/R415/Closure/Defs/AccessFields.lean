/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.AccessNetwork

/-! # Literal access envelopes, charges, and cut fields in each primary world

Every physical quantity uses RealizedAccess.environment and RealizedAccess.road.
The deterministic candidate tuples and product integration are reused unchanged.
-/

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure.RealizedAccess
open Integrator Recipes Recipes.Access
variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- Corrected signed occurrence cost in the same template world. -/
def correctedCost (I : Run P p S) (o : Fin 2) (l : RoadLabel) (ω : I.Ω) (u t : ℝ) : ℝ :=
  P2.rawOccurrenceCost I.f.h (environment I o ω) (road I o l ω) u t -
    gauge hPF hp hMoment hμ I o l ω t + gauge hPF hp hMoment hμ I o l ω u

/-- **The access envelope `U_c`**: a fixed multiple of the suprema of
the absolute corrected costs on the windows of the labels near `c`, and of the absolute
gauge differences of two such labels at a common physical point. -/
def accessEnvelope (D : AccessDesign) (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ) (ω : I.Ω) : ℝ≥0∞ :=
  (D.mult : ℝ≥0∞) *
    ((∑ ℓ ∈ nearLabels D.labelRadius c, ⨆ (u : ℝ) (t : ℝ)
        (_ : InWindow I o D.window ℓ c ω u ∧ InWindow I o D.window ℓ c ω t),
        ENNReal.ofReal |correctedCost hPF hp hMoment hμ I o ℓ ω u t|) +
      ∑ ℓ ∈ nearLabels D.labelRadius c, ∑ ℓ' ∈ nearLabels D.labelRadius c,
        ⨆ (u : ℝ) (v : ℝ) (_ : InWindow I o D.window ℓ c ω u ∧ InWindow I o D.window ℓ' c ω v ∧
          walkPoint (road I o ℓ ω) u = walkPoint (road I o ℓ' ω) v),
          ENNReal.ofReal |gauge hPF hp hMoment hμ I o ℓ ω u - gauge hPF hp hMoment hμ I o ℓ' ω v|)

/-- The common deterministic centering of the gauges: the mean gauge of the access world's
reference label. -/
def gaugeCentering (I : Run P p S) (o : Fin 2) : ℝ :=
  ∫ ω, Improvement.phasedGauge hPF hp hMoment hμ I
    (Improvement.phasedReference I (world o) ⟨0, I.plan.phaseSize.pos⟩ (0, 0) ω) ω ∂I.Q F

/-- **The gauge envelope `V_c`**: the suprema of the absolute centered
gauges and of the absolute raw signed costs on the same windows. -/
def gaugeEnvelope (D : AccessDesign) (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ) (ω : I.Ω) : ℝ≥0∞ :=
  (∑ ℓ ∈ nearLabels D.labelRadius c, ⨆ (u : ℝ) (_ : InWindow I o D.window ℓ c ω u),
      ENNReal.ofReal |gauge hPF hp hMoment hμ I o ℓ ω u - gaugeCentering hPF hp hMoment hμ I o|) +
    ∑ ℓ ∈ nearLabels D.labelRadius c, ⨆ (u : ℝ) (t : ℝ)
      (_ : InWindow I o D.window ℓ c ω u ∧ InWindow I o D.window ℓ c ω t),
      ENNReal.ofReal |P2.rawOccurrenceCost I.f.h (environment I o ω) (road I o ℓ ω) u t|

end AhlbergHoffman.Strict.R415.Closure.RealizedAccess
