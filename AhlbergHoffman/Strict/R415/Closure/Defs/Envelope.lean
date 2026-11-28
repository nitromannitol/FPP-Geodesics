/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseAccess
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.Envelope.UpperMean

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure.RealizedAccess
open Integrator Recipes Recipes.Access Roads
variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The deterministic window at a fixed phase assignment, in this template's
own environment and orientation. -/
def envelopeWindowStart (I : Run P p S) (o : Fin 2) (L : ℕ) (ℓ : RoadLabel)
    (c : ℤ × ℤ) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) : ℤ :=
  let r := copy I o ℓ
  let a := Recipes.Integrator.Envelope.fixedPhase I r π
  let z := Gauges.nominalOrigin I r + Gauges.offsetVector I (I.periods (Gauges.copyOrientation I r)) a
  let x := Gauges.meshPoint I (world o) (toPlane z)
  ⌊(if ℓ.family = 0 then (c.1 : ℝ)+1/2-x.1 else (c.2 : ℝ)+1/2-x.2) - L⌋

/-- The marked period defect in the ACTUAL template environment. -/
def envelopePeriodDefect (I : Run P p S) (o : Fin 2) (ℓ : RoadLabel) (k : ℤ) (ω : I.Ω) : ℝ :=
  let R := road I o ℓ ω
  intervalDefect (Gauges.calibration hPF hp hMoment hμ I.f) (environment I o ω) R
    (cutParameter R k) (cutParameter R ((k+1 : ℤ) : ℝ))

/-- A shared marked calibration error at the cell's canonical wall label.
It cancels at physical switches; it is an auxiliary, possibly nonlocal variable.
 No locality is asserted for raw costs. -/
def envelopeCommonError (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ) (ω : I.Ω) : ℝ :=
  let ℓ : RoadLabel := ⟨1,c.1⟩
  let R := road I o ℓ ω
  markedGauge hPF hp hMoment hμ I o ℓ ω c.2 -
    Recipes.Integrator.Envelope.centeredPotential I.f.h
      (Gauges.calibration hPF hp hMoment hμ I.f) (environment I o ω) R (cutParameter R c.2)

/-- The absolute marked calibration discrepancy relative to the SAME cell
reference on every road. Version of `Envelope.markedError`. -/
def envelopeMarkedError (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ)
    (ℓ : RoadLabel) (k : ℤ) (ω : I.Ω) : ℝ :=
  Recipes.Integrator.Envelope.markedError I.f.h
    (Gauges.calibration hPF hp hMoment hμ I.f) (environment I o ω) (road I o ℓ ω)
    (markedGauge hPF hp hMoment hμ I o ℓ ω) (envelopeCommonError hPF hp hMoment hμ I o c ω) k

/-- The finite defect sum covering the window. -/
def envelopeWindowDefects (D : AccessDesign) (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ℓ : RoadLabel) (ω : I.Ω) : ℝ :=
  let A := envelopeWindowStart I o D.window ℓ c π
  ∑ k ∈ Finset.Icc A (A+Recipes.Integrator.Envelope.windowSpan D.window),
    envelopePeriodDefect hPF hp hMoment hμ I o ℓ k (withPhases I π ω)

/-- The finite absolute-increment sum covering the window. -/
def envelopeWindowErrors (D : AccessDesign) (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ℓ : RoadLabel) (ω : I.Ω) : ℝ :=
  let A := envelopeWindowStart I o D.window ℓ c π
  ∑ k ∈ Finset.Icc A (A+Recipes.Integrator.Envelope.windowSpan D.window+1),
    envelopeMarkedError hPF hp hMoment hμ I o c ℓ k (withPhases I π ω)

/-- Auxiliary domination of an occurrence window, with the interpolation
coefficients 5 and 6. -/
def envelopeWindowBound (D : AccessDesign) (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ℓ : RoadLabel) (ω : I.Ω) : ℝ :=
  5*envelopeWindowDefects hPF hp hMoment hμ D I o c π ℓ ω +
    6*envelopeWindowErrors hPF hp hMoment hμ D I o c π ℓ ω

/-- Uniform comparison-chain budget for labels and marks in a fixed window.
The finite-cell factor is the explicit phased factor of the gauge-increment bound; the enlarged path
length covers both families, reference corrections and all offset meshes. -/
def envelopeIncrementConstant (D : AccessDesign) (H : ℕ) (Cnet : ℝ) : ℝ :=
  1000*(D.labelRadius+D.window+4)*(16*((8*(H+3)+20 : ℕ) : ℝ)+10)*(2*Cnet)

/-- Finite-label envelope budget; the formula is reused from the proved
Envelope.envelopeConstant and has no run, phase, face or road-rule argument. -/
def envelopeMeanConstant (D : AccessDesign) (H : ℕ) (Cnet : ℝ) : ℝ :=
  Recipes.Integrator.Envelope.envelopeConstant D (envelopeIncrementConstant D H Cnet)

end AhlbergHoffman.Strict.R415.Closure.RealizedAccess
