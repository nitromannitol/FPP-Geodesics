/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Improvement.Side
public import AhlbergHoffman.Strict.R415.Integrator.Locality
public import AhlbergHoffman.Strict.R415.Integrator.ColumnLocality
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.RadiusComparison
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MeanSchedule

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes Recipes.Access Improvement
variable {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  {p : ℝ} {μ : PlaneNorm} {S : Schedule μ}
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
include hPF hp hMoment hμ

/-- The phased spatial support, enlarged by two cells around the old nominal
registration to contain every phase-conditioned window. -/
def phasedSpatialSupport (I : Run P p S) (l : I.Λ) : Set I.Coord :=
  {i | ∃ a : Fin (I.plan.phaseSize : ℕ), Gauges.cell I (labelWorld l) a i ∈
    Fields.square (phasedRadius I+2) (Gauges.registration I a l)}

/-- The finite phase support: the label's own phase and the three possible
reference columns around its phase-free registration. The phased registration
can move one column when the label's own wall phase changes. Restricting this
set to a single reference column would be wrong for general labels.
It is a fixed finite list, independent of m. -/
def phasedPhaseKeys (I : Run P p S) (l : I.Λ) : Finset (WorldKey × (ℤ × ℤ)) :=
  {Gauges.phaseKey I l.2.1} ∪
    ({-1,0,1} : Finset ℤ).image (fun d =>
      Gauges.phaseKey I (Gauges.wallCopy I (labelWorld l)
        ((Gauges.registration I ⟨0,I.plan.phaseSize.pos⟩ l).1+
          4*(phasedRadius I : ℤ)+Gauges.absoluteStartColumn I (labelWorld l)+d)))

/-- The concrete primitive support of the phased gauge. -/
def phasedSupport (I : Run P p S) (l : I.Λ) : Set I.Coord :=
  phasedSpatialSupport I l ∪ (phaseCoord I '' (phasedPhaseKeys I l : Set _))

/-- Column radius of the phased gauge, including its distant reference key. -/
def phasedColumnRadius (I : Run P p S) : ℕ := 4*phasedRadius I+3

/-- Conditional-expectation representative of the phased product-kernel
formula, used only a.e., never at an arbitrary fixed template. -/
def phasedProjectedGauge (I : Run P p S) (l : I.Λ) : I.Ω → ℝ :=
  let V := Gauges.potential hPF hp hMoment hμ I
  fun ω => (∑ a : Fin (I.plan.phaseSize : ℕ),
    let z := phasedRegistration I a l ω
    let Δ := fun ω' => V l ω' - V (phasedReference I (labelWorld l) a
      (z+(4*(phasedRadius I : ℤ),4*(phasedRadius I : ℤ))) ω') ω'
    ((I.Q F)[V l | Fields.phaseSigma (I := I)] ω+
      (I.Q F)[Δ | World.observation {i | Gauges.cell I (labelWorld l) a i ∈
        Fields.square (phasedRadius I) z} ⊔ Fields.phaseSigma (I := I)] ω-
      (I.Q F)[Δ | Fields.phaseSigma (I := I)] ω)) / (I.plan.phaseSize : ℝ)

/-- The actual marked error g-P used in the negative-link envelope. -/
def phasedMarkedError (I : Run P p S) (w : WorldKey) (z : ℤ × ℤ) (ω : I.Ω) : ℝ :=
  phasedGauge hPF hp hMoment hμ I (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I w z) ω-
    Gauges.potential hPF hp hMoment hμ I (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I w z) ω

/-- The finite anchor-error and period-defect envelope of the phased link. -/
def phasedNegativeEnvelope (I : Run P p S) (w : WorldKey) (ω : I.Ω) : ℝ :=
  2*Recipes.Integrator.LinkCoding.MomentEstimates.anchorErrorEnvelope
    (fun z => phasedMarkedError hPF hp hMoment hμ I w z ω)+
  3*(Recipes.Integrator.LinkCoding.MomentEstimates.wallDefectEnvelope hPF hp hMoment hμ I w 0 (-2) 1 ω+
    Recipes.Integrator.LinkCoding.MomentEstimates.wallDefectEnvelope hPF hp hMoment hμ I w 1 (-2) 1 ω)

/-- A structural budget with slack for the H+3 phased window and fixed-phase
comparison adapter. Its validity is proved separately, not part of this definition. -/
def phasedNegativeConstant (H : ℕ) : ℝ :=
  10*Recipes.Integrator.LinkCoding.MomentEstimates.negativeMeanConstant (H+3)

end AhlbergHoffman.Strict.R415.Closure
