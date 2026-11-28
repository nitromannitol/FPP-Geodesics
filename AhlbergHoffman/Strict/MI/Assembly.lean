/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Rate.Assembly
public import AhlbergHoffman.Strict.MI.Rate.SinglePair
public import AhlbergHoffman.Strict.MI.AllPairs.Assembly
public import AhlbergHoffman.Strict.MI.BoundaryMean.Mean
public import AhlbergHoffman.Strict.MI.Concentration.Asymmetric
public import AhlbergHoffman.Strict.MI.Selection.Theorem

/-!
# The metric interface under the standing hypotheses

Each predicate of the metric interface is proved from the iid law, the finite `p`-moment with
`1 < p ≤ 2`, the subcritical infimum atom, and the supplied shape norm. The mean proof
consumes the constructed selector and directional bound; the asymmetric tail proof discharges its
clipping and concentration inputs. No intermediate metric conclusion remains a premise of the
bundled theorem.
-/

public noncomputable section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.MI

variable {P : Measure Config} [IsProbabilityMeasure P]
variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-- MI(3): the nonrandom mean rate, with every directional and tail input discharged. -/
theorem miMean (hPF : IsIIDWeights P F) {p : ℝ} (hp : 1 < p) (hp₂ : p ≤ 2)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) : MIMean P μ p := by
  have hF := integrable_weight_of_moment hp hMoment
  exact Rate.miMean_of_miLength_and_asymmetric_tails hPF μ hp hp₂
    (meanPassageTime_add_le hPF hF) (meanPassageTime_le hPF hF)
    (shapeNorm_le_meanPassageTime hPF hF hμ) (ae_tendsto_radial hμ)
    (miLength_of_iid hPF hp hp₂ hMoment hAtom hμ)
    (exists_asymmetric_tails hPF hp hp₂ hMoment hAtom)

/-- MI(1): asymmetric single-pair bounds about the supplied shape norm. -/
theorem miSinglePair (hPF : IsIIDWeights P F) {p : ℝ} (hp : 1 < p) (hp₂ : p ≤ 2)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) : MISinglePair P μ p :=
  Rate.miSinglePair_of_mean_and_asymmetric_tails μ hp
    (miMean hPF hp hp₂ hMoment hAtom hμ) (exists_asymmetric_tails hPF hp hp₂ hMoment hAtom)

/-- MI(2): the simultaneous metric-graph lower bound and its integrable maximum. -/
theorem miAllPairsLower (hPF : IsIIDWeights P F) {p : ℝ} (hp : 1 < p) (hp₂ : p ≤ 2)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) : MIAllPairsLower P μ p :=
  AllPairs.miAllPairsLower_of_miSinglePair hPF μ hp (miSinglePair hPF hp hp₂ hMoment hAtom hμ)

/-- The measurable, clipping-uniform length interface. -/
theorem miLength (hPF : IsIIDWeights P F) {p : ℝ} (hp : 1 < p) (hp₂ : p ≤ 2)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) : MILength P F μ p :=
  miLength_of_iid hPF hp hp₂ hMoment hAtom hμ

/-- MI(5): re-export of the boundary mean; the moment and shape hypotheses alone
suffice once the iid law is given. -/
theorem miBoundaryMean (hPF : IsIIDWeights P F) {p : ℝ} (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) : MIBoundaryMean P μ :=
  BoundaryMean.miBoundaryMean_of_moment hPF p hp hMoment hμ

/-- **The metric interface**: all five metric predicates under the i.i.d., moment, infimum-atom and
shape-norm hypotheses. -/
theorem mi_holds (hPF : IsIIDWeights P F) {p : ℝ} (hp : 1 < p) (hp₂ : p ≤ 2)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) :
    MISinglePair P μ p ∧ MIAllPairsLower P μ p ∧ MIMean P μ p ∧
      MILength P F μ p ∧ MIBoundaryMean P μ :=
  ⟨miSinglePair hPF hp hp₂ hMoment hAtom hμ,
    miAllPairsLower hPF hp hp₂ hMoment hAtom hμ,
    miMean hPF hp hp₂ hMoment hAtom hμ,
    miLength hPF hp hp₂ hMoment hAtom hμ,
    miBoundaryMean hPF hp hMoment hμ⟩

end AhlbergHoffman.Strict.MI
