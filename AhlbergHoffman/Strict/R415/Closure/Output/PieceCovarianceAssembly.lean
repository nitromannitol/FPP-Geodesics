/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Output.PieceCovariance
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Replacement
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput.CarrierShift

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Output

open Integrator Recipes Recipes.Output

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- Assembly of the piece covariance from its three parts and the proved covariance inputs.

The countable intersection over shifts retains the original simultaneous quantifier. -/
theorem piecesShift_of_split (S : Schedule μ) (I : Run P p S) (hI : Closure.Improvement.Side I)
    (M : ℝ) (o : Fin 2) :
    ∀ᵐ ω ∂I.Q F, ∀ (i : ℤ) (z : ℤ × ℤ),
      toPlane z = (I.n : ℝ) • ((i : ℝ) • outputDirection I.plan.g o) →
        (∀ j, carrierFlag I (alignedZ hPF hp hMoment hμ I) M o
            (worldShift I.U I.periods I.plan.phaseSize transitionKeyShift z ω) j ↔
          carrierFlag I (alignedZ hPF hp hMoment hμ I) M o ω (j + i)) ∧
        ∃ m : ℤ, PiecesShift (pieces hPF hp hMoment hμ I o ω)
          (pieces hPF hp hMoment hμ I o
            (worldShift I.U I.periods I.plan.phaseSize transitionKeyShift z ω)) i z m := by
  have hg := ae_slotsGood hPF hp hMoment hμ S I hI o
  have hgShift (i : ℤ) :=
    (Recipes.Output.measurePreserving_slotShift hPF I o i).quasiMeasurePreserving.ae hg
  have hr (i : ℤ) := Closure.Improvement.ae_road_slotShift hPF S I o i
  have hc (i : ℤ) := Closure.Improvement.slot_covariant hPF hp hMoment hμ S I hI o i
  have ht (i : ℤ) := transitionPieces_slotShift hPF hp hMoment hμ S I hI o i
  filter_upwards [hg, ae_all_iff.mpr hgShift, ae_all_iff.mpr hr,
    ae_all_iff.mpr hc, ae_all_iff.mpr ht] with ω hgood hgoodShift hroad hcharge htransition i z hz
  have hz' : z = i • I.periods o :=
    MetricGraph.toPlane_injective
      (hz.trans (Closure.Proofs.PilotOutput.toPlane_zsmul_period I o i).symm)
  subst z
  have hb := (hroad i).1
  obtain ⟨mS, hvS, hcS⟩ := (hroad i).2
  have hprimary := primaryPieces_slotShift hPF hp hMoment hμ I o i ω hb hgood (hgoodShift i)
  have htrans := htransition i mS hb ⟨hvS,hcS⟩ (fun side j => by
    fin_cases side
    · exact (hcharge i j).2.1
    · exact (hcharge i j).2.2.1)
  refine ⟨?_, mS, ?_⟩
  · intro j
    change M < Closure.Improvement.primaryMinimum hPF hp hMoment hμ I o j
      (Recipes.Output.slotShift I o i ω) ↔
      M < Closure.Improvement.primaryMinimum hPF hp hMoment hμ I o (j+i) ω
    rw [(hcharge i j).1]
  · refine ⟨htrans.1, htrans.2.1, hprimary.1, ?_, hvS, htrans.2.2.1, htrans.2.2.2⟩
    intro j j' hj
    subst j
    exact hprimary.2 j'

end AhlbergHoffman.Strict.R415.Closure.Output
