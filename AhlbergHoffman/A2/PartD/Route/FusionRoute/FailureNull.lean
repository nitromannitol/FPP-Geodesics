/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.FusionRoute.ResamplingData
public import AhlbergHoffman.A2.PartD.Route.MetricEventMeasurable
public import AhlbergHoffman.A2.PartB.TransferAux.Lowering
public import AhlbergHoffman.A2.PartB.TransferAux.Output
public import AhlbergHoffman.A2.PartB.Obligations.Count

/-! # Nullity of fusion failure, simultaneously at every root (expansion X2, S8) -/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal Topology

namespace AhlbergHoffman.A2.PartD

open PartB.Transfer

/-- The resampling count rules out failure for any fixed connector class and source. -/
theorem measure_fusionFailure_eq_zero (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector) (x : ℤ × ℤ) :
    P {ω | FusionFailure ω v Q C x} = 0 := by
  let G : Set Config := {ω | IsMetricConfig ω}
  have hG : MeasurableSet G := measurableSet_isMetricConfig_proof
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := ae_isMetricConfig P hP
  have hnull : P (G ∩ {ω | FusionFailure ω v Q C x}) = 0 := by
    by_contra hbad
    obtain ⟨t, δ, a, b, A, Cn, elig, R, hδ, ha, hb, hlow, hA, hApos,
      hCn, hCnlim, helig, hR, hRA, hcount, hsum, hmap⟩ :=
      exists_fusion_resampling_data P hP v Q C x hG (fun _ hω => hω) hbad
    have hcond (n : ℕ) (e : Edge) (he : ¬ PartB.IsBoxEdge n e) :
        (fun ω => δ * P[(A ∩ Cn n ∩ elig n e).indicator (fun _ => (1 : ℝ)) | otherEdges e] ω) ≤ᵐ[P]
          P[(R n e).indicator (fun _ => (1 : ℝ)) | otherEdges e] := by
      have h := PartB.condExp_indicator_le_of_lower P e (hlow e)
        ((hA.inter (hCn n)).inter (helig n e)) ((hR n e).union hG.compl) (hmap n e he)
      filter_upwards [h, condExp_indicator_union_compl_ae_eq P e (R := R n e) hGae] with ω hω heq
      simpa only [heq] using hω
    exact hApos (PartB.measure_eq_zero_of_resampling_count P hA hCn hCnlim ha hb hδ
      elig helig R hR hRA hcount hsum hcond)
  calc
    P {ω | FusionFailure ω v Q C x} = P (G ∩ {ω | FusionFailure ω v Q C x}) := by
      apply measure_congr
      filter_upwards [hGae] with ω hω
      simp only [mem_inter_iff, mem_ofPred_eq, hω, true_and]
    _ = 0 := hnull

/-- Countability makes the no-failure assertion simultaneous in every finite datum. -/
theorem ae_not_fusionFailure (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    ∀ᵐ ω ∂P, ∀ (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector) (x : ℤ × ℤ),
      ¬ FusionFailure ω v Q C x := by
  refine ae_all_iff.2 fun v => ae_all_iff.2 fun Q => ae_all_iff.2 fun C => ae_all_iff.2 fun x => ?_
  apply ae_iff.2
  simpa only [not_not] using measure_fusionFailure_eq_zero P hP v Q C x

end AhlbergHoffman.A2.PartD
