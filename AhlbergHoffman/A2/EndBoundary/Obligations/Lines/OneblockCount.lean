/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.A2.Statements.OtherEdges
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.A2.PartB.Obligations.Count
public import AhlbergHoffman.A2.PartB.TransferAux.Lowering
public import AhlbergHoffman.A2.PartB.TransferAux.Output
public import AhlbergHoffman.A2.PartD.Route.MetricEventMeasurable
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.OneblockMeasurable
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.OneblockCountData

/-!
# Almost surely `J_h ⊆ J_{h+1}`
Part IV, Section 2.1 (lem:oneblock: "Disjointness gives P(A) = 0", A = J_h minus J_{h+1}).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.EndBoundary

/-- **Almost surely `J_h ⊆ J_{h+1}`** (Part IV, Section 2.1: `P(J_h ∖ J_{h+1}) = 0`). There is
a constant `δ > 0` (from A2 (vii)(a)) such that, for every deterministic prescription (root `o`, finite set `S` of
prescribed vertices, list `Bs` of old bounds), sign and `k`, almost surely `J_h ⊆ J_{h+1}` for all levels `h`. -/
theorem ae_oneblockLevel_subset_succ (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (o : ℤ × ℤ) (S : Finset (ℤ × (ℤ × ℤ))) (Bs : List (ℤ × ℤ × ℕ)),
      (∀ b ∈ Bs, b.1 ≤ b.2.1) → ∀ (pos : Bool) (k : ℕ) (J : ℕ → Set Config),
      (∀ h : ℕ, J h = {ω | ∃ m : ℕ, k ≤ m ∧ ∃ q : ℤ → ℤ × ℤ,
        ∃ hq : (∀ j : ℤ, grid.Adj (q j) (q (j + 1))),
        q 0 = o ∧ Function.Injective q ∧ IsBigeodesic ω q ∧ (∀ c ∈ S, q c.1 = c.2) ∧
          (∀ b ∈ Bs, BlockTest ω q hq b.1 b.2.1 (b.2.2 : ℝ)) ∧
          BlockTest ω q hq (if pos then (k : ℤ) else -(m : ℤ)) (if pos then (m : ℤ) else -(k : ℤ))
            ((h : ℝ) * δ)}) →
      ∀ᵐ ω ∂P, ∀ h : ℕ, ω ∈ J h → ω ∈ J (h + 1) := by
  obtain ⟨t, δ, γ, -, hδ, hγ, hlow, hdata⟩ := exists_oneblock_resampling_data P hP
  refine ⟨δ, hδ, fun o S Bs hBs pos k J hJ => ?_⟩
  have hGm : MeasurableSet {ω : Config | IsMetricConfig ω} :=
    PartD.measurableSet_isMetricConfig_proof
  have hGae : ∀ᵐ ω ∂P, ω ∈ {ω : Config | IsMetricConfig ω} := ae_isMetricConfig P hP
  refine ae_all_iff.2 fun h => ?_
  have hnull : P ({ω : Config | IsMetricConfig ω} ∩ (J h \ J (h + 1))) = 0 := by
    have hJm (n : ℕ) : MeasurableSet (J n) :=
      (measurableSet_oneblockLevel o S Bs pos k ((n : ℝ) * δ) _ _ rfl (hJ n)).2
    have hA : MeasurableSet ({ω : Config | IsMetricConfig ω} ∩ (J h \ J (h + 1))) :=
      hGm.inter ((hJm h).diff (hJm (h + 1)))
    obtain ⟨b, Cn, elig, R, hb, hCn, hCnlim, helig, hR, hRA, hcount, hsum, hmap⟩ :=
      hdata o S Bs hBs pos k J hJ h {ω : Config | IsMetricConfig ω} _ hGm (fun _ hω => hω) rfl
    have hcond (n : ℕ) (e : Edge) (he : ¬ PartB.IsBoxEdge n e) :
        (fun ω => δ * P[(({ω : Config | IsMetricConfig ω} ∩ (J h \ J (h + 1))) ∩ Cn n ∩
            elig n e).indicator (fun _ => (1 : ℝ)) | otherEdges e] ω) ≤ᵐ[P]
          P[(R n e).indicator (fun _ => (1 : ℝ)) | otherEdges e] := by
      have h := PartB.condExp_indicator_le_of_lower P e (hlow e)
        ((hA.inter (hCn n)).inter (helig n e)) ((hR n e).union hGm.compl) (hmap n e he)
      filter_upwards [h, PartB.Transfer.condExp_indicator_union_compl_ae_eq P e
        (R := R n e) hGae] with ω hω heq
      simpa only [heq] using hω
    exact PartB.measure_eq_zero_of_resampling_count P hA hCn hCnlim hγ hb hδ
      elig helig R hR hRA hcount hsum hcond
  filter_upwards [hGae, measure_eq_zero_iff_ae_notMem.1 hnull] with ω hω hn hωJ
  by_contra hJ'
  exact hn ⟨hω, hωJ, hJ'⟩

end AhlbergHoffman.A2.EndBoundary
