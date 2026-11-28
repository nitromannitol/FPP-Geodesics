/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCoalescingFamily
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Prescribed.Core.DeletedDistance
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.A2.Statements.OtherEdges
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.A2.PartB.Obligations.Count
public import AhlbergHoffman.A2.PartB.TransferAux.Lowering
public import AhlbergHoffman.A2.PartB.TransferAux.Output
public import AhlbergHoffman.A2.PartD.Route.MetricEventMeasurable
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.LevelMeasurable
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.LevelResamplingData

/-!
# Almost surely `J_h ⊆ J_{h+1}`
Part III, Section 2 (lem:collection: P(J_h minus J_{h+1}) = 0).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.Prescribed

/-- **Almost surely `J_h ⊆ J_{h+1}`** (Part III, Section 2: `P(J_h ∖ J_{h+1}) = 0`). There is a
constant `δ > 0` (from A2 (vii)(a)) such that, for every deterministic prescription `L` (containing the trivial path
at `a`) and site `v`, almost surely `J_h ⊆ J_{h+1}` for all integer levels `h`. -/
theorem ae_level_subset_level_succ (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (F : Filter (ℤ × ℤ)) (T : ℕ → Set (ℤ × ℤ))
    (hT : F.HasBasis (fun _ : ℕ => True) T) (hTmono : Antitone T) (hF : F ≤ cofinite) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (a : ℤ × ℤ) (L : List (Σ u : ℤ × ℤ, grid.Walk u a)),
      (⟨a, SimpleGraph.Walk.nil⟩ : Σ u : ℤ × ℤ, grid.Walk u a) ∈ L →
      ∀ (v : ℤ × ℤ) (J : ℤ → Set Config),
        (∀ h : ℤ, J h = {ω | ∃ (a' : ℤ × ℤ) (W : grid.Walk a a'), ∃ᶠ z in F,
          (∀ x ∈ L, ∃ p : grid.Walk x.1 z, IsGeodesic ω p ∧ (x.2.append W).length < p.length ∧
            ∀ l ≤ (x.2.append W).length, p.getVert l = (x.2.append W).getVert l) ∧
          ENNReal.ofReal ((passageTime ω a z : ℝ) + (h : ℝ) * δ) ≤
            deletedPassageTime ω {f | f ∈ W.edges} v z}) →
        ∀ᵐ ω ∂P, ∀ h : ℤ, ω ∈ J h → ω ∈ J (h + 1) := by
  obtain ⟨t, δ, γ, -, hδ, hγ, hlow, hdata⟩ := exists_level_resampling_data P hP F T hT hTmono hF
  refine ⟨δ, hδ, fun a L hL v J hJ => ?_⟩
  have hGm : MeasurableSet {ω : Config | IsMetricConfig ω} :=
    PartD.measurableSet_isMetricConfig_proof
  have hGae : ∀ᵐ ω ∂P, ω ∈ {ω : Config | IsMetricConfig ω} := ae_isMetricConfig P hP
  refine ae_all_iff.2 fun h => ?_
  have hnull : P ({ω : Config | IsMetricConfig ω} ∩ (J h \ J (h + 1))) = 0 := by
    have hA : MeasurableSet ({ω : Config | IsMetricConfig ω} ∩ (J h \ J (h + 1))) :=
      hGm.inter ((measurableSet_level F T hT δ a L v J hJ h).1.diff
        (measurableSet_level F T hT δ a L v J hJ (h + 1)).1)
    obtain ⟨b, Cn, elig, R, hb, hCn, hCnlim, helig, hR, hRA, hcount, hsum, hmap⟩ :=
      hdata a L hL v J hJ h {ω : Config | IsMetricConfig ω} _ hGm (fun _ hω => hω) rfl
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

end AhlbergHoffman.A2.Prescribed
