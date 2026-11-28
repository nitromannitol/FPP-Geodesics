/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import Mathlib.Data.Finset.Basic
public import Mathlib.Probability.ConditionalProbability
public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.SingleEdgeCalculation
public import AhlbergHoffman.Ordinary.Obligations.Inputs.UniqueGeodesics
public import AhlbergHoffman.Ordinary.Obligations.Contact.PrescribedContactLimit
public import AhlbergHoffman.Ordinary.Obligations.Differences.Realization
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.MeasureNoCompulsoryEdgeEqZeroAuxEvents
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.MeasureNoCompulsoryEdgeEqZeroAuxGeometry
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.MeasureNoCompulsoryEdgeEqZeroAuxResample

/-!
# No compulsory-edge failure

Source: Part I, Section 9 (the event A of no compulsory common edge outside Q and its nullity by (9.1) with k = 1).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **No compulsory-edge failure** (Part I, Section 9). Let `f` be a deterministic supporting form, `K = S_f`, `Q` a
finite set of sites and `X` a nonempty finite set of roots. Under A1 the event that there is no bond with both endpoints
outside `Q` that, for all late terminals `z → K`, lies on every geodesic walk from every `b ∈ X` to `z` (geodesic walks
existing), has probability zero. -/
theorem measure_noCompulsoryEdge_eq_zero (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (f : Plane →L[ℝ] ℝ) (hf : IsSupporting μ f)
    (Q X : Finset (ℤ × ℤ)) (hX : X.Nonempty) :
    P {ω : Config | ∀ e : Edge, (∀ y ∈ Q, y ∉ (e : Sym2 (ℤ × ℤ))) →
      ¬ ∀ᶠ z in toContact (contactArc μ f), ∀ b ∈ X, (∃ p : grid.Walk b z, IsGeodesic ω p) ∧
        ∀ p : grid.Walk b z, IsGeodesic ω p → (e : Sym2 (ℤ × ℤ)) ∈ p.edges} = 0 := by
  obtain ⟨a, ha⟩ := hX
  obtain ⟨F, hFprob, hPF, hF0, -⟩ := id hP
  obtain ⟨l, h, hlh, hl, hh⟩ := MeasureNoCompulsoryEdgeEqZeroAux.exists_thresholds F hF0
  have hKne : (contactArc μ f).Nonempty := Convex.IsSupporting.contactArc_nonempty (μ := μ.1) hf
  have hKc : IsCompact (contactArc μ f) := Convex.isCompact_contactArc (μ := μ.1) f
  have hK1 : ∀ u ∈ contactArc μ f, ‖u‖ = 1 := fun u hu => hu.1
  have hA := MeasureNoCompulsoryEdgeEqZeroAux.measurableSet_noCompulsory hKc hKne Q X
  have hres := MeasureNoCompulsoryEdgeEqZeroAux.ae_forall_ae_update_mem hPF
    (G := {ω | MeasureNoCompulsoryEdgeEqZeroAux.Good ω}) (ae_forall_pos_and_existsUnique_isGeodesic P hP)
  change P (MeasureNoCompulsoryEdgeEqZeroAux.noCompulsory (contactArc μ f) Q X) = 0
  refine measure_eq_zero_of_lowering P F hPF l h hl hh a _ hA 1
    (fun n ω => MeasureNoCompulsoryEdgeEqZeroAux.firstSteps (contactArc μ f)
      (MeasureNoCompulsoryEdgeEqZeroAux.noCompulsory (contactArc μ f) Q X) a n ω)
    (fun n e => MeasureNoCompulsoryEdgeEqZeroAux.measurableSet_mem_firstSteps hKc hKne hA a n e)
    (fun n ω => by simpa using MeasureNoCompulsoryEdgeEqZeroAux.encard_firstSteps_le hKne hK1 _ a n ω)
    (fun n ω hω => MeasureNoCompulsoryEdgeEqZeroAux.firstSteps_eq_empty hω) ?_
  filter_upwards [ae_tendsto_contact P hP.broaderLaw μ hμ f hf,
    ae_exists_injective_ray_busemannLinearTo P hP.broaderLaw μ hμ, hres] with ω hconv hreal hres' _
  obtain ⟨B, hB, hBg⟩ := hconv
  obtain ⟨g, ⟨hg0, hgray⟩, hinj, hlin, -⟩ := hreal a f hf
  refine ⟨g, ⟨hg0, hgray⟩, hinj, ?_⟩
  exact MeasureNoCompulsoryEdgeEqZeroAux.exists_index_forall_mem_firstSteps_update hB hgray
    (hBg g hgray hinj hlin) hinj hg0 ha l h hlh (ProbabilityTheory.cond F (Set.Iic l))
    (ProbabilityTheory.ae_cond_mem measurableSet_Iic)
    (fun e => ProbabilityTheory.cond_absolutelyContinuous (hres' e))

end AhlbergHoffman.Ordinary
