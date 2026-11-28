/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Records.P1_Selection_RecordFormula
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Records.P1_Coding_RecordCost

/-! # Local measurability of signed intervals between two selected anchors

Both endpoints are scanned
inside the same record of the shared road. An observed configuration
may replace the environment provided it agrees on that finite record.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace AhlbergHoffman.Strict.R415.P1

theorem measurable_selected_vertical_cost_of_records {Ω : Type*} [MeasurableSpace Ω]
    {a b c d c' d' A B C D A' B' C' D' : ℝ}
    (hab : a < b) (hcd : c < d) (hc'd' : c' < d')
    (ha : a < A) (hb : B < b) (hc : c < C) (hd : D < d)
    (ha' : a < A') (hb' : B' < b) (hc' : c' < C') (hd' : D' < d')
    (x : Ω → WindowPair C D A B) (y : Ω → WindowPair C' D' A' B')
    (hxy : ∀ ω, (y ω).1.2 = (x ω).1.2)
    (hR : Measurable (fun ω => (roadRecord (x ω).1.2 a b hab.le).2))
    (hS : Measurable (fun ω => (roadRecord (x ω).1.1 c d hcd.le).2))
    (hS' : Measurable (fun ω => (roadRecord (y ω).1.1 c' d' hc'd'.le).2))
    (h : Plane →L[ℝ] ℝ) (env obs : Ω → Config) (hobs : Measurable obs)
    (hweights : ∀ ω, ∀ e ∈ (roadRecord (x ω).1.2 a b hab.le).2,
      labelWeight (env ω) e.1 = labelWeight (obs ω) e.1) :
    Measurable (fun ω => vertexSignedCost h (env ω) (x ω).1.2
      (canonicalWindowPair C D A B (x ω)).2 (canonicalWindowPair C' D' A' B' (y ω)).2) := by
  let p := fun ω => recordPairOfRoads hcd hab hc hd ha hb (x ω)
  let q := fun ω => recordPairOfRoads hc'd' hab hc' hd' ha' hb' (y ω)
  have hp : Measurable p := (hS.prodMk hR).subtype_mk
  have hRy : Measurable (fun ω => (roadRecord (y ω).1.2 a b hab.le).2) := by
    simpa only [hxy] using hR
  have hq : Measurable q := (hS'.prodMk hRy).subtype_mk
  have hpi := measurable_snd.comp ((measurable_canonicalRecordPair C D A B).comp hp)
  have hqi := measurable_snd.comp ((measurable_canonicalRecordPair C' D' A' B').comp hq)
  have hm := (measurable_recordSignedCost h).comp ((hobs.prodMk hR).prodMk (hpi.prodMk hqi))
  have heq (ω : Ω) :
      recordSignedCost h (obs ω) (roadRecord (x ω).1.2 a b hab.le).2
        (canonicalRecordPair C D A B (p ω)).2 (canonicalRecordPair C' D' A' B' (q ω)).2 =
      vertexSignedCost h (env ω) (x ω).1.2
        (canonicalWindowPair C D A B (x ω)).2 (canonicalWindowPair C' D' A' B' (y ω)).2 := by
    rw [← recordSignedCost_congr h (env ω) (obs ω) _ _ _ (hweights ω)]
    have hi := (canonicalRecordPair_spec C D A B (p ω)).1.2.1
    have hj := (canonicalRecordPair_spec C' D' A' B' (q ω)).1.2.1
    change recordEligible A B (roadRecord (x ω).1.2 a b hab.le).2 _ at hi
    change recordEligible A' B' (roadRecord (y ω).1.2 a b hab.le).2 _ at hj
    rw [hxy ω] at hj
    rw [recordSignedCost_roadRecord h (env ω) (x ω).1.2 hab _ _ hi hj]
    dsimp only [p,q]
    rw [canonicalRecordPair_of_roads,canonicalRecordPair_of_roads,hxy ω,sub_add_cancel,sub_add_cancel]
  change Measurable (fun ω => recordSignedCost h (obs ω) (roadRecord (x ω).1.2 a b hab.le).2
    (canonicalRecordPair C D A B (p ω)).2 (canonicalRecordPair C' D' A' B' (q ω)).2) at hm
  simpa only [heq] using hm

end AhlbergHoffman.Strict.R415.P1
