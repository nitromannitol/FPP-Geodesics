/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Records.P1_Coding_EntryEligibility
public import AhlbergHoffman.Strict.R415.P1.Geometry.AnchorSelection

/-! # Canonical crossing pairs computed from local finite records

The indices below are finite
list positions, never globally normalized road occurrence labels.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace AhlbergHoffman.Strict.R415.P1

def recordMeeting (A B C D : ℝ) (x : List RoadEntry × List RoadEntry) (i j : ℤ) : Prop :=
  recordEligible A B x.1 i ∧ recordEligible C D x.2 j ∧
    (recordEntry x.1 i.toNat).1.1 = (recordEntry x.2 j.toNat).1.1

theorem finite_recordMeeting (A B C D : ℝ) (x : List RoadEntry × List RoadEntry) :
    {p : ℤ × ℤ | recordMeeting A B C D x p.1 p.2}.Finite := by
  apply ((Set.finite_Ico (0 : ℤ) x.1.length).prod (Set.finite_Ico (0 : ℤ) x.2.length)).subset
  intro p hp
  exact ⟨⟨hp.1.1,by have := hp.1.2.1; omega⟩,⟨hp.2.1.1,by have := hp.2.1.2.1; omega⟩⟩

theorem measurableSet_recordEligible (A B : ℝ) (i : ℤ) :
    MeasurableSet {xs : List RoadEntry | recordEligible A B xs i} := by
  have he := measurable_recordEntry i.toNat
  have hclock : Measurable (fun xs : List RoadEntry => (recordEntry xs i.toNat).2.2 0) :=
    (ContinuousMap.measurable_eval 0).comp (measurable_snd.comp (measurable_snd.comp he))
  have hlen : Measurable (fun xs : List RoadEntry => xs.length) :=
    (continuous_iff_continuousAt.mpr List.continuousAt_length).measurable
  have hz : Measurable (fun xs : List RoadEntry => (recordEntry xs i.toNat).2.1.1) :=
    measurable_fst.comp (measurable_fst.comp (measurable_snd.comp he))
  have hconst : MeasurableSet {xs : List RoadEntry | 0 ≤ i} := by
    by_cases hi : 0 ≤ i
    · simpa only [hi,Set.ofPred_true] using (MeasurableSet.univ : MeasurableSet (Set.univ : Set (List RoadEntry)))
    · simpa only [hi,Set.ofPred_false] using (MeasurableSet.empty : MeasurableSet (∅ : Set (List RoadEntry)))
  simp only [recordEligible,Set.ofPred_and]
  exact hconst.inter
    ((measurableSet_lt measurable_const hlen).inter
      ((measurableSet_eq_fun hz measurable_const).inter
        ((measurableSet_le measurable_const hclock).inter (measurableSet_le hclock measurable_const))))

theorem measurableSet_recordMeeting (A B C D : ℝ) (i j : ℤ) :
    MeasurableSet {x : List RoadEntry × List RoadEntry | recordMeeting A B C D x i j} := by
  have hv (k : ℕ) := measurable_fst.comp (measurable_fst.comp (measurable_recordEntry k))
  exact ((measurableSet_recordEligible A B i).preimage measurable_fst).inter
    (((measurableSet_recordEligible C D j).preimage measurable_snd).inter
      (measurableSet_eq_fun ((hv i.toNat).comp measurable_fst) ((hv j.toNat).comp measurable_snd)))

abbrev RecordPair (A B C D : ℝ) :=
  {x : List RoadEntry × List RoadEntry // ∃ i j, recordMeeting A B C D x i j}

def canonicalRecordPair (A B C D : ℝ) : RecordPair A B C D → ℤ × ℤ :=
  firstPair (fun x i j => recordMeeting A B C D x.1 i j)
    (fun x => finite_recordMeeting A B C D x.1) (fun x => x.2)

theorem canonicalRecordPair_spec (A B C D : ℝ) (x : RecordPair A B C D) :
    FirstPair (recordMeeting A B C D x.1) (canonicalRecordPair A B C D x).1
      (canonicalRecordPair A B C D x).2 := firstPair_spec _ _ _ x

theorem canonicalRecordPair_eq_iff (A B C D : ℝ) (x : RecordPair A B C D) (p : ℤ × ℤ) :
    canonicalRecordPair A B C D x = p ↔ FirstPair (recordMeeting A B C D x.1) p.1 p.2 :=
  firstPair_eq_iff _ _ _ x p

theorem measurable_canonicalRecordPair (A B C D : ℝ) : Measurable (canonicalRecordPair A B C D) :=
  measurable_firstPair _ (fun i j => (measurableSet_recordMeeting A B C D i j).preimage measurable_subtype_coe) _ _

end AhlbergHoffman.Strict.R415.P1
