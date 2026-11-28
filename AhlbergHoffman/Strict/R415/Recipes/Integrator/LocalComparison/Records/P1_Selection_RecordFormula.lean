/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Records.P1_Selection_RecordPair

/-! # The local record scan equals the global occurrence scan

This identity is the
measurable locality adapter, stronger than pointwise fiber constancy.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace AhlbergHoffman.Strict.R415.P1

theorem recordMeeting_road_iff (R S : ParametrizedWalk) {a b c d A B C D : ℝ}
    (hab : a < b) (hcd : c < d) (ha : a < A) (hb : B < b) (hc : c < C) (hd : D < d)
    (i j : ℤ) :
    recordMeeting A B C D ((roadRecord R a b hab.le).2,(roadRecord S c d hcd.le).2) i j ↔
      windowMeeting A B C D (R,S) (i+⌊cutParameter R a⌋) (j+⌊cutParameter S c⌋) := by
  constructor
  · rintro ⟨hi,hj,hv⟩
    have hi' := (recordEligible_road_iff R hab ha hb i).mp hi
    have hj' := (recordEligible_road_iff S hcd hc hd j).mp hj
    exact ⟨hi'.1,hi'.2,hj'.1,hj'.2,
      (record_vertex_eq R hab i hi).symm.trans (hv.trans (record_vertex_eq S hcd j hj))⟩
  · intro h
    have hi := (recordEligible_road_iff R hab ha hb i).mpr ⟨h.1,h.2.1⟩
    have hj := (recordEligible_road_iff S hcd hc hd j).mpr ⟨h.2.2.1,h.2.2.2.1⟩
    exact ⟨hi,hj,(record_vertex_eq R hab i hi).trans (h.2.2.2.2.trans (record_vertex_eq S hcd j hj).symm)⟩

def recordPairOfRoads {a b c d A B C D : ℝ}
    (hab : a < b) (hcd : c < d) (ha : a < A) (hb : B < b) (hc : c < C) (hd : D < d)
    (x : WindowPair A B C D) : RecordPair A B C D :=
  ⟨((roadRecord x.1.1 a b hab.le).2,(roadRecord x.1.2 c d hcd.le).2),by
    obtain ⟨i,j,hij⟩ := x.2
    refine ⟨i-⌊cutParameter x.1.1 a⌋,j-⌊cutParameter x.1.2 c⌋,?_⟩
    apply (recordMeeting_road_iff x.1.1 x.1.2 hab hcd ha hb hc hd _ _).mpr
    simpa only [sub_add_cancel] using hij⟩

theorem canonicalRecordPair_of_roads {a b c d A B C D : ℝ}
    (hab : a < b) (hcd : c < d) (ha : a < A) (hb : B < b) (hc : c < C) (hd : D < d)
    (x : WindowPair A B C D) :
    canonicalRecordPair A B C D (recordPairOfRoads hab hcd ha hb hc hd x) =
      ((canonicalWindowPair A B C D x).1-⌊cutParameter x.1.1 a⌋,
       (canonicalWindowPair A B C D x).2-⌊cutParameter x.1.2 c⌋) := by
  apply (canonicalRecordPair_eq_iff _ _ _ _ _ _).mpr
  have h := (canonicalWindowPair_spec A B C D x).translate
    (-⌊cutParameter x.1.1 a⌋) (-⌊cutParameter x.1.2 c⌋)
    (fun i j => by
      have h' := recordMeeting_road_iff x.1.1 x.1.2 hab hcd ha hb hc hd
        (i+(-⌊cutParameter x.1.1 a⌋)) (j+(-⌊cutParameter x.1.2 c⌋))
      simpa only [neg_add_cancel_right] using h')
  exact h

end AhlbergHoffman.Strict.R415.P1
