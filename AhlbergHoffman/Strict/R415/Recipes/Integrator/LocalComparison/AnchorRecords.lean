/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Records.P2_Gauge_RecordAttachments
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Nominal

/-! # Every occurrence label is decoded from its local period records

List lengths with a common
terminal cut recover relative cut locations, including terminal pauses.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison

open AhlbergHoffman.Strict.R415.Integrator Roads

def firstFraction (xs : List P1.RoadEntry) : ℝ := (P1.recordEntry xs 0).2.1.1

def relativeCut (whole after : List P1.RoadEntry) : ℝ :=
  (whole.length : ℝ) - after.length + firstFraction after

theorem measurable_firstFraction : Measurable firstFraction :=
  measurable_fst.comp (measurable_fst.comp (measurable_snd.comp
    ((P1.measurable_recordEntry_joint).comp (measurable_id.prodMk measurable_const))))

theorem measurable_relativeCut : Measurable (fun x : List P1.RoadEntry × List P1.RoadEntry =>
    relativeCut x.1 x.2) := by
  have hl : Measurable (fun xs : List P1.RoadEntry => (xs.length : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (continuous_iff_continuousAt.mpr List.continuousAt_length).measurable
  exact ((hl.comp measurable_fst).sub (hl.comp measurable_snd)).add
    (measurable_firstFraction.comp measurable_snd)

theorem firstFraction_roadRecord (R : ParametrizedWalk) {a b : ℝ} (hab : a < b) :
    firstFraction (roadRecord R a b hab.le).2 = cutParameter R a - (⌊cutParameter R a⌋ : ℤ) := by
  have hp := P2.roadRecord_length_pos R hab
  have hp' := hp
  rw [P1.roadRecord_length R hab] at hp'
  rw [firstFraction, P1.recordEntry_roadRecord R hab 0 hp']
  simp only [P1.occurrenceEntry, P1.occurrenceLeft, P1.occurrenceIndex, Nat.cast_zero,
    add_zero, max_eq_left (Int.floor_le _)]

theorem relativeCut_roadRecord (R : ParametrizedWalk) {a b t : ℝ}
    (hab : a < b) (ht : t < b) :
    relativeCut (roadRecord R a b hab.le).2 (roadRecord R t b ht.le).2 =
      cutParameter R t - (⌊cutParameter R a⌋ : ℤ) := by
  have hlen (c : ℝ) (hc : c < b) :
      ((roadRecord R c b hc.le).2.length : ℝ) =
        (⌈P1.lastParameter R b⌉ : ℤ) - (⌊cutParameter R c⌋ : ℤ) := by
    have h := P1.portionLength_cast (P1.cutParameter_lt_lastParameter R hc)
    rw [← P1.roadRecord_length R hc] at h
    exact_mod_cast h
  rw [relativeCut, hlen a hab, hlen t ht, firstFraction_roadRecord R ht]
  ring

theorem record_vertex_of_index (R : ParametrizedWalk) {a b : ℝ} (hab : a < b) (i : ℤ)
    (hi : 0 ≤ i) (hindex : i.toNat < (roadRecord R a b hab.le).2.length) :
    (P1.recordEntry (roadRecord R a b hab.le).2 i.toNat).1.1 =
      R.1.1 (i + ⌊cutParameter R a⌋) := by
  rw [P1.roadRecord_length R hab] at hindex
  rw [P1.recordEntry_roadRecord R hab i.toNat hindex]
  change R.1.1 (⌊cutParameter R a⌋+(i.toNat : ℤ)) = _
  rw [Int.toNat_of_nonneg hi, add_comm]

theorem cutToRecordVertexCost_of_index (h : Plane →L[ℝ] ℝ) (ω : Config)
    (R : ParametrizedWalk) {a b : ℝ} (hab : a < b) (i : ℤ)
    (hi : 0 ≤ i) (hindex : i.toNat < (roadRecord R a b hab.le).2.length) :
    P2.cutToRecordVertexCost h ω (roadRecord R a b hab.le).2 (roadRecord R a b hab.le).2 i =
      signedCost h ω R (cutParameter R a) ((i + ⌊cutParameter R a⌋ : ℤ) : ℝ) := by
  rw [P2.cutToRecordVertexCost, P1.labelPrefixCost_roadRecord ω R hab _ hindex.le,
    P2.recordCutPrimitive_eq ω R hab hab, record_vertex_of_index R hab i hi hindex,
    P1.recordMarkPoint_roadRecord R hab _ (P2.roadRecord_length_pos R hab),
    P2.first_record_mark_parameter, Int.toNat_of_nonneg hi]
  simp only [signedCost, interpolateSequence_int, walkPoint_int, add_comm (⌊cutParameter R a⌋)]
  ring

def cutToCutCost (h : Plane →L[ℝ] ℝ) (ω : Config)
    (whole after : List P1.RoadEntry) : ℝ :=
  P2.recordCutPrimitive ω whole after - P2.recordCutPrimitive ω whole whole -
    h (P1.recordMarkPoint after (0,0) - P1.recordMarkPoint whole (0,0))

theorem cutToCutCost_eq (h : Plane →L[ℝ] ℝ) (ω : Config) (R : ParametrizedWalk)
    {a b t : ℝ} (hab : a < b) (ht : t < b) :
    cutToCutCost h ω (roadRecord R a b hab.le).2 (roadRecord R t b ht.le).2 =
      signedCost h ω R (cutParameter R a) (cutParameter R t) := by
  rw [cutToCutCost, P2.recordCutPrimitive_eq ω R hab ht,
    P2.recordCutPrimitive_eq ω R hab hab,
    P1.recordMarkPoint_roadRecord R ht _ (P2.roadRecord_length_pos R ht),
    P1.recordMarkPoint_roadRecord R hab _ (P2.roadRecord_length_pos R hab),
    P2.first_record_mark_parameter, P2.first_record_mark_parameter]
  unfold signedCost
  ring

def recordAnchorCost (h : Plane →L[ℝ] ℝ) (ω : Config)
    (whole after : List P1.RoadEntry) (i : ℤ) : ℝ :=
  if (i : ℝ) ≤ firstFraction whole then 0
  else if relativeCut whole after ≤ (i : ℝ) then cutToCutCost h ω whole after
  else P2.cutToRecordVertexCost h ω whole whole i

theorem measurable_cutToCutCost {Ω : Type*} [MeasurableSpace Ω]
    (h : Plane →L[ℝ] ℝ) (obs : Ω → Config) (ho : Measurable obs)
    (xs ys : Ω → List P1.RoadEntry) (hx : Measurable xs) (hy : Measurable ys) :
    Measurable (fun ω => cutToCutCost h (obs ω) (xs ω) (ys ω)) := by
  have hpx := P1.measurable_recordMarkPoint.comp (hx.prodMk (measurable_const (a := ((0,0) : P1.RecordMark))))
  have hpy := P1.measurable_recordMarkPoint.comp (hy.prodMk (measurable_const (a := ((0,0) : P1.RecordMark))))
  exact ((P2.measurable_recordCutPrimitive obs ho xs ys hx hy).sub
    (P2.measurable_recordCutPrimitive obs ho xs xs hx hx)).sub
    (h.continuous.measurable.comp (hpy.sub hpx))

theorem measurable_recordAnchorCost {Ω : Type*} [MeasurableSpace Ω]
    (h : Plane →L[ℝ] ℝ) (obs : Ω → Config) (ho : Measurable obs)
    (xs ys : Ω → List P1.RoadEntry) (hx : Measurable xs) (hy : Measurable ys) (i : ℤ) :
    Measurable (fun ω => recordAnchorCost h (obs ω) (xs ω) (ys ω) i) := by
  have h0 := measurableSet_le (measurable_const (a := (i : ℝ))) (measurable_firstFraction.comp hx)
  have h1 := measurableSet_le (measurable_relativeCut.comp (hx.prodMk hy)) (measurable_const (a := (i : ℝ)))
  exact Measurable.ite h0 measurable_const (Measurable.ite h1
    (measurable_cutToCutCost h obs ho xs ys hx hy)
    (P2.measurable_cutToRecordVertexCost h obs ho xs xs hx hx (fun _ => i) measurable_const))

theorem cutToCutCost_congr (h : Plane →L[ℝ] ℝ) (ω ω' : Config)
    (xs ys : List P1.RoadEntry) (hx : 0 < xs.length) (hy : 0 < ys.length)
    (hxs : ∀ e ∈ xs, P1.labelWeight ω e.1 = P1.labelWeight ω' e.1)
    (hys : ∀ e ∈ ys, P1.labelWeight ω e.1 = P1.labelWeight ω' e.1) :
    cutToCutCost h ω xs ys = cutToCutCost h ω' xs ys := by
  rw [cutToCutCost, cutToCutCost, P2.recordCutPrimitive_congr ω ω' xs ys hx hy hxs hys,
    P2.recordCutPrimitive_congr ω ω' xs xs hx hx hxs hxs]

theorem recordAnchorCost_congr (h : Plane →L[ℝ] ℝ) (ω ω' : Config)
    (xs ys : List P1.RoadEntry) (i : ℤ) (hx : 0 < xs.length) (hy : 0 < ys.length)
    (hxs : ∀ e ∈ xs, P1.labelWeight ω e.1 = P1.labelWeight ω' e.1)
    (hys : ∀ e ∈ ys, P1.labelWeight ω e.1 = P1.labelWeight ω' e.1) :
    recordAnchorCost h ω xs ys i = recordAnchorCost h ω' xs ys i := by
  unfold recordAnchorCost
  split_ifs
  · rfl
  · exact cutToCutCost_congr h ω ω' xs ys hx hy hxs hys
  · exact P2.cutToRecordVertexCost_congr h ω ω' xs xs i hx hx hxs hxs

theorem recordAnchorCost_eq (h : Plane →L[ℝ] ℝ) (ω : Config)
    (R : ParametrizedWalk) (k : ℝ) (i : ℤ) :
    recordAnchorCost h ω (roadRecord R k (k+2) (by linarith)).2
      (roadRecord R (k+1) (k+2) (by linarith)).2 i =
      signedCost h ω R (cutParameter R k)
        (max (cutParameter R k) (min ((⌊cutParameter R k⌋+i : ℤ) : ℝ) (cutParameter R (k+1)))) := by
  have hab : k < k+2 := by linarith
  have ht : k+1 < k+2 := by linarith
  have hmono : cutParameter R k ≤ cutParameter R (k+1) := monotone_cutParameter R (by linarith)
  unfold recordAnchorCost
  rw [firstFraction_roadRecord R hab, relativeCut_roadRecord R hab ht]
  split_ifs with h0 h1
  · have hi : ((⌊cutParameter R k⌋+i : ℤ) : ℝ) ≤ cutParameter R k := by
      push_cast
      linarith only [h0]
    rw [max_eq_left ((min_le_left _ _).trans hi)]
    simp only [signedCost, sub_self, map_zero]
  · have hi : cutParameter R (k+1) ≤ ((⌊cutParameter R k⌋+i : ℤ) : ℝ) := by
      push_cast
      linarith only [h1]
    rw [min_eq_right hi, max_eq_right hmono, cutToCutCost_eq h ω R hab ht]
  · have hi : cutParameter R k < ((⌊cutParameter R k⌋+i : ℤ) : ℝ) := by
      push_cast
      linarith only [h0]
    have hi' : ((⌊cutParameter R k⌋+i : ℤ) : ℝ) < cutParameter R (k+1) := by
      push_cast
      linarith only [h1]
    have hinonneg : 0 ≤ i := by
      have hf := Int.floor_le (cutParameter R k)
      have hr : (0 : ℝ) ≤ i := by linarith only [hf, h0]
      exact_mod_cast hr
    have hindex : i.toNat < (roadRecord R k (k+2) hab.le).2.length := by
      have hb := P1.cutParameter_lt_lastParameter R ht
      have hi'' : ⌊cutParameter R k⌋+i < ⌈P1.lastParameter R (k+2)⌉ :=
        Int.lt_ceil.mpr (hi'.trans hb)
      rw [P1.roadRecord_length R hab]
      have hlen := P1.portionLength_cast (P1.cutParameter_lt_lastParameter R hab)
      omega
    rw [min_eq_left hi'.le, max_eq_right hi.le,
      cutToRecordVertexCost_of_index h ω R hab i hinonneg hindex, add_comm i]

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison
