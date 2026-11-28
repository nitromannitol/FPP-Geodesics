/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Records.P2_Gauge_RecordEndpoints

/-! # Actual first-cut attachments computed from local records

An eligible vertex is given by its relative record position. The other
endpoint is the actual first cut of a prescribed nominal level; no local
measurability of its absolute occurrence parameter is assumed.
-/

@[expose] public noncomputable section

open Set List MeasureTheory

namespace AhlbergHoffman.Strict.R415.P2

def cutToRecordVertexCost (h : Plane →L[ℝ] ℝ) (ω : Config)
    (whole after : List P1.RoadEntry) (i : ℤ) : ℝ :=
  P1.labelPrefixCost ω (P1.entryLabels whole) i.toNat-recordCutPrimitive ω whole after-
    h (toPlane (P1.recordEntry whole i.toNat).1.1-P1.recordMarkPoint after (0,0))

theorem cutToRecordVertexCost_eq (h : Plane →L[ℝ] ℝ) (ω : Config) (R : ParametrizedWalk)
    {a b t A B : ℝ} (hab : a < b) (ht : t < b) (i : ℤ)
    (hi : P1.recordEligible A B (roadRecord R a b hab.le).2 i) :
    cutToRecordVertexCost h ω (roadRecord R a b hab.le).2 (roadRecord R t b ht.le).2 i =
      P1.roadSignedCost h ω R (cutParameter R t) ((i+⌊cutParameter R a⌋ : ℤ) : ℝ) := by
  rw [cutToRecordVertexCost,P1.labelPrefixCost_roadRecord ω R hab _ hi.2.1.le,
    recordCutPrimitive_eq ω R hab ht,P1.record_vertex_eq R hab i hi,
    P1.recordMarkPoint_roadRecord R ht _ (roadRecord_length_pos R ht),first_record_mark_parameter,
    Int.toNat_of_nonneg hi.1]
  simp only [P1.roadSignedCost,Roads.interpolateSequence_int,Roads.walkPoint_int,
    add_comm (⌊cutParameter R a⌋)]
  ring

theorem cutToRecordVertexCost_congr (h : Plane →L[ℝ] ℝ) (ω ω' : Config)
    (xs ys : List P1.RoadEntry) (i : ℤ) (hxs : 0 < xs.length) (hys : 0 < ys.length)
    (hx : ∀ e ∈ xs, P1.labelWeight ω e.1 = P1.labelWeight ω' e.1)
    (hy : ∀ e ∈ ys, P1.labelWeight ω e.1 = P1.labelWeight ω' e.1) :
    cutToRecordVertexCost h ω xs ys i = cutToRecordVertexCost h ω' xs ys i := by
  have hl : ∀ e ∈ P1.entryLabels xs, P1.labelWeight ω e = P1.labelWeight ω' e := by
    intro e he
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
    exact hx v hv
  rw [cutToRecordVertexCost,cutToRecordVertexCost,P1.labelPrefixCost_congr ω ω' _ _ hl,
    recordCutPrimitive_congr ω ω' xs ys hxs hys hx hy]

theorem measurable_cutToRecordVertexCost {Ω : Type*} [MeasurableSpace Ω]
    (h : Plane →L[ℝ] ℝ) (obs : Ω → Config) (ho : Measurable obs)
    (xs ys : Ω → List P1.RoadEntry) (hx : Measurable xs) (hy : Measurable ys)
    (i : Ω → ℤ) (hi : Measurable i) :
    Measurable (fun ω => cutToRecordVertexCost h (obs ω) (xs ω) (ys ω) (i ω)) := by
  have hn := (measurable_of_countable Int.toNat).comp hi
  have hp := P1.measurable_labelPrefixCost.comp
    (ho.prodMk ((P1.measurable_entryLabels.comp hx).prodMk hn))
  have hv := (measurable_of_countable toPlane).comp (measurable_fst.comp (measurable_fst.comp
    (P1.measurable_recordEntry_joint.comp (hx.prodMk hn))))
  have hcut := P1.measurable_recordMarkPoint.comp (hy.prodMk (measurable_const (a := ((0,0) : P1.RecordMark))))
  exact (hp.sub (measurable_recordCutPrimitive obs ho xs ys hx hy)).sub
    (h.continuous.measurable.comp (hv.sub hcut))

/-- The signed cost to the actual vertex occurrence is local in the records,
although its absolute occurrence origin need not be locally measurable. -/
theorem measurable_signed_cut_to_vertex_of_records {Ω : Type*} [MeasurableSpace Ω]
    (h : Plane →L[ℝ] ℝ) (env obs : Ω → Config) (ho : Measurable obs) (R : Ω → ParametrizedWalk)
    {a b t A B : ℝ} (hab : a < b) (ht : t < b)
    (hR : Measurable (fun ω => (roadRecord (R ω) a b hab.le).2))
    (hR' : Measurable (fun ω => (roadRecord (R ω) t b ht.le).2))
    (i : Ω → ℤ) (hi : Measurable i)
    (heligible : ∀ ω, P1.recordEligible A B (roadRecord (R ω) a b hab.le).2 (i ω))
    (hx : ∀ ω, ∀ e ∈ (roadRecord (R ω) a b hab.le).2,
      P1.labelWeight (env ω) e.1 = P1.labelWeight (obs ω) e.1)
    (hy : ∀ ω, ∀ e ∈ (roadRecord (R ω) t b ht.le).2,
      P1.labelWeight (env ω) e.1 = P1.labelWeight (obs ω) e.1) :
    Measurable (fun ω => P1.roadSignedCost h (env ω) (R ω) (cutParameter (R ω) t)
      ((i ω+⌊cutParameter (R ω) a⌋ : ℤ) : ℝ)) := by
  have hm := measurable_cutToRecordVertexCost h obs ho
    (fun ω => (roadRecord (R ω) a b hab.le).2) (fun ω => (roadRecord (R ω) t b ht.le).2) hR hR' i hi
  have heq : (fun ω => cutToRecordVertexCost h (obs ω) (roadRecord (R ω) a b hab.le).2
      (roadRecord (R ω) t b ht.le).2 (i ω)) =
      (fun ω => P1.roadSignedCost h (env ω) (R ω) (cutParameter (R ω) t)
        ((i ω+⌊cutParameter (R ω) a⌋ : ℤ) : ℝ)) := by
    funext ω
    rw [← cutToRecordVertexCost_congr h (env ω) (obs ω) _ _ (i ω)
      (roadRecord_length_pos (R ω) hab) (roadRecord_length_pos (R ω) ht) (hx ω) (hy ω)]
    exact cutToRecordVertexCost_eq h (env ω) (R ω) hab ht (i ω) (heligible ω)
  rw [← heq]
  exact hm

end AhlbergHoffman.Strict.R415.P2
