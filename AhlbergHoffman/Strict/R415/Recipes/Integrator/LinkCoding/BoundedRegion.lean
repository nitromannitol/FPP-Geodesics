/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.CrossingReduction
public import AhlbergHoffman.Strict.Calibration.BoxPotential
import AhlbergHoffman.Strict.Roads.Tracking
import Mathlib.Analysis.Normed.Group.Bounded

/-! # Finite lattice bounds for the closed crossing window

The oblique
coordinate rectangle is compact in the physical plane. Every incident
lattice edge has its vertices in one fixed finite enlargement.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}

open AhlbergHoffman.Strict.R415.Integrator

theorem transverse_ne (o : Fin 2) : Gauges.transverse o ≠ o := by
  intro h
  have hv := congrArg Fin.val h
  have ho := o.isLt
  dsimp only [Gauges.transverse] at hv
  omega

theorem eq_or_transverse (o k : Fin 2) : k = o ∨ k = Gauges.transverse o := by
  by_cases h : k = o
  · exact Or.inl h
  · right
    apply Fin.ext
    have ho := o.isLt
    have hk := k.isLt
    have hn : k.val ≠ o.val := fun he => h (Fin.ext he)
    dsimp only [Gauges.transverse]
    omega

def decodeCoordinates (I : Run P p S) (w : WorldKey) (q : ℝ × ℝ) : Plane :=
  toPlane (Gauges.origin w) + (I.n : ℝ) • I.plan.g.frame.symm
    (fun k => if k = Gauges.orientation w then q.1 + (I.plan.g.s : ℝ) * q.2 else q.2)

theorem continuous_decodeCoordinates (I : Run P p S) (w : WorldKey) :
    Continuous (decodeCoordinates I w) := by
  have hv : Continuous (fun q : ℝ × ℝ => fun k : Fin 2 =>
      if k = Gauges.orientation w then q.1 + (I.plan.g.s : ℝ) * q.2 else q.2) := by
    apply continuous_pi
    intro k
    split_ifs <;> fun_prop
  have he : decodeCoordinates I w = (fun _ : ℝ × ℝ => toPlane (Gauges.origin w)) +
      (I.n : ℝ) • (fun q => I.plan.g.frame.symm
        (fun k => if k = Gauges.orientation w then q.1 + (I.plan.g.s : ℝ) * q.2 else q.2)) := rfl
  rw [he]
  exact continuous_const.add ((I.plan.g.frame.symm.continuous.comp hv).const_smul (I.n : ℝ))

theorem decode_coordinates (I : Run P p S) (w : WorldKey) (x : Plane) :
    decodeCoordinates I w (Links.coordinates I w x) = x := by
  let y := I.plan.g.frame ((1 / (I.n : ℝ)) • (x - toPlane (Gauges.origin w)))
  have he : (fun k => if k = Gauges.orientation w then
      (Links.coordinates I w x).1 + (I.plan.g.s : ℝ) * (Links.coordinates I w x).2 else
        (Links.coordinates I w x).2) = y := by
    funext k
    rcases eq_or_transverse (Gauges.orientation w) k with rfl | rfl
    · simp only [ite_true, Links.coordinates]
      dsimp only [y]
      ring
    · rw [ite_eq_right (transverse_ne _)]
      rfl
  unfold decodeCoordinates
  rw [he]
  dsimp only [y]
  rw [I.plan.g.frame.symm_apply_apply, smul_smul,
    mul_one_div_cancel (show (I.n : ℝ) ≠ 0 by exact_mod_cast I.n.ne_zero), one_smul]
  abel

theorem exists_crossingRegion_norm_bound (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) :
    ∃ N : ℕ, ∀ x ∈ crossingRegion I w j row, ‖x‖ ≤ (N : ℝ) := by
  let K : Set (ℝ × ℝ) :=
    Icc ((Links.columnCoordinate I w j) * (1 - (I.plan.g.s : ℝ)^2) - (I.plan.g.s : ℝ) / 20)
      (((Links.columnCoordinate I w j) + 1) * (1 - (I.plan.g.s : ℝ)^2) + (I.plan.g.s : ℝ) / 20) ×ˢ
    Icc (row - (I.plan.g.s : ℝ) / 50) (row + (I.plan.g.s : ℝ) / 50)
  have hc : IsCompact (decodeCoordinates I w '' K) :=
    (isCompact_Icc.prod isCompact_Icc).image (continuous_decodeCoordinates I w)
  obtain ⟨C, hC⟩ := hc.isBounded.exists_norm_le
  obtain ⟨N, hN⟩ := exists_nat_ge C
  refine ⟨N, fun x hx => (hC x ?_).trans hN⟩
  refine ⟨Links.coordinates I w x, ⟨hx.2, ?_⟩, decode_coordinates I w x⟩
  have h := abs_le.mp hx.1
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

theorem pointSupport_length_bound {I : Run P p S} {w : WorldKey} {j : ℤ} {row : ℝ} {ω : I.Ω}
    (c : Links.Crossing I w j row ω) (V : Finset (ℤ × ℤ))
    (hV : ∀ z : ℤ × ℤ, toPlane z ∈ crossingRegion I w j row → z ∈ V)
    (hnd : (MetricGraph.support c.path).Nodup)
    (hver : ∀ a ∈ MetricGraph.support c.path,
      a = Roads.walkPointGraph (Links.wall I w j ω) c.leftOccurrence ∨
      a = Roads.walkPointGraph (Links.wall I w (j + 1) ω) c.rightOccurrence ∨
      ∃ z : ℤ × ℤ, a.val = toPlane z) : routeLength c.path ≤ V.card + 1 := by
  let A := V.image MetricGraph.vertex ∪
    {Roads.walkPointGraph (Links.wall I w j ω) c.leftOccurrence,
      Roads.walkPointGraph (Links.wall I w (j + 1) ω) c.rightOccurrence}
  have hsub : (MetricGraph.support c.path).toFinset ⊆ A := by
    intro a ha
    have ham := List.mem_toFinset.mp ha
    rcases hver a ham with rfl | rfl | ⟨z, hz⟩
    · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      refine ⟨z, hV z ?_, Subtype.ext hz.symm⟩
      rw [← hz]
      exact pointSupport_mem_crossingRegion c a.val (List.mem_map.mpr ⟨a, ham, rfl⟩)
  have hlen := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, support_length] at hlen
  have hcard : A.card ≤ V.card + 2 := by
    exact (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le (by
      exact (Finset.card_insert_le _ _).trans (by norm_num only [Finset.card_singleton])))
  omega

theorem description_edge_endpoints_mem_box {I : Run P p S} {w : WorldKey} {j : ℤ} {row : ℝ} {ω : I.Ω}
    (c : Links.Crossing I w j row ω) (N : ℕ)
    (hN : ∀ x ∈ crossingRegion I w j row, ‖x‖ ≤ (N : ℝ))
    (s : StepDescription) (hs : s ∈ describe c.path) :
    s.1.val.1 ∈ Calibration.vertexBox (N + 1) ∧ s.1.val.2 ∈ Calibration.vertexBox (N + 1) := by
  have hm : (s.start.val, s.finish.val) ∈ Links.segments c.path := by
    rw [← segments_describe]
    exact List.mem_map.mpr ⟨s, hs, rfl⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
  have hx : s.start.val ∈ pointSupport c.path := by
    have h := (segment_endpoints_mem_pointSupport c.path i).1
    rw [hi] at h
    exact h
  have hn := hN _ (pointSupport_mem_crossingRegion c _ hx)
  have hseg : s.start.val ∈ segment ℝ (toPlane s.1.val.1) (toPlane s.1.val.2) := by
    simpa only [StepDescription.start, edgePoint, AffineMap.lineMap_apply_module] using
      lineMap_mem_segment ℝ (toPlane s.1.val.1) (toPlane s.1.val.2) s.2.1.property
  have he := Roads.endpoint_norm_le_of_mem_segment s.1.property hseg
  have hsum : ‖s.start.val‖ + 1 ≤ ((N + 1 : ℕ) : ℝ) := by
    exact_mod_cast add_le_add hn (le_refl (1 : ℝ))
  exact ⟨Roads.mem_vertexBox_of_norm_le (he.1.trans hsum),
    Roads.mem_vertexBox_of_norm_le (he.2.trans hsum)⟩

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding
