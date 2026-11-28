/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAux2CommonValue
public import AhlbergHoffman.A2.PartA.CyclicOrderAux2CornerGeometry
public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Directions
public import AhlbergHoffman.A2.PartC.Barrier.SupportDirection

/-! # Direction order for the regular-endpoint argument -/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartC.Barrier

open PartA

/-- An oriented open semicircle has positive determinant. -/
theorem regular_det_pos_of_argCCW_antipode {a b : ℂ} (h : ArgCCW a b (-a)) :
    0 < complexDet a b := by
  have hz : complexDet (-a) a = 0 := by dsimp only [complexDet]; simp; ring
  rcases argCCW_two_pos_dets_of_ne_zero h with h | h | h
  · exact h.1
  · exact False.elim (by simpa only [hz, lt_self_iff_false] using h.2)
  · exact False.elim (by simpa only [hz, lt_self_iff_false] using h.1)

theorem regular_normal_det_pos {r s : Plane →L[ℝ] ℝ}
    (h : SlopeCCW s (-r) r) : 0 < complexDet (slopeNormal r) (slopeNormal s) := by
  have hneg : slopeNormal (-r) = -slopeNormal r := by
    apply Complex.ext <;> rfl
  change ArgCCW (slopeNormal s) (slopeNormal (-r)) (slopeNormal r) at h
  have ho : ArgCCW (slopeNormal r) (slopeNormal s) (-slopeNormal r) := by
    simpa only [hneg] using h.rotate.rotate
  exact regular_det_pos_of_argCCW_antipode ho

theorem regular_contact_ne_antipode {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ}
    {w : Plane} (hw : w ∈ contactArc μ r) : -w ∉ contactArc μ r := by
  intro h
  have hw0 : w ≠ 0 := by intro he; have hn := hw.1; rw [he, norm_zero] at hn; norm_num at hn
  have hp := Convex.pos_of_ne_zero μ.2 hw0
  have hh := h.2
  rw [map_neg_eq_map, map_neg, ← hw.2] at hh
  linarith only [hh, hp, hw.2]

/-- A nonzero determinant orders two contacts strictly around their shared contact direction. -/
theorem regular_contact_det_strict {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ}
    {a w : Plane} (ha : a ∈ contactArc μ r) (hw : w ∈ contactArc μ r)
    (hne : a ≠ w) (hdet : 0 ≤ complexDet (planeToComplex a) (planeToComplex w)) :
    0 < complexDet (planeToComplex a) (planeToComplex w) := by
  apply lt_of_le_of_ne hdet
  intro he
  rcases eq_or_neg_of_unit_det_eq_zero hw.1 ha.1 (by
      rw [complexDet_swap]; linarith only [he]) with h | h
  · exact hne h
  · exact regular_contact_ne_antipode hw (h ▸ ha)

theorem regular_argCCW_of_det {a w b : Plane} (ha : ‖a‖ = 1) (hw : ‖w‖ = 1)
    (hb : ‖b‖ = 1) (haw : 0 < complexDet (planeToComplex a) (planeToComplex w))
    (hwb : 0 ≤ complexDet (planeToComplex w) (planeToComplex b)) (hwbne : w ≠ b) :
    ArgCCW (InnerCone.complexOfPlane a) (InnerCone.complexOfPlane w)
      (InnerCone.complexOfPlane b) := by
  have hinj : Function.Injective planeToComplex := by
    intro u v h
    exact (Convex.eq_iff u v).mpr ⟨congrArg Complex.re h, congrArg Complex.im h⟩
  have hawn : planeToComplex a ≠ planeToComplex w := by
    intro he
    rw [he] at haw
    simp only [complexDet, mul_comm, sub_self, lt_self_iff_false] at haw
  have habn : planeToComplex a ≠ planeToComplex b := by
    intro he
    rw [← he, complexDet_swap] at hwb
    linarith only [haw, hwb]
  suffices h : ArgCCW (planeToComplex a) (planeToComplex w) (planeToComplex b) from by
    simpa only [planeToComplex, InnerCone.complexOfPlane_apply] using h
  exact argCCW_of_two_nonneg_dets ((norm_planeToComplex a).trans ha)
    ((norm_planeToComplex w).trans hw) ((norm_planeToComplex b).trans hb)
    hawn (fun he => hwbne (hinj he)) habn haw.le hwb

/-- If both canonical endpoint direction sets miss the corner direction, the corner wedge
itself contains a neighborhood of that direction. -/
theorem regular_corner_contacts_order {μ : PlaneNorm} {rm rp : Plane →L[ℝ] ℝ}
    (hm : IsSupporting μ rm) (hp : IsSupporting μ rp)
    (hdet : 0 < complexDet (slopeNormal rm) (slopeNormal rp))
    {w : Plane} (hwm : w ∈ contactArc μ rm) (hwp : w ∈ contactArc μ rp)
    {A B : Set Plane} (hA : A ⊆ contactArc μ rm) (hB : B ⊆ contactArc μ rp)
    (hwA : w ∉ A) (hwB : w ∉ B) :
    ∀ a ∈ A, ∀ b ∈ B, ArgCCW (InnerCone.complexOfPlane a)
      (InnerCone.complexOfPlane w) (InnerCone.complexOfPlane b) := by
  intro a ha b hb
  have haw := nonneg_of_mul_nonneg_right (contact_det_product_nonneg hm hp (hA ha) hwp) hdet
  have hwb := nonneg_of_mul_nonneg_right (contact_det_product_nonneg hm hp hwm (hB hb)) hdet
  exact regular_argCCW_of_det (hA ha).1 hwm.1 (hB hb).1
    (regular_contact_det_strict (hA ha) hwm (fun he => hwA (he ▸ ha)) haw)
    hwb (fun he => hwB (he.symm ▸ hb))

/-- A connected contact direction set missing another contact direction lies strictly on
one side of it. This uses connectedness, not a symmetry of the face. -/
theorem regular_connected_contacts_one_side {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ}
    {w : Plane} (hw : w ∈ contactArc μ r) {K : Set Plane}
    (hK : IsConnected K) (hsub : K ⊆ contactArc μ r) (hwK : w ∉ K) :
    (∀ a ∈ K, 0 < complexDet (planeToComplex a) (planeToComplex w)) ∨
      ∀ a ∈ K, 0 < complexDet (planeToComplex w) (planeToComplex a) := by
  let f : Plane → ℝ := fun a => complexDet (planeToComplex a) (planeToComplex w)
  have hf : ContinuousOn f K := by
    change ContinuousOn (fun a : Plane => a 0 * w 1 - a 1 * w 0) K
    fun_prop
  have hnonzero (a : Plane) (ha : a ∈ K) : f a ≠ 0 := by
    intro he
    rcases eq_or_neg_of_unit_det_eq_zero hw.1 (hsub ha).1 (by
      rw [complexDet_swap]; change -f a = 0; rw [he, neg_zero]) with h | h
    · exact hwK (h ▸ ha)
    · exact regular_contact_ne_antipode hw (h ▸ hsub ha)
  obtain ⟨a, ha⟩ := hK.nonempty
  rcases lt_or_gt_of_ne (hnonzero a ha) with hneg | hpos
  · right
    intro b hb
    have hbneg : f b < 0 := by
      by_contra h
      obtain ⟨c, hc, hcz⟩ := hK.isPreconnected.intermediate_value ha hb hf
        (show 0 ∈ Icc (f a) (f b) from ⟨hneg.le, le_of_not_gt h⟩)
      exact hnonzero c hc hcz
    rw [complexDet_swap]
    exact neg_pos.mpr hbneg
  · left
    intro b hb
    by_contra h
    obtain ⟨c, hc, hcz⟩ := hK.isPreconnected.intermediate_value hb ha hf
      (show 0 ∈ Icc (f b) (f a) from ⟨le_of_not_gt h, hpos.le⟩)
    exact hnonzero c hc hcz


theorem regular_argCCW_of_det_right {a w b : Plane} (ha : ‖a‖ = 1) (hw : ‖w‖ = 1)
    (hb : ‖b‖ = 1) (haw : 0 ≤ PartA.complexDet (PartA.planeToComplex a) (PartA.planeToComplex w))
    (hwb : 0 < PartA.complexDet (PartA.planeToComplex w) (PartA.planeToComplex b))
    (hawne : a ≠ w) :
    ArgCCW (InnerCone.complexOfPlane a) (InnerCone.complexOfPlane w)
      (InnerCone.complexOfPlane b) := by
  have hinj : Function.Injective planeToComplex := by
    intro u v h
    exact (Convex.eq_iff u v).mpr ⟨congrArg Complex.re h, congrArg Complex.im h⟩
  have hwbn : planeToComplex w ≠ planeToComplex b := by
    intro he
    rw [he] at hwb
    simp only [complexDet, mul_comm, sub_self, lt_self_iff_false] at hwb
  have habn : planeToComplex a ≠ planeToComplex b := by
    intro he
    rw [he, complexDet_swap] at haw
    linarith only [haw, hwb]
  suffices h : ArgCCW (planeToComplex a) (planeToComplex w) (planeToComplex b) from by
    simpa only [planeToComplex, InnerCone.complexOfPlane_apply] using h
  exact argCCW_of_two_nonneg_dets ((norm_planeToComplex a).trans ha)
    ((norm_planeToComplex w).trans hw) ((norm_planeToComplex b).trans hb)
    (fun he => hawne (hinj he)) hwbn habn haw hwb.le


theorem regular_normal_det_pos_left {r s : Plane →L[ℝ] ℝ}
    (h : SlopeCCW r (-r) s) : 0 < PartA.complexDet (PartA.slopeNormal s) (PartA.slopeNormal r) := by
  change ArgCCW (slopeNormal r) (slopeNormal (-r)) (slopeNormal s) at h
  have hz : complexDet (slopeNormal r) (slopeNormal (-r)) = 0 := by
    dsimp only [complexDet, slopeNormal]
    simp only [neg_apply]
    ring
  rcases argCCW_two_pos_dets_of_ne_zero h with h | h | h
  · exact False.elim (by simpa only [hz, lt_self_iff_false] using h.1)
  · exact h.2
  · exact False.elim (by simpa only [hz, lt_self_iff_false] using h.2)

theorem regular_normalized_contact {μ : PlaneNorm} {q : Plane} (hq : μ.1 q = 1)
    {r : Plane →L[ℝ] ℝ} (hr : r ∈ supportSet μ q) :
    ‖q‖⁻¹ • q ∈ contactArc μ r := by
  have hq0 : q ≠ 0 := by intro he; rw [he, map_zero] at hq; exact zero_ne_one hq
  have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  refine ⟨?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hqn.le), inv_mul_cancel₀ hqn.ne']
  · rw [map_smul_eq_mul, map_smul, smul_eq_mul, hq, hr.2,
      Real.norm_of_nonneg (inv_nonneg.mpr hqn.le)]

end AhlbergHoffman.A2.PartC.Barrier
