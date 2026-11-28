/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAux2FrameSets
public import AhlbergHoffman.A2.PartA.CyclicOrderAux2CommonValue

/-!
# A shared singleton pair and an exterior third canonical direction set
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

open R418

theorem ae_endsCCW_of_shared_singleton_dirs (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {G H K : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r s t : Plane →L[ℝ] ℝ}
    (hG : IsCanonicalFamily P G r) (hH : IsCanonicalFamily P H s)
    (hK : IsCanonicalFamily P K t) {μ : PlaneNorm}
    (hr : IsSupporting μ r) (hs : IsSupporting μ s) (ht : IsSupporting μ t)
    {p : Plane} (hpr : p ∈ contactArc μ r) (hps : p ∈ contactArc μ s)
    {L : Set Plane} (hL : L.Nonempty) (hLt : L ⊆ contactArc μ t) (hLp : L ≠ {p})
    (ho : SlopeCCW r s t)
    (hdG : ∀ᵐ ω ∂P, ∀ x, dir (G ω x) = {p})
    (hdH : ∀ᵐ ω ∂P, ∀ x, dir (H ω x) = {p})
    (hdK : ∀ᵐ ω ∂P, ∀ x, dir (K ω x) = L) :
    ∀ᵐ ω ∂P, ∀ x, EndsCCW (G ω x) (H ω x) (K ω x) := by
  obtain ⟨w, hw, hwp⟩ : ∃ w ∈ L, w ≠ p := by
    by_contra h
    push Not at h
    apply hLp
    apply subset_antisymm (fun u hu => h u hu)
    obtain ⟨u, hu⟩ := hL
    exact singleton_subset_iff.mpr (h u hu ▸ hu)
  obtain ⟨hrs, hst, hrt⟩ := slopeCCW_pairwise_ne ho
  have hdet := (slopeCCW_iff_pos_det_of_common_contact_pair hr hs ht hrs hst hrt
    hpr hps (hLt hw) hwp).mp ho
  have hpne : p ≠ 0 := by
    intro he
    have h := hpr.1
    rw [he, norm_zero] at h
    norm_num at h
  obtain ⟨n, -, hpn⟩ := exists_frameTurn_pos hpne
  have hm : 0 < μ.1 p := Convex.pos_of_ne_zero μ.2 hpne
  have hlt := (normal_det_pos_iff_transverse_lt (frameTurn n) (frameTurn_determinant n)
    hpn hm hpr.2.symm hps.2.symm).mp hdet
  have hbelow := ae_below_canonical_of_transverse_lt P hP (frameTurn n) hG hH hlt
    (ae_forward_frame_of_singleton_dir P hP (frameTurn n) hG hpn hdG)
    (ae_forward_frame_of_singleton_dir P hP (frameTurn n) hH hpn hdH)
  filter_upwards [ae_isMetricConfig P hP, hG.1.2.1, hH.1.2.1, hK.1.2.1,
    ae_finite_inter_of_canonical_slopes_ne P hP hG hH hrs,
    ae_finite_inter_of_canonical_slopes_ne P hP hH hK hst,
    ae_finite_inter_of_canonical_slopes_ne P hP hG hK hrt,
    hdG, hdH, hdK, hbelow] with ω hω hGr hHr hKr hGH hHK hGK hdGω hdHω hdKω hbelowω x
  apply (endsCCW_frameTurn_iff n).mp
  apply endsCCW_of_shared_singleton_below
    ((frameTurn n).isRay_comp (Glue.isRay_planar hω.1 (hGr x).2))
    ((frameTurn n).isRay_comp (Glue.isRay_planar hω.1 (hHr x).2))
    ((frameTurn n).isRay_comp (Glue.isRay_planar hω.1 (hKr x).2))
    (finite_range_inter_frame _ (hGH x x)) (finite_range_inter_frame _ (hHK x x))
    (finite_range_inter_frame _ (hGK x x)) hpn
  · rw [dir_frame, hdGω x, image_singleton]
  · rw [dir_frame, hdHω x, image_singleton]
  · exact dir_frame_ne_singleton _ (by simpa only [hdKω x] using hLp)
  · exact not_vertical_pair_frame_dir _ (by simpa only [hdKω x] using hLt)
  · exact hbelowω x x

end AhlbergHoffman.A2.PartA
