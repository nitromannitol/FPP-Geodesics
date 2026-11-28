/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.Frame.Diamond
import Mathlib.Tactic.Linarith

/-!
# A frame for compact connected contact sets

The extreme contact directions determine either a strict cone or the
orthogonal full-width diamond case.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman Set

theorem exists_frame_of_rotated_contact_sets (μ : PlaneNorm)
    (hrot : ∀ x : Plane, μ.1 (planeRot x) = μ.1 x)
    {q : Plane →L[ℝ] ℝ} (hq : IsSupporting μ q)
    {K : Set Plane} (hK : IsCompact K) (hconn : IsConnected K)
    (hsub : K ⊆ contactArc μ q) :
    ∃ A : Plane ≃ₗᵢ[ℝ] Plane, LinearMap.det A.toLinearMap = 1 ∧
      (∀ u ∈ K, 0 ≤ (A u) 0 ∧ (A u) 1 ≤ 0) ∧
      (∀ u ∈ planeRot '' K, 0 ≤ (A u) 0 ∧ 0 ≤ (A u) 1) ∧
      ((∃ c : ℝ, 0 < c ∧ ∀ u ∈ K ∪ planeRot '' K,
          c * |(A u) 1| < (A u) 0) ∨
        (∃ a : ℝ, 0 < a ∧
          (∀ p : Plane, μ.1 p = a * (|(A p) 0| + |(A p) 1|)) ∧
          K = {u : Plane | ‖u‖ = 1 ∧ 0 ≤ (A u) 0 ∧ (A u) 1 ≤ 0})) := by
  obtain ⟨u, v, huK, hvK, hmin, hmax, hbetween⟩ :=
    contactSlope_extrema μ hK hconn hsub
  have hu : u ∈ contactArc μ q := hsub huK
  have hv : v ∈ contactArc μ q := hsub hvK
  have hminmax : contactSlope q u ≤ contactSlope q v := hmin v hvK
  by_cases heq : contactSlope q u = contactSlope q v
  · have hsingle : ∀ w ∈ K, w = u := by
      intro w hw
      have hwmin := hmin w hw
      have hwmax := hmax w hw
      have hslope : contactSlope q u = contactSlope q w := by
        linarith
      exact (contactSlope_injective (μ := μ) (q := q) (hq := hq)
        (u := u) (v := w) hu (hsub hw) hslope).symm
    obtain ⟨A, hdetA, hKquad, hJKquad, ⟨c, hc, hmargin⟩⟩ :=
      exists_frame_of_singleton_contact μ hu hsingle
    exact ⟨A, hdetA, hKquad, hJKquad, Or.inl ⟨c, hc, hmargin⟩⟩
  · have hslt : contactSlope q u < contactSlope q v := lt_of_le_of_ne hminmax heq
    have hdot : 0 ≤ planeDot u v := contactSlope_dot_nonneg μ hrot hq hu hv
    by_cases hdotpos : 0 < planeDot u v
    · obtain ⟨A, hdetA, hKquad, hJKquad, ⟨c, hc, hmargin⟩⟩ :=
        exists_strict_contact_frame μ hq hsub hu hv
          (fun w hw => ⟨hmin w hw, hmax w hw⟩) hslt hdotpos
      exact ⟨A, hdetA, hKquad, hJKquad, Or.inl ⟨c, hc, hmargin⟩⟩
    · have hdotzero : planeDot u v = 0 := le_antisymm (le_of_not_gt hdotpos) hdot
      have hends := contactSlope_endpoints_of_orthogonal μ hrot hq hu hv hminmax hdotzero
      have hdet : 0 < planeDet u v := contactSlope_det_pos_of_lt μ hq hu hv hslt
      obtain ⟨A, hdetA, hu0, hu1, hv0, hv1, _, _, _, _, hcomm, hdotPres, _⟩ :=
        frame_of_nonobtuse_unit_pair hu.1 hv.1 hdot
      have hKquad : ∀ w ∈ K, 0 ≤ (A w) 0 ∧ (A w) 1 ≤ 0 := by
        intro w hw
        have huw : 0 ≤ planeDet u w :=
          contactSlope_det_nonneg_of_le μ hq hu (hsub hw) (hmin w hw)
        have hwv : 0 ≤ planeDet w v :=
          contactSlope_det_nonneg_of_le μ hq (hsub hw) hv (hmax w hw)
        exact frame_quadrant_of_between A hdet rfl hu0 hu1 hv0 hv1 huw hwv
      have hJKquad : ∀ w ∈ planeRot '' K, 0 ≤ (A w) 0 ∧ 0 ≤ (A w) 1 := by
        intro z hz
        rcases hz with ⟨w, hw, rfl⟩
        have hwquad := hKquad w hw
        rw [hcomm w]
        change 0 ≤ -(A w) 1 ∧ 0 ≤ (A w) 0
        exact ⟨neg_nonneg.mpr hwquad.2, hwquad.1⟩
      have hfullrange : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
          ∃ w ∈ K, contactSlope q w = t := by
        intro t ht
        have ht' : t ∈ Set.Icc (contactSlope q u) (contactSlope q v) := by
          simpa [hends.1, hends.2] using ht
        exact hbetween t ht'
      have hKeq := contact_quadrant_eq_of_full_slope_range μ hrot hq hsub
        hu hv ⟨hu0, hu1⟩ ⟨hv0, hv1⟩ hdotzero hdotPres hKquad hfullrange
      obtain ⟨a, ha, hdiamond⟩ :=
        rotated_diamond_norm μ hrot hq hcomm hu hv ⟨hu0, hu1⟩ ⟨hv0, hv1⟩ hdotzero hdotPres
      exact ⟨A, hdetA, hKquad, hJKquad,
        Or.inr ⟨a, ha, hdiamond, hKeq⟩⟩

end AhlbergHoffman.A2.PartB.Late
