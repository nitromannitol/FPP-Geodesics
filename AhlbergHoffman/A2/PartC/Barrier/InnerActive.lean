/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Barrier.InnerSupport
public import AhlbergHoffman.A2.PartC.Barrier.InnerGapRays
public import AhlbergHoffman.R418.Sector.Bigeodesic

/-! # Two measurable directed rays at an active corner

An infinite set of interior canonical slopes supplies two distinct canonical
rays. Otherwise activity supplies a nonempty complementary interval and the rooted gap
approximation. The results on canonical rays and on gaps that are used enter as hypotheses.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartC.Barrier

theorem exists_directed_rays_of_active (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (hA15 : ∀ {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ},
      IsCanonicalFamily P G r → ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, dir (G ω x) ⊆ contactArc μ r)
    (hA21 : ∀ {G₁ G₂ G₃ : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r₁ r₂ r₃ : Plane →L[ℝ] ℝ},
      IsCanonicalFamily P G₁ r₁ → IsCanonicalFamily P G₂ r₂ → IsCanonicalFamily P G₃ r₃ →
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ,
        EndsCCW (G₁ ω x) (G₂ ω x) (G₃ ω x) ↔ SlopeCCW r₁ r₂ r₃)
    (hA26 : ∀ p : Plane, μ.1 p = 1 → (supportSet μ p).extremePoints ℝ ⊆ slopeSet P)
    (hB06 : ∀ {a b : Plane →L[ℝ] ℝ}, IsGap (slopeSet P) a b →
      ∀ {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ},
      IsCanonicalFamily P Ga a → IsCanonicalFamily P Gb b →
      ∀ᵐ ω ∂P, (∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (Ga ω x) g (Gb ω x)) ∨
        ∀ x : ℤ × ℤ, {g | g ∈ rays ω x ∧ EndsCCW (Ga ω x) g (Gb ω x)}.Infinite)
    {p : Plane} (hact : IsActiveCorner P μ p) :
    ∃ Km Kp : Config → ℕ → ℤ × ℤ,
      (∀ k, Measurable fun ω => Km ω k) ∧ (∀ k, Measurable fun ω => Kp ω k) ∧
      ∀ᵐ ω ∂P, Km ω ∈ rays ω 0 ∧ Kp ω ∈ rays ω 0 ∧
        dir (Km ω) = {‖p‖⁻¹ • p} ∧ dir (Kp ω) = {‖p‖⁻¹ • p} ∧ Km ω ≠ Kp ω := by
  classical
  by_cases hfin : (slopeSet P ∩ supportInterior μ p).Finite
  · have hex : ∃ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b ∧
        (∀ r : Plane →L[ℝ] ℝ, IsSupporting μ r → SlopeCCW a r b → r ∈ supportSet μ p) ∧
        ¬ GapEmpty P a b := by
      by_contra h
      push Not at h
      exact hact.2 ⟨hact.1, hfin, h⟩
    obtain ⟨a, b, hab, hJ, hnot⟩ := hex
    obtain ⟨Ga, hGa⟩ := hab.1
    obtain ⟨Gb, hGb⟩ := hab.2.1
    obtain ⟨Km, Kp, hm, hp, hgood⟩ := exists_inner_gap_rays P hP μ hμ hab hGa hGb
      hact.1.1 (fun r hr hccw => (hJ r hr hccw).2) (hB06 hab hGa hGb) hnot
    refine ⟨Km, Kp, hm, hp, ?_⟩
    filter_upwards [hgood] with ω hg
    rcases hg with ⟨hm, hp, hdm, hdp, hord, -⟩
    exact ⟨hm, hp, hdm, hdp, hord.rotate.rotate.left_ne_right.symm⟩
  · obtain ⟨a, b, ha, hb, -, hbounds⟩ := exists_corner_support_extreme_endpoints hact.1
    obtain ⟨r, hr, s, hs, hrs⟩ := Set.Infinite.nontrivial hfin
    have hneparam : cornerSupportParam p r ≠ cornerSupportParam p s := by
      intro h
      exact hrs (cornerSupportParam_injective hact.1.1 hr.2.1 hs.2.1 h)
    have hcanonicalPair : ∀ (r s : Plane →L[ℝ] ℝ), r ∈ slopeSet P ∩ supportInterior μ p →
        s ∈ slopeSet P ∩ supportInterior μ p → cornerSupportParam p r < cornerSupportParam p s →
        ∃ Km Kp : Config → ℕ → ℤ × ℤ,
          (∀ k, Measurable fun ω => Km ω k) ∧ (∀ k, Measurable fun ω => Kp ω k) ∧
          ∀ᵐ ω ∂P, Km ω ∈ rays ω 0 ∧ Kp ω ∈ rays ω 0 ∧
            dir (Km ω) = {‖p‖⁻¹ • p} ∧ dir (Kp ω) = {‖p‖⁻¹ • p} ∧ Km ω ≠ Kp ω := by
      intro r s hr hs hrs
      obtain ⟨Gr, hGr⟩ := hr.1
      obtain ⟨Gs, hGs⟩ := hs.1
      obtain ⟨Ga, hGa⟩ := hA26 p hact.1.1 ha
      have hbetween := corner_supportInterior_param_between hact.1.1 ha.1 hb.1
        (fun t ht => (hbounds t ht).1) (fun t ht => (hbounds t ht).2) ha hb hr.2
      have hp0 : p ≠ 0 := by
        intro h
        have hp := hact.1.1
        simp only [h, map_zero, zero_ne_one] at hp
      have hSlope : SlopeCCW a r s := by
        apply slopeCCW_of_positive_frame_ratios hp0
        · rw [ha.1.2]; exact zero_lt_one
        · rw [hr.2.1.2]; exact zero_lt_one
        · rw [hs.2.1.2]; exact zero_lt_one
        · simpa only [supportFrameSlope, ha.1.2, hr.2.1.2, div_one, cornerSupportParam]
            using hbetween.1
        · simpa only [supportFrameSlope, hr.2.1.2, hs.2.1.2, div_one, cornerSupportParam]
            using hrs
      refine ⟨fun ω => Gr ω 0, fun ω => Gs ω 0,
        fun k => (measurable_pi_apply k).comp ((measurable_pi_apply 0).comp hGr.1.1),
        fun k => (measurable_pi_apply k).comp ((measurable_pi_apply 0).comp hGs.1.1), ?_⟩
      filter_upwards [ae_isMetricConfig P hP, hGr.1.2.1, hGs.1.2.1,
        hA15 hGr, hA15 hGs, hA21 hGa hGr hGs] with ω hω hgr hgs hdr hds hord
      have hdm : dir (Gr ω 0) = {‖p‖⁻¹ • p} := by
        apply (R418.Sector.dir_nonempty
          (Glue.isRay_planar hω.1 (hgr 0).2).tendsto_cofinite).subset_singleton_iff.mp
        rw [← contactArc_eq_singleton_of_supportInterior_corner hact.1 hr.2]
        exact hdr 0
      have hdp : dir (Gs ω 0) = {‖p‖⁻¹ • p} := by
        apply (R418.Sector.dir_nonempty
          (Glue.isRay_planar hω.1 (hgs 0).2).tendsto_cofinite).subset_singleton_iff.mp
        rw [← contactArc_eq_singleton_of_supportInterior_corner hact.1 hs.2]
        exact hds 0
      exact ⟨hgr 0, hgs 0, hdm, hdp, ((hord 0).mpr hSlope).rotate.rotate.left_ne_right.symm⟩
    rcases lt_or_gt_of_ne hneparam with hlt | hgt
    · exact hcanonicalPair r s hr hs hlt
    · exact hcanonicalPair s r hs hr hgt

end AhlbergHoffman.A2.PartC.Barrier
