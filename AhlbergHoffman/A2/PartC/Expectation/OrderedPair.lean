/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Expectation.InnerSelection
public import AhlbergHoffman.A2.PartC.Barrier.InnerActive

/-! # An ordered pair strictly inside an active corner

This refines the inner-ray construction by retaining its positions in
the full canonical corner interval. The pair will provide fixed interior
bounds for the two independently chosen approximation sequences.
-/

@[expose] public section

open MeasureTheory Set AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartC

theorem expectation_cyc_pair_in_nested_interval {α : Type*} [LinearOrder α]
    {a b u v t s e : α} (hab : Cyc b e a)
    (huint : u = a ∨ u = b ∨ Cyc a u b)
    (hvint : v = a ∨ v = b ∨ Cyc a v b)
    (huv : Cyc v e u) (huts : Cyc u t s) (husv : Cyc u s v) :
    Cyc a t s ∧ Cyc a s b := by
  unfold Cyc at *
  grind

theorem expectation_pair_in_nested_interval {ω : Config} (hω : IsMetricConfig ω)
    {x : ℤ × ℤ} {a b u v t s e : ℕ → ℤ × ℤ}
    (ha : a ∈ rays ω x) (hb : b ∈ rays ω x)
    (hu : u ∈ rays ω x) (hv : v ∈ rays ω x)
    (ht : t ∈ rays ω x) (hs : s ∈ rays ω x) (he : e ∈ rays ω x)
    (hab : EndsCCW b e a)
    (huint : u = a ∨ u = b ∨ EndsCCW a u b)
    (hvint : v = a ∨ v = b ∨ EndsCCW a v b)
    (huv : EndsCCW v e u) (huts : EndsCCW u t s) (husv : EndsCCW u s v) :
    EndsCCW a t s ∧ EndsCCW a s b := by
  have hcode {r : ℕ → ℤ × ℤ} (hr : r ∈ rays ω x)
      (h : r = a ∨ r = b ∨ EndsCCW a r b) :
      rayCode r = rayCode a ∨ rayCode r = rayCode b ∨
        Cyc (rayCode a) (rayCode r) (rayCode b) := by
    rcases h with h | h | h
    · exact Or.inl (congrArg rayCode h)
    · exact Or.inr (Or.inl (congrArg rayCode h))
    · exact Or.inr (Or.inr (treeSBtw_of_endsCCW hω ha hr hb h))
  have h1 := treeSBtw_of_endsCCW hω hb he ha hab
  have h2 := hcode hu huint
  have h3 := hcode hv hvint
  have h4 := treeSBtw_of_endsCCW hω hv he hu huv
  have h5 := treeSBtw_of_endsCCW hω hu ht hs huts
  have h6 := treeSBtw_of_endsCCW hω hu hs hv husv
  have hc : Cyc (rayCode a) (rayCode t) (rayCode s) ∧
      Cyc (rayCode a) (rayCode s) (rayCode b) :=
    expectation_cyc_pair_in_nested_interval h1 h2 h3 h4 h5 h6
  exact ⟨Barrier.endsCCW_of_treeSBtw_at_root hω ha ht hs hc.1,
    Barrier.endsCCW_of_treeSBtw_at_root hω ha hs hb hc.2⟩

theorem expectation_exists_ordered_inner_pair (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (hA15 : ∀ {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ},
      IsCanonicalFamily P G r → ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, dir (G ω x) ⊆ contactArc μ r)
    (hA20 : ∀ {G H : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ},
      IsCanonicalFamily P G r → IsCanonicalFamily P H r →
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, G ω x = H ω x)
    (hA21 : ∀ {G₁ G₂ G₃ : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r₁ r₂ r₃ : Plane →L[ℝ] ℝ},
      IsCanonicalFamily P G₁ r₁ → IsCanonicalFamily P G₂ r₂ → IsCanonicalFamily P G₃ r₃ →
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ,
        EndsCCW (G₁ ω x) (G₂ ω x) (G₃ ω x) ↔ SlopeCCW r₁ r₂ r₃)
    (hB06 : ∀ {a b : Plane →L[ℝ] ℝ}, IsGap (slopeSet P) a b →
      ∀ {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ},
      IsCanonicalFamily P Ga a → IsCanonicalFamily P Gb b →
      ∀ᵐ ω ∂P, (∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (Ga ω x) g (Gb ω x)) ∨
        ∀ x : ℤ × ℤ, {g | g ∈ rays ω x ∧ EndsCCW (Ga ω x) g (Gb ω x)}.Infinite)
    (hDs : ∀ r ∈ slopeSet P, IsSupporting μ r)
    {p : Plane} (hact : IsActiveCorner P μ p) {rm rp : Plane →L[ℝ] ℝ}
    (hm : rm ∈ (supportSet μ p).extremePoints ℝ)
    (hp : rp ∈ (supportSet μ p).extremePoints ℝ)
    (hparam : cornerSupportParam p rm < cornerSupportParam p rp)
    (horient : ∀ r ∈ supportInterior μ p, SlopeCCW rm r rp)
    {Gm Gp Gn : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGm : IsCanonicalFamily P Gm rm) (hGp : IsCanonicalFamily P Gp rp)
    (hGn : IsCanonicalFamily P Gn (-rm)) :
    ∃ Hm Hp : Config → ℕ → ℤ × ℤ,
      (∀ k, Measurable fun ω => Hm ω k) ∧ (∀ k, Measurable fun ω => Hp ω k) ∧
      ∀ᵐ ω ∂P, Hm ω ∈ rays ω 0 ∧ Hp ω ∈ rays ω 0 ∧
        dir (Hm ω) = {‖p‖⁻¹ • p} ∧ dir (Hp ω) = {‖p‖⁻¹ • p} ∧
        EndsCCW (Gm ω 0) (Hm ω) (Hp ω) ∧ EndsCCW (Gm ω 0) (Hp ω) (Gp ω 0) := by
  classical
  have hne : rm ≠ rp := fun he => (ne_of_lt hparam) (congrArg (cornerSupportParam p) he)
  have hcompare (r : Plane →L[ℝ] ℝ) (hr : r ∈ supportSet μ p)
      (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hG : IsCanonicalFamily P G r) :
      ∀ᵐ ω ∂P, G ω 0 = Gm ω 0 ∨ G ω 0 = Gp ω 0 ∨ EndsCCW (Gm ω 0) (G ω 0) (Gp ω 0) := by
    by_cases hram : r = rm
    · subst r
      exact (hA20 hG hGm).mono fun _ h => Or.inl (h 0)
    by_cases hrap : r = rp
    · subst r
      exact (hA20 hG hGp).mono fun _ h => Or.inr (Or.inl (h 0))
    have hi := Barrier.supportInterior_of_ne_extreme_endpoints hact.1.1 hm hp hne hr hram hrap
    exact (hA21 hGm hG hGp).mono fun _ h => Or.inr (Or.inr ((h 0).mpr (horient r hi)))
  by_cases hfin : (slopeSet P ∩ supportInterior μ p).Finite
  · have hex : ∃ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b ∧
        (∀ r : Plane →L[ℝ] ℝ, IsSupporting μ r → SlopeCCW a r b → r ∈ supportSet μ p) ∧
        ¬ GapEmpty P a b := by
      by_contra h
      push Not at h
      exact hact.2 ⟨hact.1, hfin, h⟩
    obtain ⟨a, b, hab, hscope, hnot⟩ := hex
    obtain ⟨Ga, hGa⟩ := hab.1
    obtain ⟨Gb, hGb⟩ := hab.2.1
    have haS := hDs a hab.1
    have hbS := hDs b hab.2.1
    have hJ := fun r hr ho => (hscope r hr ho).2
    obtain ⟨haI, hbI⟩ := Barrier.mem_supportSet_endpoints_of_arc haS hbS hab.2.2.1 hJ
    obtain ⟨Km, Kp, hKm, hKp, hgood⟩ := expectation_gap_inner_full_order P hP μ hμ
      hab hGa hGb hact.1.1 hJ (hB06 hab hGa hGb) hnot
    have habext : SlopeCCW b (-rm) a := Barrier.slopeCCW_exterior_of_not_norming
      haS hbS (Barrier.isSupporting_neg (extremePoints_subset hm).1) hab.2.2.1 hJ (by
        rw [neg_apply, (extremePoints_subset hm).2]
        norm_num)
    have hcornerext := Barrier.slopeCCW_neg_of_supportInterior_orientation hact.1.1
      (extremePoints_subset hm) (extremePoints_subset hp) hne horient
    refine ⟨Km 0, Kp 0, hKm 0, hKp 0, ?_⟩
    filter_upwards [ae_isMetricConfig P hP, hGm.1.2.1, hGp.1.2.1, hGn.1.2.1,
      hGa.1.2.1, hGb.1.2.1, hcompare a haI Ga hGa, hcompare b hbI Gb hGb,
      hA21 hGp hGn hGm, hA21 hGb hGn hGa, hgood]
      with ω hω hgm hgp hgn hga hgb hca hcb hcorder hgorder hg
    have hn := hg.1 0
    have hpair := expectation_pair_in_nested_interval hω (hgm 0) (hgp 0) (hga 0) (hgb 0)
      hn.1 hn.2.1 (hgn 0) ((hcorder 0).mpr hcornerext) hca hcb ((hgorder 0).mpr habext)
      hn.2.2.2.2.1 hn.2.2.2.2.2.2.1
    exact ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hpair.1, hpair.2⟩
  · obtain ⟨r, hr, s, hs, hrs⟩ := Set.Infinite.nontrivial hfin
    have hneparam : cornerSupportParam p r ≠ cornerSupportParam p s := by
      intro h
      exact hrs (cornerSupportParam_injective hact.1.1 hr.2.1 hs.2.1 h)
    wlog hlt : cornerSupportParam p r < cornerSupportParam p s generalizing r s
    · exact this s hs r hr hrs.symm hneparam.symm (lt_of_le_of_ne (le_of_not_gt hlt) hneparam.symm)
    obtain ⟨Gr, hGr⟩ := hr.1
    obtain ⟨Gs, hGs⟩ := hs.1
    have hp0 : p ≠ 0 := by
      intro he
      have h := hact.1.1
      simp only [he, map_zero, zero_ne_one] at h
    have hbefore : cornerSupportParam p rm < cornerSupportParam p r := by
      have ho := horient r hr.2
      have hbounds := (Barrier.mem_supportSet_of_slopeCCW hact.1.1
        (extremePoints_subset hm) (extremePoints_subset hp) hparam (hDs r ⟨Gr, hGr⟩) ho).2
      exact hbounds.1
    have hSlope : SlopeCCW rm r s := by
      apply slopeCCW_of_positive_frame_ratios hp0
      · rw [(extremePoints_subset hm).2]; exact zero_lt_one
      · rw [hr.2.1.2]; exact zero_lt_one
      · rw [hs.2.1.2]; exact zero_lt_one
      · simpa only [supportFrameSlope, (extremePoints_subset hm).2, hr.2.1.2,
          div_one, cornerSupportParam] using hbefore
      · simpa only [supportFrameSlope, hr.2.1.2, hs.2.1.2, div_one, cornerSupportParam] using hlt
    refine ⟨fun ω => Gr ω 0, fun ω => Gs ω 0,
      fun k => (measurable_pi_apply k).comp ((measurable_pi_apply 0).comp hGr.1.1),
      fun k => (measurable_pi_apply k).comp ((measurable_pi_apply 0).comp hGs.1.1), ?_⟩
    filter_upwards [ae_isMetricConfig P hP, hGr.1.2.1, hGs.1.2.1, hA15 hGr, hA15 hGs,
      hA21 hGm hGr hGs, hA21 hGm hGs hGp] with ω hω hgr hgs hdr hds ho1 ho2
    have hdir {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ}
        (hgi : G ω 0 ∈ rays ω 0) (hdi : dir (G ω 0) ⊆ contactArc μ r)
        (hri : r ∈ supportInterior μ p) : dir (G ω 0) = {‖p‖⁻¹ • p} := by
      apply (R418.Sector.dir_nonempty
        (Glue.isRay_planar hω.1 hgi.2).tendsto_cofinite).subset_singleton_iff.mp
      rw [← Barrier.contactArc_eq_singleton_of_supportInterior_corner hact.1 hri]
      exact hdi
    exact ⟨hgr 0, hgs 0, hdir (hgr 0) (hdr 0) hr.2, hdir (hgs 0) (hds 0) hs.2,
      (ho1 0).mpr hSlope, (ho2 0).mpr (horient s hs.2)⟩

end AhlbergHoffman.A2.PartC
