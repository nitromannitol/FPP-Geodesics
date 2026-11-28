/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Obligations.Contact.SupportingFamilyAuxGeometry

public section

open Set Topology

namespace AhlbergHoffman.Ordinary.SupportingFamilyAux

/-- Invert the first coefficient on a compact piece of the path of supporting forms. -/
theorem exists_coefficient_family (μ : PlaneNorm)
    (hswap : ∀ x : Plane, μ.1 (!₂[x 1, x 0]) = μ.1 x)
    (hrefl : ∀ x : Plane, μ.1 (!₂[-x 0, x 1]) = μ.1 x)
    (hdiff : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ μ.1 x)
    (f : Plane →L[ℝ] ℝ) (hf : IsSupporting μ f) (hf2 : 0 < f (!₂[0, 1])) :
    ∃ (a b : ℝ) (φ : ℝ → Plane →L[ℝ] ℝ), a < f (!₂[1, 0]) ∧ f (!₂[1, 0]) < b ∧
      φ (f (!₂[1, 0])) = f ∧ ContinuousOn φ (Icc a b) ∧
      ∀ s ∈ Icc a b, IsSupporting μ (φ s) ∧ φ s (!₂[1, 0]) = s ∧
        0 < φ s (!₂[0, 1]) := by
  classical
  obtain ⟨ψ, hψ, hψ0, hψinj, hψsup⟩ := exists_supporting_path μ f hf hf2
  let r : ℝ → ℝ := fun t => ψ t (!₂[1, 0])
  have hr : Continuous r := hψ.clm_apply continuous_const
  have hrinj : Function.Injective r := by
    intro s t hst
    apply hψinj
    exact supporting_eq_of_first_eq μ hswap hrefl hdiff (ψ s) (ψ t)
      (hψsup s).1 (hψsup t).1 (hψsup s).2 (hψsup t).2 hst
  let a := min (r (-1)) (r 1)
  let b := max (r (-1)) (r 1)
  have hbounds : a < r 0 ∧ r 0 < b := by
    rcases hr.strictMono_of_inj hrinj with hm | hm
    · exact ⟨lt_of_le_of_lt (min_le_left _ _) (hm (by norm_num)),
        lt_of_lt_of_le (hm (by norm_num)) (le_max_right _ _)⟩
    · exact ⟨lt_of_le_of_lt (min_le_right _ _) (hm (by norm_num)),
        lt_of_lt_of_le (hm (by norm_num)) (le_max_left _ _)⟩
  have himage : r '' Icc (-1 : ℝ) 1 = Icc a b := by
    rcases hr.strictMono_of_inj hrinj with hm | hm
    · have hab : r (-1) ≤ r 1 := (hm (show (-1 : ℝ) < 1 by norm_num)).le
      have h := hr.continuousOn.image_Icc_of_monotoneOn (a := (-1 : ℝ)) (b := 1)
        (by norm_num) (hm.monotone.monotoneOn _)
      simpa only [a, b, min_eq_left hab,
        max_eq_right hab] using h
    · have hab : r 1 ≤ r (-1) := (hm (show (-1 : ℝ) < 1 by norm_num)).le
      have h := hr.continuousOn.image_Icc_of_antitoneOn (a := (-1 : ℝ)) (b := 1)
        (by norm_num) (hm.antitone.antitoneOn _)
      simpa only [a, b, min_eq_right hab,
        max_eq_left hab] using h
  let R : Icc (-1 : ℝ) 1 → Icc a b := fun t =>
    ⟨r t, himage ▸ mem_image_of_mem r t.property⟩
  have hR : Function.Bijective R := by
    constructor
    · intro s t hst
      exact Subtype.ext (hrinj (congrArg Subtype.val hst))
    · intro s
      have hs : s.val ∈ r '' Icc (-1 : ℝ) 1 := by rw [himage]; exact s.property
      obtain ⟨t, ht, hts⟩ := hs
      exact ⟨⟨t, ht⟩, Subtype.ext hts⟩
  let : CompactSpace (Icc (-1 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let H : Icc (-1 : ℝ) 1 ≃ₜ Icc a b :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective R hR)
      ((hr.comp continuous_subtype_val).subtype_mk _)
  have hH (t : Icc (-1 : ℝ) 1) : (H t).val = r t := rfl
  let φ : ℝ → Plane →L[ℝ] ℝ := fun s =>
    if hs : s ∈ Icc a b then ψ (H.symm ⟨s, hs⟩) else f
  have hφ (s : Icc a b) : φ s = ψ (H.symm s) := by simp only [φ, dite_eq_left s.property]
  have hφcont : ContinuousOn φ (Icc a b) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (hψ.comp (continuous_subtype_val.comp H.symm.continuous)).congr
      (fun s => (hφ s).symm)
  have hφr (s : Icc a b) : r (H.symm s) = s := by
    rw [← hH, H.apply_symm_apply]
  have hr0 : r 0 = f (!₂[1, 0]) := by simp only [r, hψ0]
  refine ⟨a, b, φ, hr0 ▸ hbounds.1, hr0 ▸ hbounds.2, ?_, hφcont, ?_⟩
  · have hmem : f (!₂[1, 0]) ∈ Icc a b := ⟨(hr0 ▸ hbounds.1).le, (hr0 ▸ hbounds.2).le⟩
    rw [hφ ⟨_, hmem⟩]
    have hz : ((H.symm ⟨f (!₂[1, 0]), hmem⟩).val : ℝ) = 0 :=
      hrinj ((hφr ⟨_, hmem⟩).trans hr0.symm)
    rw [hz, hψ0]
  · intro s hs
    rw [hφ ⟨s, hs⟩]
    exact ⟨(hψsup _).1, hφr ⟨s, hs⟩, (hψsup _).2⟩

/-- The union of contact arcs over a compact set of forms is compact. -/
theorem isCompact_contact_union (μ : PlaneNorm) (K : Set (Plane →L[ℝ] ℝ))
    (hK : IsCompact K) : IsCompact {u : Plane | ∃ g ∈ K, u ∈ contactArc μ g} := by
  let G : Set ((Plane →L[ℝ] ℝ) × Plane) :=
    (K ×ˢ Metric.sphere 0 1) ∩ {p | μ.1 p.2 = p.1 p.2}
  have hclosed : IsClosed {p : (Plane →L[ℝ] ℝ) × Plane | μ.1 p.2 = p.1 p.2} :=
    isClosed_eq ((Convex.continuous_seminorm μ.1).comp continuous_snd)
      (continuous_fst.clm_apply continuous_snd)
  have hG : IsCompact G := (hK.prod (isCompact_sphere (0 : Plane) 1)).inter_right hclosed
  have heq : Prod.snd '' G = {u : Plane | ∃ g ∈ K, u ∈ contactArc μ g} := by
    ext u
    constructor
    · rintro ⟨⟨g, v⟩, ⟨⟨hg, hv⟩, he⟩, rfl⟩
      exact ⟨g, hg, by simpa only [Metric.mem_sphere, dist_zero_right] using hv, he⟩
    · rintro ⟨g, hg, hu⟩
      exact ⟨(g, u), ⟨⟨hg, by simpa only [Metric.mem_sphere, dist_zero_right] using hu.1⟩,
        hu.2⟩, rfl⟩
  rw [← heq]
  exact hG.image continuous_snd

end AhlbergHoffman.Ordinary.SupportingFamilyAux
