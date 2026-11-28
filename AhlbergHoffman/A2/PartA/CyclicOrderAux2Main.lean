/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAux2CornerFamilies
public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Contacts
public import AhlbergHoffman.A2.PartA.Obligations.Families

/-!
# Slope order implies end order for three canonical families
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartA

open R418

theorem ae_endsCCW_of_common_singleton_pair (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {G H K : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r s t : Plane →L[ℝ] ℝ}
    (hG : IsCanonicalFamily P G r) (hH : IsCanonicalFamily P H s)
    (hK : IsCanonicalFamily P K t) {μ : PlaneNorm}
    (hr : IsSupporting μ r) (hs : IsSupporting μ s) (ht : IsSupporting μ t)
    {p : Plane} (hpr : p ∈ contactArc μ r) (hps : p ∈ contactArc μ s)
    {L : Set Plane} (hL : L.Nonempty) (hLt : L ⊆ contactArc μ t)
    (ho : SlopeCCW r s t)
    (hdG : ∀ᵐ ω ∂P, ∀ x, dir (G ω x) = {p})
    (hdH : ∀ᵐ ω ∂P, ∀ x, dir (H ω x) = {p})
    (hdK : ∀ᵐ ω ∂P, ∀ x, dir (K ω x) = L) :
    ∀ᵐ ω ∂P, ∀ x, EndsCCW (G ω x) (H ω x) (K ω x) := by
  by_cases he : L = {p}
  · have hpt : p ∈ contactArc μ t := hLt (he.symm ▸ mem_singleton p)
    exact ae_endsCCW_of_singleton_dirs P hP hG hH hK hpr hps hpt ho hdG hdH
      (by simpa only [he] using hdK)
  · exact ae_endsCCW_of_shared_singleton_dirs P hP hG hH hK hr hs ht hpr hps hL hLt he
      ho hdG hdH hdK

theorem ae_endsCCW_of_slopeCCW (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {G H K : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r s t : Plane →L[ℝ] ℝ}
    (hG : IsCanonicalFamily P G r) (hH : IsCanonicalFamily P H s)
    (hK : IsCanonicalFamily P K t) (ho : SlopeCCW r s t) :
    ∀ᵐ ω ∂P, ∀ x, EndsCCW (G ω x) (H ω x) (K ω x) := by
  classical
  obtain ⟨μ, hμ, -, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  have hr := isSupporting_of_isCanonicalFamily P hP μ hμ hG
  have hs := isSupporting_of_isCanonicalFamily P hP μ hμ hH
  have ht := isSupporting_of_isCanonicalFamily P hP μ hμ hK
  obtain ⟨A, hAr, -, hA, hdG⟩ := exists_common_dir P hP μ hμ hG
  obtain ⟨B, hBs, -, hB, hdH⟩ := exists_common_dir P hP μ hμ hH
  obtain ⟨C, hCt, -, hC, hdK⟩ := exists_common_dir P hP μ hμ hK
  by_cases hAB : ∃ p, A = {p} ∧ B = {p}
  · obtain ⟨p, hAp, hBp⟩ := hAB
    exact ae_endsCCW_of_common_singleton_pair P hP hG hH hK hr hs ht
      (hAr (hAp.symm ▸ mem_singleton p)) (hBs (hBp.symm ▸ mem_singleton p)) hC.1 hCt ho
      (by simpa only [hAp] using hdG) (by simpa only [hBp] using hdH) hdK
  by_cases hBC : ∃ p, B = {p} ∧ C = {p}
  · obtain ⟨p, hBp, hCp⟩ := hBC
    filter_upwards [ae_endsCCW_of_common_singleton_pair P hP hH hK hG hs ht hr
      (hBs (hBp.symm ▸ mem_singleton p)) (hCt (hCp.symm ▸ mem_singleton p)) hA.1 hAr ho.rotate
      (by simpa only [hBp] using hdH) (by simpa only [hCp] using hdK) hdG] with ω hω x
    exact (hω x).rotate.rotate
  by_cases hAC : ∃ p, A = {p} ∧ C = {p}
  · obtain ⟨p, hAp, hCp⟩ := hAC
    filter_upwards [ae_endsCCW_of_common_singleton_pair P hP hK hG hH ht hr hs
      (hCt (hCp.symm ▸ mem_singleton p)) (hAr (hAp.symm ▸ mem_singleton p)) hB.1 hBs ho.rotate.rotate
      (by simpa only [hCp] using hdK) (by simpa only [hAp] using hdG) hdH] with ω hω x
    exact (hω x).rotate
  obtain ⟨hrs, hst, hrt⟩ := slopeCCW_pairwise_ne ho
  filter_upwards [ae_isMetricConfig P hP, hG.1.2.1, hH.1.2.1, hK.1.2.1, hdG, hdH, hdK,
    ae_finite_inter_of_canonical_slopes_ne P hP hG hH hrs,
    ae_finite_inter_of_canonical_slopes_ne P hP hH hK hst,
    ae_finite_inter_of_canonical_slopes_ne P hP hG hK hrt]
    with ω hω hGr hHr hKr hdGω hdHω hdKω hGH hHK hGK x
  apply endsCCW_of_contact_direction_sets hr hs ht
    (Glue.isRay_planar hω.1 (hGr x).2) (Glue.isRay_planar hω.1 (hHr x).2)
    (Glue.isRay_planar hω.1 (hKr x).2) (hGH x x) (hHK x x) (hGK x x)
    (by simpa only [hdGω x] using hAr) (by simpa only [hdHω x] using hBs)
    (by simpa only [hdKω x] using hCt) ?_ ho
  intro u
  rw [hdGω x, hdHω x, hdKω x]
  exact ⟨fun h => hAB ⟨u, h⟩, fun h => hBC ⟨u, h⟩, fun h => hAC ⟨u, h⟩⟩

end AhlbergHoffman.A2.PartA
