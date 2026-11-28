/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Determinants

/-!
# Cyclic order of distinct contact directions of ordered supporting normals
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartA

theorem argCCW_contacts_of_slopeCCW {μ : PlaneNorm} {r s t : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) (hs : IsSupporting μ s) (ht : IsSupporting μ t)
    {u v w : Plane} (hu : u ∈ contactArc μ r) (hv : v ∈ contactArc μ s)
    (hw : w ∈ contactArc μ t) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (horder : SlopeCCW r s t) :
    ArgCCW (planeToComplex u) (planeToComplex v) (planeToComplex w) := by
  have hpos (ρ : Plane →L[ℝ] ℝ) (hρ : IsSupporting μ ρ) : 0 < ‖slopeNormal ρ‖ :=
    norm_pos_iff.mpr (slopeNormal_ne_zero_of_supporting hρ)
  have hnorm (ρ : Plane →L[ℝ] ℝ) (hρ : IsSupporting μ ρ) :
      ‖‖slopeNormal ρ‖⁻¹ • slopeNormal ρ‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos ρ hρ).ne']
  have hprod {ρ σ : Plane →L[ℝ] ℝ} (hρ : IsSupporting μ ρ) (hσ : IsSupporting μ σ)
      {p q : Plane} (hp : p ∈ contactArc μ ρ) (hq : q ∈ contactArc μ σ) :
      0 ≤ complexDet (‖slopeNormal ρ‖⁻¹ • slopeNormal ρ)
        (‖slopeNormal σ‖⁻¹ • slopeNormal σ) * complexDet (planeToComplex p) (planeToComplex q) := by
    rw [complexDet_smul, mul_assoc]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
      (inv_nonneg.mpr (norm_nonneg _))) (contact_det_product_nonneg hρ hσ hp hq)
  have ho : ArgCCW (‖slopeNormal r‖⁻¹ • slopeNormal r)
      (‖slopeNormal s‖⁻¹ • slopeNormal s) (‖slopeNormal t‖⁻¹ • slopeNormal t) := by
    apply (argCCW_pos_smul_iff (inv_pos.mpr (hpos r hr))
      (inv_pos.mpr (hpos s hs)) (inv_pos.mpr (hpos t ht))).mpr
    exact horder
  have hinj : Function.Injective planeToComplex := by
    intro p q hpq
    apply (Convex.eq_iff p q).mpr
    simpa only [planeToComplex] using And.intro (congrArg Complex.re hpq) (congrArg Complex.im hpq)
  have hU := (norm_planeToComplex u).trans hu.1
  have hV := (norm_planeToComplex v).trans hv.1
  have hW := (norm_planeToComplex w).trans hw.1
  have hUV : planeToComplex u ≠ planeToComplex v := fun he => huv (hinj he)
  have hVW : planeToComplex v ≠ planeToComplex w := fun he => hvw (hinj he)
  have hUW : planeToComplex u ≠ planeToComplex w := fun he => huw (hinj he)
  have hUVprod := hprod hr hs hu hv
  have hVWprod := hprod hs ht hv hw
  have hWUprod := hprod ht hr hw hu
  rcases argCCW_two_pos_dets (hnorm r hr) (hnorm s hs) (hnorm t ht) ho with hUVn | hVWn | hWUn
  · exact argCCW_of_two_nonneg_dets hU hV hW hUV hVW hUW
      (nonneg_of_mul_nonneg_right hUVprod hUVn.1)
      (nonneg_of_mul_nonneg_right hVWprod hUVn.2)
  · exact (argCCW_of_two_nonneg_dets hV hW hU hVW hUW.symm hUV.symm
      (nonneg_of_mul_nonneg_right hVWprod hVWn.1)
      (nonneg_of_mul_nonneg_right hWUprod hVWn.2)).rotate.rotate
  · exact (argCCW_of_two_nonneg_dets hW hU hV hUW.symm hUV hVW.symm
      (nonneg_of_mul_nonneg_right hWUprod hWUn.1)
      (nonneg_of_mul_nonneg_right hUVprod hWUn.2)).rotate

end AhlbergHoffman.A2.PartA
