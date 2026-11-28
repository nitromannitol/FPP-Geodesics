/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAuxFamilies
public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Rotations
public import AhlbergHoffman.A2.PartA.CyclicOrderAux2TestRays

/-!
# Stationary transverse comparison for canonical families in any lattice frame
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

open R418

theorem ae_below_canonical_of_transverse_lt (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P) (F : Frame)
    {G H : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r s : Plane →L[ℝ] ℝ}
    (hG : IsCanonicalFamily P G r) (hH : IsCanonicalFamily P H s)
    (hlt : r (toPlane (F.R.symm (0, 1))) < s (toPlane (F.R.symm (0, 1))))
    (hfG : ∀ᵐ ω ∂P, ∀ x, Tendsto (fun k => (F.R (G ω x k)).1) atTop atTop)
    (hfH : ∀ᵐ ω ∂P, ∀ x, Tendsto (fun k => (F.R (H ω x k)).1) atTop atTop) :
    ∀ᵐ ω ∂P, ∀ x y, Planar.EventuallyBelow (F.R ∘ G ω x) (F.R ∘ H ω y) := by
  let hE := isStationaryExtension_self_of_translationInvariant hP.ergodic.1
  obtain ⟨A, hA, hAe⟩ := exists_coalescing_family_modification hP.ergodic.1 hG.1
  obtain ⟨B, hB, hBe⟩ := exists_coalescing_family_modification hP.ergodic.1 hH.1
  have hAr : ∀ᵐ ω ∂P, BusemannLinearTo ω (A ω 0) r := by
    filter_upwards [hAe, hG.2] with ω he hω
    simpa only [he] using hω
  have hBs : ∀ᵐ ω ∂P, BusemannLinearTo ω (B ω 0) s := by
    filter_upwards [hBe, hH.2] with ω he hω
    simpa only [he] using hω
  have hf : ∀ᵐ ω ∂P, ∀ x, Tendsto (fun k => (F.R (A ω x k)).1) atTop atTop ∧
      Tendsto (fun k => (F.R (B ω x k)).1) atTop atTop := by
    filter_upwards [hAe, hBe, hfG, hfH] with ω heA heB h₁ h₂ x
    simpa only [heA, heB] using And.intro (h₁ x) (h₂ x)
  filter_upwards [ae_below_of_transverse_lt hE (ae_isMetricConfig P hP) F hA hB hAr hBs hlt hf,
    hAe, hBe] with ω hω heA heB x y
  simpa only [R418.Trap.Below, heA, heB] using hω x y

theorem ae_endsCCW_canonical_of_cyc_transverse_order (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P) (F : Frame)
    {G H K : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r s t : Plane →L[ℝ] ℝ}
    (hG : IsCanonicalFamily P G r) (hH : IsCanonicalFamily P H s)
    (hK : IsCanonicalFamily P K t)
    (hcyc : Planar.Cyc (r (toPlane (F.R.symm (0, 1))))
      (s (toPlane (F.R.symm (0, 1)))) (t (toPlane (F.R.symm (0, 1)))))
    (hfG : ∀ᵐ ω ∂P, ∀ x, Tendsto (fun k => (F.R (G ω x k)).1) atTop atTop)
    (hfH : ∀ᵐ ω ∂P, ∀ x, Tendsto (fun k => (F.R (H ω x k)).1) atTop atTop)
    (hfK : ∀ᵐ ω ∂P, ∀ x, Tendsto (fun k => (F.R (K ω x k)).1) atTop atTop) :
    ∀ᵐ ω ∂P, ∀ x, EndsCCW (F.R ∘ G ω x) (F.R ∘ H ω x) (F.R ∘ K ω x) := by
  let hE := isStationaryExtension_self_of_translationInvariant hP.ergodic.1
  obtain ⟨A, hA, hAe⟩ := exists_coalescing_family_modification hP.ergodic.1 hG.1
  obtain ⟨B, hB, hBe⟩ := exists_coalescing_family_modification hP.ergodic.1 hH.1
  obtain ⟨C, hC, hCe⟩ := exists_coalescing_family_modification hP.ergodic.1 hK.1
  have hAr : ∀ᵐ ω ∂P, BusemannLinearTo ω (A ω 0) r := by
    filter_upwards [hAe, hG.2] with ω he hω
    simpa only [he] using hω
  have hBs : ∀ᵐ ω ∂P, BusemannLinearTo ω (B ω 0) s := by
    filter_upwards [hBe, hH.2] with ω he hω
    simpa only [he] using hω
  have hCt : ∀ᵐ ω ∂P, BusemannLinearTo ω (C ω 0) t := by
    filter_upwards [hCe, hK.2] with ω he hω
    simpa only [he] using hω
  have hfA : ∀ᵐ ω ∂P, ∀ x, Tendsto (fun k => (F.R (A ω x k)).1) atTop atTop := by
    filter_upwards [hAe, hfG] with ω he hω
    simpa only [he] using hω
  have hfB : ∀ᵐ ω ∂P, ∀ x, Tendsto (fun k => (F.R (B ω x k)).1) atTop atTop := by
    filter_upwards [hBe, hfH] with ω he hω
    simpa only [he] using hω
  have hfC : ∀ᵐ ω ∂P, ∀ x, Tendsto (fun k => (F.R (C ω x k)).1) atTop atTop := by
    filter_upwards [hCe, hfK] with ω he hω
    simpa only [he] using hω
  filter_upwards [ae_endsCCW_comp_of_cyc_transverse_order hE (ae_isMetricConfig P hP)
    F hA hB hC hAr hBs hCt hcyc hfA hfB hfC, hAe, hBe, hCe]
    with ω hω heA heB heC x
  simpa only [heA, heB, heC] using hω x

theorem ae_forward_frame_of_singleton_dir (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P) (F : Frame)
    {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ}
    (hG : IsCanonicalFamily P G r) {p : Plane} (hp : 0 < frameCoordinates F p 0)
    (hd : ∀ᵐ ω ∂P, ∀ x, dir (G ω x) = {p}) :
    ∀ᵐ ω ∂P, ∀ x, Tendsto (fun k => (F.R (G ω x k)).1) atTop atTop := by
  filter_upwards [ae_isMetricConfig P hP, hG.1.2.1, hd] with ω hω hR hdω x
  exact fst_tendsto_of_singleton_dir (F.isRay_comp (Glue.isRay_planar hω.1 (hR x).2))
    (by simpa only [hdω x, image_singleton, Function.comp_def] using dir_frame F (G ω x)) hp

theorem ae_finite_inter_of_canonical_slopes_ne (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {G H : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r s : Plane →L[ℝ] ℝ}
    (hG : IsCanonicalFamily P G r) (hH : IsCanonicalFamily P H s) (hne : r ≠ s) :
    ∀ᵐ ω ∂P, ∀ x y, (range (G ω x) ∩ range (H ω y)).Finite := by
  filter_upwards [ae_isMetricConfig P hP, hG.1.2.1, hH.1.2.1,
    ae_not_coalesce_of_slopes_ne hG hH hne] with ω hω hGω hHω hnc x y
  exact finite_range_inter_of_not_coalesce hω
    (by simpa only [(hGω x).1] using hGω x)
    (by simpa only [(hHω y).1] using hHω y) (hnc x y)

end AhlbergHoffman.A2.PartA
