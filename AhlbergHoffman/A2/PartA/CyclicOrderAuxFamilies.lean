/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAuxComparison
public import AhlbergHoffman.A2.PartA.CyclicOrderAuxPlanar

/-!
# Circular order of stationary families in a common forward half-plane
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

open R418 R418.Trap

theorem exists_coalescing_family_modification {P : Measure Config}
    (hP : IsTranslationInvariant P) {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hG : IsCoalescingFamily P G) :
    ∃ A : Config → ℤ × ℤ → ℕ → ℤ × ℤ,
      IsCoalescingRayFamily P envAct id A ∧ ∀ᵐ ω ∂P, A ω = G ω := by
  let hE := isStationaryExtension_self_of_translationInvariant hP
  have hm : ∀ x k, Measurable fun ω => G ω x k := fun x k =>
    (measurable_pi_iff.mp (measurable_pi_iff.mp hG.1 x)) k
  have hcov : ∀ z, ∀ᵐ ω ∂P, ∀ x k, G (envAct z ω) x k = G ω (x + z) k - z := by
    intro z
    filter_upwards [hG.2.2.1] with ω hω x k
    rw [envAct, ← latticeShift_eq_shift]
    exact congrFun (hω x z) k
  obtain ⟨A, hAm, hAc, hAe⟩ := hE.exists_covariant_family (fun x k => (hm x k).aemeasurable) hcov
  refine ⟨A, ⟨⟨hAm, hAc, ?_⟩, ?_⟩, hAe⟩
  · filter_upwards [hAe, hG.2.1] with ω he hω
    rwa [he]
  · filter_upwards [hAe, hG.2.2.2] with ω he hω
    rwa [he]

theorem ae_endsCCW_comp_of_strict_transverse_order {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Config} [IsProbabilityMeasure P] {Q : Measure Ω}
    {τ : ℤ × ℤ → Ω → Ω} {π : Ω → Config}
    (hE : IsStationaryExtension P Q τ π) (hmetric : ∀ᵐ ω ∂Q, IsMetricConfig (π ω)) (F : Frame)
    {A H K : Ω → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hA : IsCoalescingRayFamily Q τ π A) (hH : IsCoalescingRayFamily Q τ π H)
    (hK : IsCoalescingRayFamily Q τ π K) {r s t : Plane →L[ℝ] ℝ}
    (hr : ∀ᵐ ω ∂Q, BusemannLinearTo (π ω) (A ω 0) r)
    (hs : ∀ᵐ ω ∂Q, BusemannLinearTo (π ω) (H ω 0) s)
    (ht : ∀ᵐ ω ∂Q, BusemannLinearTo (π ω) (K ω 0) t)
    (hrs : r (toPlane (F.R.symm (0, 1))) < s (toPlane (F.R.symm (0, 1))))
    (hst : s (toPlane (F.R.symm (0, 1))) < t (toPlane (F.R.symm (0, 1))))
    (hfA : ∀ᵐ ω ∂Q, ∀ x, Tendsto (fun k => (F.R (A ω x k)).1) atTop atTop)
    (hfH : ∀ᵐ ω ∂Q, ∀ x, Tendsto (fun k => (F.R (H ω x k)).1) atTop atTop)
    (hfK : ∀ᵐ ω ∂Q, ∀ x, Tendsto (fun k => (F.R (K ω x k)).1) atTop atTop) :
    ∀ᵐ ω ∂Q, ∀ x, EndsCCW (F.R ∘ A ω x) (F.R ∘ H ω x) (F.R ∘ K ω x) := by
  have hAH := ae_below_of_transverse_lt hE hmetric F hA hH hr hs hrs (by
    filter_upwards [hfA, hfH] with ω h₁ h₂ x
    exact ⟨h₁ x, h₂ x⟩)
  have hHK := ae_below_of_transverse_lt hE hmetric F hH hK hs ht hst (by
    filter_upwards [hfH, hfK] with ω h₁ h₂ x
    exact ⟨h₁ x, h₂ x⟩)
  filter_upwards [hAH, hHK, hmetric, hA.ae_mem_rays, hH.ae_mem_rays, hK.ae_mem_rays,
    hfA, hfH, hfK] with ω hAHω hHKω hω hAr hHr hKr hfAω hfHω hfKω x
  have hab : A ω x ≠ H ω x := ne_of_below (hAHω x x)
  have hbc : H ω x ≠ K ω x := ne_of_below (hHKω x x)
  have hac : A ω x ≠ K ω x := ne_of_below ((hAHω x x).trans (hHKω x x))
  apply (endsCCW_iff_cyclic_eventuallyBelow
    (F.isRay_comp (Glue.isRay_planar hω.1 (hAr x).2))
    (F.isRay_comp (Glue.isRay_planar hω.1 (hHr x).2))
    (F.isRay_comp (Glue.isRay_planar hω.1 (hKr x).2))
    (congrArg F.R ((hHr x).1.trans (hAr x).1.symm))
    (congrArg F.R ((hKr x).1.trans (hAr x).1.symm))
    (F.treeLike_comp (Glue.treeLike_of_mem_rays hω.2.2 (hAr x) (hHr x)))
    (F.treeLike_comp (Glue.treeLike_of_mem_rays hω.2.2 (hHr x) (hKr x)))
    (F.treeLike_comp (Glue.treeLike_of_mem_rays hω.2.2 (hAr x) (hKr x)))
    (fun he => hac (funext fun k => F.injective (congrFun he k)))
    (fun he => hab (funext fun k => F.injective (congrFun he k)))
    (fun he => hbc (funext fun k => F.injective (congrFun he k))) (hfAω x) (hfHω x) (hfKω x)).mpr
  exact Or.inl ⟨hAHω x x, hHKω x x⟩

theorem ae_endsCCW_comp_of_cyc_transverse_order {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Config} [IsProbabilityMeasure P] {Q : Measure Ω}
    {τ : ℤ × ℤ → Ω → Ω} {π : Ω → Config}
    (hE : IsStationaryExtension P Q τ π) (hmetric : ∀ᵐ ω ∂Q, IsMetricConfig (π ω)) (F : Frame)
    {A H K : Ω → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hA : IsCoalescingRayFamily Q τ π A) (hH : IsCoalescingRayFamily Q τ π H)
    (hK : IsCoalescingRayFamily Q τ π K) {r s t : Plane →L[ℝ] ℝ}
    (hr : ∀ᵐ ω ∂Q, BusemannLinearTo (π ω) (A ω 0) r)
    (hs : ∀ᵐ ω ∂Q, BusemannLinearTo (π ω) (H ω 0) s)
    (ht : ∀ᵐ ω ∂Q, BusemannLinearTo (π ω) (K ω 0) t)
    (hcyc : Planar.Cyc (r (toPlane (F.R.symm (0, 1))))
      (s (toPlane (F.R.symm (0, 1)))) (t (toPlane (F.R.symm (0, 1)))))
    (hfA : ∀ᵐ ω ∂Q, ∀ x, Tendsto (fun k => (F.R (A ω x k)).1) atTop atTop)
    (hfH : ∀ᵐ ω ∂Q, ∀ x, Tendsto (fun k => (F.R (H ω x k)).1) atTop atTop)
    (hfK : ∀ᵐ ω ∂Q, ∀ x, Tendsto (fun k => (F.R (K ω x k)).1) atTop atTop) :
    ∀ᵐ ω ∂Q, ∀ x, EndsCCW (F.R ∘ A ω x) (F.R ∘ H ω x) (F.R ∘ K ω x) := by
  rcases hcyc with ⟨hrs, hst⟩ | ⟨hst, htr⟩ | ⟨htr, hrs⟩
  · exact ae_endsCCW_comp_of_strict_transverse_order hE hmetric F hA hH hK hr hs ht
      hrs hst hfA hfH hfK
  · filter_upwards [ae_endsCCW_comp_of_strict_transverse_order hE hmetric F hH hK hA hs ht hr
      hst htr hfH hfK hfA] with ω hω x
    exact (hω x).rotate.rotate
  · filter_upwards [ae_endsCCW_comp_of_strict_transverse_order hE hmetric F hK hA hH ht hr hs
      htr hrs hfK hfA hfH] with ω hω x
    exact (hω x).rotate

end AhlbergHoffman.A2.PartA
