/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
import AhlbergHoffman.Ordinary.Obligations.Contact.SupportingFamilyAuxFamily

/-!
# A continuous family of supporting forms through `f`, indexed by the first coefficient

Source: Part I, Section 8 (the arc `J`, the coordinate `r(f) = f(e₁)` and its inverse `f_r`; `K_s`, the compact union `U`).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **A continuous family of supporting forms through `f`, indexed by the first coefficient** (Part I, Section 8).
Let `μ` be a norm with the coordinate symmetries that is differentiable away from the origin, and `f` a supporting form
with `f e₂ > 0`. Then there are `a < f e₁ < b` and a family `φ s` (`s ∈ [a, b]`), continuous, of supporting forms with
`φ s e₁ = s`, `φ s e₂ > 0` and `φ (f e₁) = f`, such that the union `U` of their contacts is compact, lies in the open
upper half-plane and contains the contact of the derivative of `μ` at each of its points. -/
theorem exists_continuous_supporting_family (μ : PlaneNorm)
    (hswap : ∀ x : Plane, μ.1 (!₂[x 1, x 0]) = μ.1 x) (hrefl : ∀ x : Plane, μ.1 (!₂[-x 0, x 1]) = μ.1 x)
    (hdiff : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ μ.1 x) (f : Plane →L[ℝ] ℝ) (hf : IsSupporting μ f)
    (hf2 : 0 < f (!₂[0, 1])) :
    ∃ (a b : ℝ) (φ : ℝ → Plane →L[ℝ] ℝ) (U : Set Plane), a < f (!₂[1, 0]) ∧ f (!₂[1, 0]) < b ∧
      φ (f (!₂[1, 0])) = f ∧ ContinuousOn φ (Icc a b) ∧
      (∀ s ∈ Icc a b, IsSupporting μ (φ s) ∧ φ s (!₂[1, 0]) = s ∧ 0 < φ s (!₂[0, 1]) ∧
        contactArc μ (φ s) ⊆ U) ∧
      IsCompact U ∧ (∀ u ∈ U, ‖u‖ = 1 ∧ 0 < u 1) ∧
      (∀ u ∈ U, ∀ g : Plane →L[ℝ] ℝ, HasFDerivAt (⇑μ.1) g u → contactArc μ g ⊆ U) := by
  obtain ⟨a, b, φ, ha, hb, hφf, hφcont, hφ⟩ :=
    SupportingFamilyAux.exists_coefficient_family μ hswap hrefl hdiff f hf hf2
  let K : Set (Plane →L[ℝ] ℝ) := φ '' Icc a b
  let U : Set Plane := {u | ∃ g ∈ K, u ∈ contactArc μ g}
  have hsub (s : ℝ) (hs : s ∈ Icc a b) : contactArc μ (φ s) ⊆ U := by
    intro u hu
    exact ⟨φ s, mem_image_of_mem φ hs, hu⟩
  refine ⟨a, b, φ, U, ha, hb, hφf, hφcont, ?_, ?_, ?_, ?_⟩
  · intro s hs
    exact ⟨(hφ s hs).1, (hφ s hs).2.1, (hφ s hs).2.2, hsub s hs⟩
  · exact SupportingFamilyAux.isCompact_contact_union μ K (isCompact_Icc.image_of_continuousOn hφcont)
  · rintro u ⟨g, ⟨s, hs, rfl⟩, hu⟩
    exact ⟨hu.1, (contactArc_pos_and_lt_of_firstCoeff_lt μ hswap hrefl hdiff
      (φ s) (φ s) (hφ s hs).1 (hφ s hs).1 (hφ s hs).2.2 (hφ s hs).2.2).1 u hu⟩
  · rintro u ⟨_, ⟨s, hs, rfl⟩, hu⟩ g hg
    have hu0 : u ≠ 0 := by
      intro h
      have hh := hu.1
      rw [h, norm_zero] at hh
      exact zero_ne_one hh
    have hsupport : Convex.IsSupportAt μ.1 (φ s) u :=
      Convex.isSupportAt_of_mem_contactArc (μ := μ.1) (hφ s hs).1 hu
    have heq : φ s = g := (hsupport.eq_fderiv μ.2 (hdiff u hu0)).trans hg.fderiv
    rw [← heq]
    exact hsub s hs

end AhlbergHoffman.Ordinary
