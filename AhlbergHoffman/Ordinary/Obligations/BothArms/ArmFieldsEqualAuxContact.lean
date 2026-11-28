/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.PlaneNorm
public import AhlbergHoffman.Infra.Convex.Smooth

/-!
# Lines of the same positive slope have the same forward arm field: contacts and coefficient sets

Source: Part I, Section 11.

Elementary facts used to feed the confinement, calibrated-ray and list theorems with the countable arc data:

* `isCompact_contactArc`: the contact set of any form is compact;
* `hasFDerivAt_of_mem_contactArc`: at a contact point of a supporting form, a norm differentiable away from the
  origin has that form as its derivative;
* `contactArc_subset_neg`: the derivative-contact closure of a compact set `U` passes to `{u | -u ∈ U}` by evenness
  of the norm (the lower sets of the reflected confinement);
* `coeffSet`: the rational coefficients of an arc, with its countability and density.
-/

public section

open Set Topology

namespace AhlbergHoffman.Ordinary.ArmFieldsEqualAux

/-- The contact arc of any form is compact. -/
theorem isCompact_contactArc (μ : PlaneNorm) (f : Plane →L[ℝ] ℝ) : IsCompact (contactArc μ f) := by
  refine (isCompact_sphere (0 : Plane) 1).of_isClosed_subset ?_ fun x hx => by simpa using hx.1
  exact (isClosed_eq continuous_norm continuous_const).inter
    (isClosed_eq (Convex.continuous_seminorm μ.1) f.continuous)

/-- At a contact point of a supporting form, the norm (differentiable away from the origin) has that form as its
derivative. -/
theorem hasFDerivAt_of_mem_contactArc (μ : PlaneNorm) (hdiff : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ μ.1 x)
    {f : Plane →L[ℝ] ℝ} (hf : IsSupporting μ f) {u : Plane} (hu : u ∈ contactArc μ f) :
    HasFDerivAt (⇑μ.1) f u := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simpa using hu.1
  have hd := hdiff u hu0
  have hsupp : Convex.IsSupportAt μ.1 f u := Convex.isSupportAt_of_mem_contactArc hf hu
  rw [Convex.IsSupportAt.eq_fderiv μ.2 hsupp hd]
  exact hd.hasFDerivAt

/-- The derivative of the (even) norm at `-u` is the negative of its derivative at `u`. -/
theorem hasFDerivAt_neg_of_hasFDerivAt (μ : PlaneNorm) {f : Plane →L[ℝ] ℝ} {u : Plane}
    (h : HasFDerivAt (⇑μ.1) f u) : HasFDerivAt (⇑μ.1) (-f) (-u) := by
  have h' : HasFDerivAt (⇑μ.1) f (-(-u)) := by rwa [neg_neg]
  have hc := h'.comp (-u) (hasFDerivAt_id (-u)).neg
  rw [Function.comp_def] at hc
  have hfun : (fun x : Plane => μ.1 (-x)) = ⇑μ.1 := by
    funext x
    simp
  rw [hfun] at hc
  convert hc using 1
  ext x
  simp

/-- **The derivative-contact closure passes to the reflected set.** If `U` contains the contact of the derivative
of `μ` at each of its points, so does `{u | -u ∈ U}`, since `μ` is even. -/
theorem contactArc_subset_neg (μ : PlaneNorm) {U : Set Plane}
    (hU : ∀ u ∈ U, ∀ f : Plane →L[ℝ] ℝ, HasFDerivAt (⇑μ.1) f u → contactArc μ f ⊆ U) :
    ∀ u ∈ {u : Plane | -u ∈ U}, ∀ f : Plane →L[ℝ] ℝ, HasFDerivAt (⇑μ.1) f u →
      contactArc μ f ⊆ {u : Plane | -u ∈ U} := by
  intro u hu f hf v hv
  have hsub := hU (-u) hu (-f) (hasFDerivAt_neg_of_hasFDerivAt μ hf)
  refine hsub ⟨by simpa using hv.1, ?_⟩
  simpa using hv.2

/-- The set of rationals of the closed interval `[lo, hi]`, as a set of real coefficients. -/
def coeffSet (lo hi : ℝ) : Set ℝ := Set.range ((↑) : ℚ → ℝ) ∩ Icc lo hi

/-- The rational coefficients of an interval form a countable set. -/
theorem coeffSet_countable (lo hi : ℝ) : (coeffSet lo hi).Countable :=
  (Set.countable_range _).mono inter_subset_left

/-- The rational coefficients lie in the interval. -/
theorem coeffSet_subset (lo hi : ℝ) : coeffSet lo hi ⊆ Icc lo hi :=
  inter_subset_right

/-- Every interior point of the interval is a limit from below of rational coefficients. -/
theorem coeffSet_dense (lo hi : ℝ) :
    ∀ r ∈ Ioo lo hi, ∀ η : ℝ, 0 < η → ∃ s ∈ coeffSet lo hi, r - η < s ∧ s < r := by
  intro r hr η hη
  have hlt : max (r - η) lo < r := max_lt (by linarith) hr.1
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
  exact ⟨q, ⟨⟨q, rfl⟩, ((le_max_right _ _).trans_lt hq1).le, hq2.le.trans hr.2.le⟩,
    (le_max_left _ _).trans_lt hq1, hq2⟩

end AhlbergHoffman.Ordinary.ArmFieldsEqualAux
