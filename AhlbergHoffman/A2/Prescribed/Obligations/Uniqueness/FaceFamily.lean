/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.ExtremeSupporting
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.SmoothOrCorner
public import AhlbergHoffman.A2.Prescribed.Obligations.Uniqueness.FaceFamilyAux

/-!
# Smooth cover of a contact arc
Part III, Section 4.2 (distinguished v_r in the open angular interior of each nontrivial contact S_r; interior points of a straight side have its unique supporting form), Part III, Section 5.2 (countably many compact sets exhausting the open interior, adding each smooth endpoint; smooth directions in the interior tending to a nonsmooth endpoint).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Smooth cover of a contact arc** (Part III, Sections 4.2 and 5.2). For an extreme slope `r`, either the
contact arc `S_r` is a single corner direction, or there are a smooth direction `v ∈ S_r` and countably many compact sets
`K j ∋ v` of smooth directions with the common unique supporting form `r` which cover all smooth directions of `S_r`, and every
nonsmooth direction of `S_r` is a limit of smooth directions with supporting form `r`. -/
theorem exists_smooth_cover_of_contact (μ : PlaneNorm) (r : Plane →L[ℝ] ℝ)
    (hr : r ∈ extremeSlopes μ) :
    (∃ u₀ : Plane, contactArc μ r = {u₀} ∧ IsCornerDirection μ u₀) ∨
    ∃ (v : Plane) (K : ℕ → Set Plane), v ∈ contactArc μ r ∧ IsSmoothDirection μ v ∧
      (∀ j, IsCompact (K j) ∧ v ∈ K j ∧ ∀ u ∈ K j, IsSmoothDirection μ u ∧
        supportSet μ ((μ.1 u)⁻¹ • u) = {r}) ∧
      (∀ u ∈ contactArc μ r, IsSmoothDirection μ u → ∃ j, u ∈ K j) ∧
      ∀ u ∈ contactArc μ r, ¬ IsSmoothDirection μ u → ∃ w : ℕ → Plane,
        (∀ n, IsSmoothDirection μ (w n) ∧ supportSet μ ((μ.1 (w n))⁻¹ • w n) = {r}) ∧
        Tendsto w atTop (𝓝 u) := by
  have hsup : IsSupporting μ r := isSupporting_of_mem_extremeSlopes μ r hr
  obtain ⟨u₁, hu₁⟩ := AhlbergHoffman.Convex.IsSupporting.contactArc_nonempty hsup
  by_cases hnt : (contactArc μ r).Nontrivial
  · right
    obtain ⟨w, hw, -⟩ := faceFamily_exists_smooth_seq hsup hnt hu₁
    exact faceFamily_cover hsup (hw 0).1 (hw 0).2.1 fun u hu _ => by
      obtain ⟨w', hw', hl⟩ := faceFamily_exists_smooth_seq hsup hnt hu
      exact ⟨w', fun n => (hw' n).2, hl⟩
  · have hS : contactArc μ r = {u₁} :=
      (Set.not_nontrivial_iff.1 hnt).eq_singleton_of_mem hu₁
    rcases isSmoothDirection_or_isCornerDirection μ u₁ hu₁.1 with hs | hc
    · right
      refine faceFamily_cover hsup hu₁ hs fun u hu hns => absurd ?_ hns
      rw [hS, mem_singleton_iff] at hu
      rw [hu]
      exact hs
    · exact Or.inl ⟨u₁, hS, hc⟩

end AhlbergHoffman.A2.Prescribed
