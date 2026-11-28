/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.SkeletonBracketAuxGap

/-!
# Skeleton points accumulate at extreme slopes outside the skeleton (helpers for `exists_bracket_in_skeleton`)

Fix a supporting functional `c` and measure angles with `slopeAngle c`. A skeleton `Q` dense in
the extreme slopes, containing the endpoints of nontrivial supporting segments, accumulates at
every extreme slope `r ∉ Q` from both sides. Also, a small change of angle keeps the value at a
vector below a given level.
-/

public section

open Set Filter Topology

namespace AhlbergHoffman.A2.Prescribed

open AhlbergHoffman.A2.PartA

/-- Density of the skeleton in an angle interval around an extreme slope. -/
theorem skelBr_exists_mem_between (μ : PlaneNorm) (Q : Set (Plane →L[ℝ] ℝ))
    (hdense : extremeSlopes μ ⊆ closure Q) {c : Plane →L[ℝ] ℝ} (hc : IsSupporting μ c)
    {x : Plane →L[ℝ] ℝ} (hx : x ∈ extremeSlopes μ) {u w : ℝ} (hw : w ≤ 2 * Real.pi)
    (h₁ : u < slopeAngle c x) (h₂ : slopeAngle c x < w) :
    ∃ y ∈ Q, u < slopeAngle c y ∧ slopeAngle c y < w := by
  have hxS : IsSupporting μ x := isSupporting_of_mem_extremeSlopes μ x hx
  have hxc : x ≠ c := by
    rintro rfl
    have := (slopeAngle_eq_two_pi_iff hc hc).2 rfl
    linarith
  have hcont := continuousAt_slopeAngle hc hxS hxc
  have hU : slopeAngle c ⁻¹' Ioo u w ∈ 𝓝 x := hcont.preimage_mem_nhds (Ioo_mem_nhds h₁ h₂)
  obtain ⟨y, hyU, hyQ⟩ := mem_closure_iff_nhds.1 (hdense hx) _ hU
  exact ⟨y, hyQ, hyU.1, hyU.2⟩

/-- An extreme slope outside the skeleton is approached by skeleton points from above. -/
theorem skelBr_exists_mem_above (μ : PlaneNorm) (Q : Set (Plane →L[ℝ] ℝ))
    (hdense : extremeSlopes μ ⊆ closure Q)
    (hend : ∀ p : Plane, μ.1 p = 1 → (supportSet μ p).Nontrivial →
      (supportSet μ p).extremePoints ℝ ⊆ Q)
    {c : Plane →L[ℝ] ℝ} (hc : IsSupporting μ c) {r : Plane →L[ℝ] ℝ}
    (hr : r ∈ extremeSlopes μ) (hrQ : r ∉ Q) {w : ℝ} (h₁ : slopeAngle c r < w)
    (h₂ : w ≤ 2 * Real.pi) : ∃ y ∈ Q, slopeAngle c r < slopeAngle c y ∧ slopeAngle c y < w := by
  by_contra hno
  push Not at hno
  have hrS : IsSupporting μ r := isSupporting_of_mem_extremeSlopes μ r hr
  obtain ⟨b, hbS, hbt⟩ := skelBr_exists_slopeAngle_eq μ c
    (t := w) ⟨lt_trans (slopeAngle_mem (q := c) hrS).1 h₁, h₂⟩
  have hfree : ∀ x ∈ extremeSlopes μ,
      ¬ (slopeAngle c r < slopeAngle c x ∧ slopeAngle c x < slopeAngle c b) := by
    rintro x hx ⟨h1, h2⟩
    rw [hbt] at h2
    obtain ⟨y, hyQ, hy1, hy2⟩ := skelBr_exists_mem_between μ Q hdense hc hx h₂ h1 h2
    exact absurd hy2 (not_lt.2 (hno y hyQ hy1))
  exact hrQ ((skelBr_gap_ends_mem_skeleton μ Q hend c hrS hbS (by rw [hbt]; exact h₁)
    hfree).1 hr)

/-- An extreme slope outside the skeleton is approached by skeleton points from below. -/
theorem skelBr_exists_mem_below (μ : PlaneNorm) (Q : Set (Plane →L[ℝ] ℝ))
    (hdense : extremeSlopes μ ⊆ closure Q)
    (hend : ∀ p : Plane, μ.1 p = 1 → (supportSet μ p).Nontrivial →
      (supportSet μ p).extremePoints ℝ ⊆ Q)
    {c : Plane →L[ℝ] ℝ} (hc : IsSupporting μ c) {r : Plane →L[ℝ] ℝ}
    (hr : r ∈ extremeSlopes μ) (hrQ : r ∉ Q) {t : ℝ} (h₀ : 0 < t)
    (h₁ : t < slopeAngle c r) :
    ∃ y ∈ Q, t < slopeAngle c y ∧ slopeAngle c y < slopeAngle c r := by
  by_contra hno
  push Not at hno
  have hrS : IsSupporting μ r := isSupporting_of_mem_extremeSlopes μ r hr
  have hr2 : slopeAngle c r ≤ 2 * Real.pi := (slopeAngle_mem (q := c) hrS).2
  obtain ⟨a, haS, hat⟩ := skelBr_exists_slopeAngle_eq μ c
    (t := t) ⟨h₀, (h₁.trans_le hr2).le⟩
  have hfree : ∀ x ∈ extremeSlopes μ,
      ¬ (slopeAngle c a < slopeAngle c x ∧ slopeAngle c x < slopeAngle c r) := by
    rintro x hx ⟨h1, h2⟩
    rw [hat] at h1
    obtain ⟨y, hyQ, hy1, hy2⟩ := skelBr_exists_mem_between μ Q hdense hc hx hr2 h1 h2
    exact absurd hy2 (not_lt.2 (hno y hyQ hy1))
  exact hrQ ((skelBr_gap_ends_mem_skeleton μ Q hend c haS hrS (by rw [hat]; exact h₁)
    hfree).2 hr)

/-- Supporting functionals of nearby angle stay below the level `s` at the vector `v`. -/
theorem skelBr_exists_angle_nhds (μ : PlaneNorm) (c : Plane →L[ℝ] ℝ) {r : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) (v : Plane) {s : ℝ} (hrs : r v < s) :
    ∃ δ > 0, ∀ x : Plane →L[ℝ] ℝ, IsSupporting μ x →
      |slopeAngle c x - slopeAngle c r| < δ → x v < s := by
  have hε : 0 < (s - r v) / (‖v‖ + 1) := div_pos (sub_pos.2 hrs) (by positivity)
  obtain ⟨δ, hδ, hmod⟩ := skelBr_norm_sub_lt_of_angle_close μ (c := c) hε
  refine ⟨δ, hδ, fun x hx hxr => ?_⟩
  have hn : ‖x - r‖ < (s - r v) / (‖v‖ + 1) := hmod x r hx hr hxr
  have h1 : x v - r v ≤ ‖x - r‖ * ‖v‖ := by
    have := (x - r).le_opNorm v
    have h2 : (x - r) v ≤ ‖(x - r) v‖ := le_abs_self _
    simpa [Real.norm_eq_abs] using h2.trans this
  have h3 : ‖x - r‖ * ‖v‖ ≤ (s - r v) / (‖v‖ + 1) * ‖v‖ :=
    mul_le_mul_of_nonneg_right hn.le (norm_nonneg v)
  have h4 : (s - r v) / (‖v‖ + 1) * ‖v‖ < s - r v := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [sub_pos.2 hrs, norm_nonneg v]
  linarith

end AhlbergHoffman.A2.Prescribed
