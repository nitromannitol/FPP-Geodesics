/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.SkeletonBracketAuxAngle
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.ExtremeSupporting
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.FaceExtreme
public import AhlbergHoffman.A2.PartA.GapCornerAuxMain
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Surface.IsGap

/-!
# Endpoints of free angle intervals lie in the skeleton (helpers for `exists_bracket_in_skeleton`)

If no extreme slope has angle strictly between two supporting functionals `a, b`, then the
supporting functionals between them fill the relative interior of one nontrivial `I_p`, and both
`a` and `b` lie in `I_p`. An extreme slope among them is then an endpoint of `I_p`, so it belongs
to every skeleton containing the endpoints of nontrivial supporting segments.
-/

public section

open Set Filter Topology

namespace AhlbergHoffman.A2.Prescribed

open AhlbergHoffman.A2.PartA

/-- A closed set containing the supporting functionals with angle in `(u, w)` contains those at
the angles `u` and `w`. -/
theorem skelBr_mem_of_angle_endpoint (μ : PlaneNorm) (c : Plane →L[ℝ] ℝ)
    {C : Set (Plane →L[ℝ] ℝ)} (hC : IsClosed C) {u w : ℝ} (hu : 0 ≤ u) (huw : u < w)
    (hw : w ≤ 2 * Real.pi)
    (hCarc : ∀ x, IsSupporting μ x → u < slopeAngle c x → slopeAngle c x < w → x ∈ C)
    {e : Plane →L[ℝ] ℝ} (he : IsSupporting μ e)
    (heu : slopeAngle c e = u ∨ slopeAngle c e = w) : e ∈ C := by
  rw [← hC.closure_eq]
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hmod⟩ := skelBr_norm_sub_lt_of_angle_close μ (c := c) hε
  set d : ℝ := min δ (w - u) / 2 with hd
  have hdpos : 0 < d := by
    have : 0 < min δ (w - u) := lt_min hδ (sub_pos.2 huw)
    positivity
  have hdδ : d < δ := by
    have : min δ (w - u) ≤ δ := min_le_left _ _
    linarith
  have hdw : d < w - u := by
    have : min δ (w - u) ≤ w - u := min_le_right _ _
    linarith
  rcases heu with h | h
  · obtain ⟨x, hx, hxt⟩ := skelBr_exists_slopeAngle_eq μ c
      (t := u + d) ⟨by linarith, by linarith⟩
    refine ⟨x, hCarc x hx (by linarith) (by linarith), ?_⟩
    rw [dist_eq_norm]
    refine hmod e x he hx ?_
    rw [h, hxt, abs_lt]
    constructor <;> linarith
  · obtain ⟨x, hx, hxt⟩ := skelBr_exists_slopeAngle_eq μ c
      (t := w - d) ⟨by linarith, by linarith⟩
    refine ⟨x, hCarc x hx (by linarith) (by linarith), ?_⟩
    rw [dist_eq_norm]
    refine hmod e x he hx ?_
    rw [h, hxt, abs_lt]
    constructor <;> linarith

/-- An extreme slope lying in a nontrivial supporting segment belongs to the skeleton. -/
theorem skelBr_mem_of_mem_supportSet (μ : PlaneNorm) (Q : Set (Plane →L[ℝ] ℝ))
    (hend : ∀ p : Plane, μ.1 p = 1 → (supportSet μ p).Nontrivial →
      (supportSet μ p).extremePoints ℝ ⊆ Q)
    {p : Plane} (hp : μ.1 p = 1) (hnt : (supportSet μ p).Nontrivial)
    {e : Plane →L[ℝ] ℝ} (heE : e ∈ extremeSlopes μ) (hep : e ∈ supportSet μ p) : e ∈ Q := by
  have hsub : supportSet μ p ⊆ dualBall μ := fun r hr x =>
    AhlbergHoffman.Convex.IsSupporting.le μ.2 hr.1 x
  exact hend p hp hnt (inter_extremePoints_subset_extremePoints_of_subset hsub ⟨hep, heE⟩)

/-- If no extreme slope has angle strictly between those of `a` and `b`, then `a` and `b` lie in
one nontrivial supporting segment. -/
theorem skelBr_gap_ends_mem_supportSet (μ : PlaneNorm) (c : Plane →L[ℝ] ℝ)
    {a b : Plane →L[ℝ] ℝ} (ha : IsSupporting μ a) (hb : IsSupporting μ b)
    (hab : slopeAngle c a < slopeAngle c b)
    (hfree : ∀ x ∈ extremeSlopes μ,
      ¬ (slopeAngle c a < slopeAngle c x ∧ slopeAngle c x < slopeAngle c b)) :
    ∃ p : Plane, μ.1 p = 1 ∧ (supportSet μ p).Nontrivial ∧ a ∈ supportSet μ p ∧
      b ∈ supportSet μ p := by
  set D : Set (Plane →L[ℝ] ℝ) := insert a (insert b (extremeSlopes μ)) with hD
  have hDS : ∀ r ∈ D, IsSupporting μ r := by
    intro r hr
    rcases hr with rfl | rfl | hr
    · exact ha
    · exact hb
    · exact isSupporting_of_mem_extremeSlopes μ r hr
  have hext : ∀ q : Plane, μ.1 q = 1 → (supportSet μ q).extremePoints ℝ ⊆ D := fun q hq =>
    (extremePoints_supportSet_subset μ q hq).trans
      ((subset_insert b _).trans (subset_insert a _))
  have hne : a ≠ b := fun h => by rw [h] at hab; exact lt_irrefl _ hab
  have hgap : IsGap D a b := by
    refine ⟨mem_insert _ _, mem_insert_of_mem _ (mem_insert _ _), hne, ?_⟩
    intro r hr hccw
    rcases hr with rfl | rfl | hr
    · exact (slopeCCW_pairwise_ne hccw).1 rfl
    · exact (slopeCCW_pairwise_ne hccw).2.1 rfl
    · exact hfree r hr (skelBr_lt_of_slopeCCW ha (isSupporting_of_mem_extremeSlopes μ r hr)
        hb hab hccw)
  obtain ⟨p, hp, hnt, hint⟩ := exists_corner_of_isGap_aux μ D hDS hext hgap
  refine ⟨p, hp, hnt, ?_⟩
  have hC : IsClosed (supportSet μ p) := (isCompact_supportSet μ p).isClosed
  have hCarc : ∀ x, IsSupporting μ x → slopeAngle c a < slopeAngle c x →
      slopeAngle c x < slopeAngle c b → x ∈ supportSet μ p := fun x hx h₁ h₂ =>
    (hint x hx (skelBr_slopeCCW_of_lt ha hx hb h₁ h₂)).1
  have hbw : slopeAngle c b ≤ 2 * Real.pi := (slopeAngle_mem (q := c) hb).2
  have hau : 0 ≤ slopeAngle c a := (slopeAngle_mem (q := c) ha).1.le
  exact ⟨skelBr_mem_of_angle_endpoint μ c hC hau hab hbw hCarc ha (Or.inl rfl),
    skelBr_mem_of_angle_endpoint μ c hC hau hab hbw hCarc hb (Or.inr rfl)⟩

/-- If no extreme slope has angle strictly between those of `a` and `b`, an extreme slope among
`a, b` belongs to a skeleton containing the endpoints of nontrivial supporting segments. -/
theorem skelBr_gap_ends_mem_skeleton (μ : PlaneNorm) (Q : Set (Plane →L[ℝ] ℝ))
    (hend : ∀ p : Plane, μ.1 p = 1 → (supportSet μ p).Nontrivial →
      (supportSet μ p).extremePoints ℝ ⊆ Q)
    (c : Plane →L[ℝ] ℝ) {a b : Plane →L[ℝ] ℝ} (ha : IsSupporting μ a) (hb : IsSupporting μ b)
    (hab : slopeAngle c a < slopeAngle c b)
    (hfree : ∀ x ∈ extremeSlopes μ,
      ¬ (slopeAngle c a < slopeAngle c x ∧ slopeAngle c x < slopeAngle c b)) :
    (a ∈ extremeSlopes μ → a ∈ Q) ∧ (b ∈ extremeSlopes μ → b ∈ Q) := by
  obtain ⟨p, hp, hnt, hap, hbp⟩ := skelBr_gap_ends_mem_supportSet μ c ha hb hab hfree
  exact ⟨fun h => skelBr_mem_of_mem_supportSet μ Q hend hp hnt h hap,
    fun h => skelBr_mem_of_mem_supportSet μ Q hend hp hnt h hbp⟩

end AhlbergHoffman.A2.Prescribed
