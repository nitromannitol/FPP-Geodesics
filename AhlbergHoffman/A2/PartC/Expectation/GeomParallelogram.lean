/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Expectation.GeomQuarter

/-! # An antipodal contact pair forces a parallelogram norm -/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartC

theorem expectationGeomPar_abs_le {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) (x : Plane) : |r x| ≤ μ.1 x := by
  have h1 := expectationGeom_le_of_supporting hr x
  have h2 := expectationGeom_le_of_supporting hr (-x)
  rw [map_neg, map_neg_eq_map] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

theorem expectationGeomPar_cone {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) {p q : Plane} (hp : μ.1 p = r p) (hq : μ.1 q = r q)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) : μ.1 (α • p + β • q) = r (α • p + β • q) := by
  apply le_antisymm _ (expectationGeom_le_of_supporting hr _)
  calc μ.1 (α • p + β • q) ≤ μ.1 (α • p) + μ.1 (β • q) := map_add_le_add μ.1 _ _
    _ = α * r p + β * r q := by
        rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg hα, abs_of_nonneg hβ, hp, hq]
    _ = r (α • p + β • q) := by simp only [map_add, map_smul, smul_eq_mul]

theorem expectationGeomPar_orth (a b c d : ℝ) (h1 : a*a+b*b=1) (h2 : c*c+d*d=1)
    (h3 : a*c+b*d=0) : a*a+c*c=1 ∧ a*b+c*d=0 := by
  have e1 : a*a+c*c=1 := by
    have h : a*c = -(b*d) := by linarith
    have h' : (a*c)^2 = (b*d)^2 := by rw [h]; ring
    nlinarith
  refine ⟨e1, ?_⟩
  have : (a*b+c*d)*(a*b+c*d) = 0 := by nlinarith [sq_nonneg (a*d-b*c)]
  nlinarith

theorem expectationGeomPar_decomp {u w : Plane} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (h : u 0 * w 0 + u 1 * w 1 = 0) (x : Plane) :
    x = (x 0 * u 0 + x 1 * u 1) • u + (x 0 * w 0 + x 1 * w 1) • w := by
  have h1 := expectationGeom_norm_sq u hu
  have h2 := expectationGeom_norm_sq w hw
  obtain ⟨e1, e2⟩ := expectationGeomPar_orth _ _ _ _ h1 h2 h
  have e3 : u 1 * u 1 + w 1 * w 1 = 1 := by nlinarith
  ext i; fin_cases i
  · simp; linear_combination (-(x 0)) * e1 - (x 1) * e2
  · simp; linear_combination (-(x 0)) * e2 - (x 1) * e3

theorem expectationGeom_parallelogram_of_antipodal_of_quarter {μ : PlaneNorm}
    (hquarter : ∀ {s : Plane →L[ℝ] ℝ}, IsSupporting μ s → ∀ {u v : Plane},
      u ∈ contactArc μ s → v ∈ contactArc μ s → 0 ≤ u 0 * v 0 + u 1 * v 1)
    {a r : Plane →L[ℝ] ℝ}
    (ha : IsSupporting μ a) (hr : IsSupporting μ r)
    (hmeet : (contactArc μ a ∩ contactArc μ r).Nonempty)
    {u v : Plane} (hu : u ∈ contactArc μ a) (hv : v ∈ contactArc μ r) (huv : v = -u) :
    ∀ x : Plane, μ.1 x = max |a x| |r x| := by
  obtain ⟨w, hwa, hwr⟩ := hmeet
  subst huv
  have hq1 := hquarter ha hu hwa
  have hq2 := hquarter hr hwr hv
  simp only [PiLp.neg_apply] at hq2
  have horth : u 0 * w 0 + u 1 * w 1 = 0 := by nlinarith
  have hdec := expectationGeomPar_decomp hu.1 hwa.1 horth
  have hua : μ.1 u = a u := hu.2
  have hwa' : μ.1 w = a w := hwa.2
  have hvr : μ.1 (-u) = r (-u) := hv.2
  have hwr' : μ.1 w = r w := hwr.2
  have hmu : μ.1 (-u) = μ.1 u := map_neg_eq_map _ _
  intro x
  set α := x 0 * u 0 + x 1 * u 1
  set β := x 0 * w 0 + x 1 * w 1
  have hx := hdec x
  have hμ0 : 0 ≤ μ.1 x := apply_nonneg μ.1 x
  have hnx : μ.1 (-x) = μ.1 x := map_neg_eq_map _ _
  have hnu : -x = (-α) • u + (-β) • w := by
    rw [neg_smul, neg_smul, ← neg_add, ← hx]
  have key : μ.1 x = |a x| ∨ μ.1 x = |r x| := by
    rcases le_total 0 α with hα | hα <;> rcases le_total 0 β with hβ | hβ
    · left
      have h := expectationGeomPar_cone ha hua hwa' hα hβ
      rw [← hx] at h
      rw [h, abs_of_nonneg (h ▸ hμ0)]
    · right
      have h := expectationGeomPar_cone hr (p := -u) (q := w) hvr hwr' hα (neg_nonneg.mpr hβ)
      have e : -x = α • (-u) + (-β) • w := by
        have h0 : -x = -(α • u + β • w) := by rw [← hx]
        rw [h0]; simp only [smul_neg, neg_smul, neg_add]
      rw [← e, hnx, r.map_neg] at h
      rw [abs_of_nonpos (by linarith)]
      linarith
    · right
      have h := expectationGeomPar_cone hr (p := -u) (q := w) hvr hwr' (neg_nonneg.mpr hα) hβ
      have e : x = (-α) • (-u) + β • w := by
        rw [smul_neg, neg_smul, neg_neg]; exact hx
      rw [← e] at h
      rw [h, abs_of_nonneg (h ▸ hμ0)]
    · left
      have h := expectationGeomPar_cone ha hua hwa' (neg_nonneg.mpr hα) (neg_nonneg.mpr hβ)
      rw [← hnu, hnx, a.map_neg] at h
      rw [abs_of_nonpos (by linarith)]
      exact h
  have h1 := expectationGeomPar_abs_le ha x
  have h2 := expectationGeomPar_abs_le hr x
  rcases key with k | k
  · rw [k]; exact (max_eq_left (by linarith)).symm
  · rw [k]; exact (max_eq_right (by linarith)).symm

end AhlbergHoffman.A2.PartC
