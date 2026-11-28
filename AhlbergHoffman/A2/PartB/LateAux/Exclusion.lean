/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Shape.Roots
public import AhlbergHoffman.R418.Rayb.Busemann

/-!
# Excluding annulus points from rays visiting a target region

The metric step in the diamond case of the late-witness lemma: a distance between two ray vertices
cannot exceed both distances from the root. Uniform positive norm gaps
therefore exclude simultaneous visits, by the moving-root shape theorem.
All endpoint and ray quantifiers stay inside the same almost-sure event.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartB.Late

/-- Between two points of a ray, distance is at most the larger distance from its root. -/
theorem passageTime_between_ray_vertices_le_max {ω : Config}
    {g : ℕ → ℤ × ℤ} {x : ℤ × ℤ} (hg : g ∈ rays ω x) (i j : ℕ) :
    (passageTime ω (g i) (g j) : ℝ) ≤
      max (passageTime ω x (g i) : ℝ) (passageTime ω x (g j) : ℝ) := by
  obtain ⟨B, hB⟩ := R418.exists_isBusemann ω hg.2
  have h0i := R418.isBusemann_calibration hB hg.2 (Nat.zero_le i)
  have h0j := R418.isBusemann_calibration hB hg.2 (Nat.zero_le j)
  rcases le_total i j with hij | hji
  · have hij' := R418.isBusemann_calibration hB hg.2 hij
    have hadd := R418.isBusemann_add hB (g 0) (g i) (g j)
    rw [h0i, h0j, hij', hg.1] at hadd
    have hnonneg : (0 : ℝ) ≤ passageTime ω x (g i) := NNReal.coe_nonneg _
    have hle : (passageTime ω (g i) (g j) : ℝ) ≤ passageTime ω x (g j) := by
      linarith only [hadd, hnonneg]
    exact hle.trans (le_max_right _ _)
  · have hji' := R418.isBusemann_calibration hB hg.2 hji
    have hadd := R418.isBusemann_add hB (g 0) (g j) (g i)
    rw [h0i, h0j, hji', hg.1] at hadd
    rw [Shape.passageTime_symm ω (g i) (g j)]
    have hnonneg : (0 : ℝ) ≤ passageTime ω x (g j) := NNReal.coe_nonneg _
    have hle : (passageTime ω (g j) (g i) : ℝ) ≤ passageTime ω x (g i) := by
      linarith only [hadd, hnonneg]
    exact hle.trans (le_max_left _ _)

/-- A strict passage-time gap rules out visits in either possible order. -/
theorem not_both_mem_ray_of_passageTime_gap {ω : Config}
    {g : ℕ → ℤ × ℤ} {x : ℤ × ℤ} (hg : g ∈ rays ω x) {z y : ℤ × ℤ}
    (hgap : max (passageTime ω x z : ℝ) (passageTime ω x y : ℝ) <
      (passageTime ω z y : ℝ)) : ¬ (z ∈ range g ∧ y ∈ range g) := by
  rintro ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
  exact (not_lt_of_ge (passageTime_between_ray_vertices_le_max hg i j)) hgap

/-- Three metric approximation errors smaller than half each norm gap preserve strictness. -/
theorem passageTime_gap_of_shape_errors {ω : Config} {z y : ℤ × ℤ}
    {e nz ny nzy : ℝ}
    (hz : |(passageTime ω 0 z : ℝ) - nz| ≤ e)
    (hy : |(passageTime ω 0 y : ℝ) - ny| ≤ e)
    (hzy : |(passageTime ω z y : ℝ) - nzy| ≤ e)
    (hnz : nz + 2 * e < nzy) (hny : ny + 2 * e < nzy) :
    max (passageTime ω 0 z : ℝ) (passageTime ω 0 y : ℝ) <
      (passageTime ω z y : ℝ) := by
  have hz' := (abs_le.mp hz).2
  have hy' := (abs_le.mp hy).2
  have hzy' := (abs_le.mp hzy).1
  exact max_lt (by linarith only [hz', hzy', hnz])
    (by linarith only [hy', hzy', hny])

/-- Uniform positive norm gaps exclude an entire region from every ray hitting the target region. -/
theorem ae_ray_avoids_of_uniform_norm_gaps {P : Measure Config} [IsProbabilityMeasure P]
    (hP : IsTranslationErgodic P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ)
    (Z A : ℕ → Set (ℤ × ℤ)) {R κ : ℝ} (hR : 0 ≤ R) (hκ : 0 < κ)
    (hbox : ∀ n, ∀ w ∈ Z n ∪ A n,
      |(w.1 : ℝ)| ≤ R * n ∧ |(w.2 : ℝ)| ≤ R * n)
    (hgapZ : ∀ n, ∀ z ∈ Z n, ∀ y ∈ A n,
      κ * n ≤ μ.1 (toPlane (y - z)) - μ.1 (toPlane z))
    (hgapA : ∀ n, ∀ z ∈ Z n, ∀ y ∈ A n,
      κ * n ≤ μ.1 (toPlane (y - z)) - μ.1 (toPlane y)) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ g ∈ rays ω 0,
      (range g ∩ Z n).Nonempty → Disjoint (range g) (A n) := by
  filter_upwards [ae_remote_roots_of_isShapeNorm hP hμ,
    ae_forall_root_tendsto_of_isShapeNorm hP.1 hμ] with ω hfar hroot
  have he : 0 < κ / 4 := by positivity
  filter_upwards [moving_roots_of_remote_roots ω (fun z => μ.1 (toPlane z))
    hfar hroot R (κ / 4) he, eventually_gt_atTop 0] with n hn hnpos g hg hhit
  obtain ⟨z, ⟨i, hi⟩, hz⟩ := hhit
  refine disjoint_left.mpr ?_
  rintro y ⟨j, hj⟩ hy
  have hzero : |((0 : ℤ × ℤ).1 : ℝ)| ≤ R * n ∧
      |((0 : ℤ × ℤ).2 : ℝ)| ≤ R * n := by
    simpa only [Prod.fst_zero, Prod.snd_zero, Int.cast_zero, abs_zero] using
      And.intro (mul_nonneg hR (Nat.cast_nonneg n)) (mul_nonneg hR (Nat.cast_nonneg n))
  have hzb := hbox n z (Or.inl hz)
  have hyb := hbox n y (Or.inr hy)
  have hz' := hn 0 z hzero hzb
  have hy' := hn 0 y hzero hyb
  have hzy' := hn z y hzb hyb
  simp only [sub_zero] at hz' hy'
  have hκn : 0 < κ * (n : ℝ) := mul_pos hκ (Nat.cast_pos.mpr hnpos)
  have hNz : μ.1 (toPlane z) + 2 * (κ / 4 * n) < μ.1 (toPlane (y - z)) := by
    nlinarith only [hgapZ n z hz y hy, hκn]
  have hNy : μ.1 (toPlane y) + 2 * (κ / 4 * n) < μ.1 (toPlane (y - z)) := by
    nlinarith only [hgapA n z hz y hy, hκn]
  exact not_both_mem_ray_of_passageTime_gap hg
    (passageTime_gap_of_shape_errors hz' hy' hzy' hNz hNy) ⟨⟨i, hi⟩, ⟨j, hj⟩⟩

end AhlbergHoffman.A2.PartB.Late
