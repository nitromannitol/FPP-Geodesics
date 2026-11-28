/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.Geometry
public import AhlbergHoffman.A2.PartB.LateAux.Exclusion

/-!
# The moving-root exclusion in the diamond case

In the diamond case of the late-witness lemma: a ray from zero visiting
`Z_n` cannot visit the annulus `A_n`, in either order, at sufficiently large
scales. The regions below include their boundary points. The theorem is
conditional on the displayed diamond formula for the norm; identifying that
formula in the limiting direction-arc case is a separate geometric step.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartB.Late

/-- The target square centered at `n e₁`, in the orthonormal coordinates of the source. -/
def diamondTarget (A : Plane ≃ₗᵢ[ℝ] Plane) (ε : ℝ) (n : ℕ) : Set (ℤ × ℤ) :=
  {z | |(A (toPlane z)) 0 - n| ≤ ε * n ∧ |(A (toPlane z)) 1| ≤ ε * n}

/-- The part of the annulus lying outside the translated forward cone. -/
def diamondAnnulus (A : Plane ≃ₗᵢ[ℝ] Plane) (c ε : ℝ) (n : ℕ) : Set (ℤ × ℤ) :=
  {y | (A (toPlane y)) 0 ≤ c * |(A (toPlane y)) 1| + ε * n ∧
    10 * ε * n ≤ max |(A (toPlane y)) 0| |(A (toPlane y)) 1| ∧
    max |(A (toPlane y)) 0| |(A (toPlane y)) 1| ≤ (n : ℝ) / 2}

theorem norm_le_abs_coordinates (p : Plane) : ‖p‖ ≤ |p 0| + |p 1| := by
  have hnorm : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  nlinarith only [hnorm, sq_abs (p 0), sq_abs (p 1), norm_nonneg p,
    abs_nonneg (p 0), abs_nonneg (p 1), mul_nonneg (abs_nonneg (p 0)) (abs_nonneg (p 1))]

/-- Coordinate bounds in an orthonormal frame give bounds in the original lattice coordinates. -/
theorem original_coordinates_le_of_frame (A : Plane ≃ₗᵢ[ℝ] Plane) (z : ℤ × ℤ)
    {a : ℝ} (h0 : |(A (toPlane z)) 0| ≤ a) (h1 : |(A (toPlane z)) 1| ≤ a) :
    |(z.1 : ℝ)| ≤ 2 * a ∧ |(z.2 : ℝ)| ≤ 2 * a := by
  have hnorm : ‖toPlane z‖ ≤ 2 * a := by
    have h := norm_le_abs_coordinates (A (toPlane z))
    rw [A.norm_map] at h
    linarith only [h, h0, h1]
  exact ⟨(Shape.abs_fst_le_norm_toPlane z).trans hnorm,
    (Shape.abs_snd_le_norm_toPlane z).trans hnorm⟩

/-- In the diamond norm, rays visiting the target square miss the entire comparison annulus. -/
theorem ae_diamond_annulus_exclusion {P : Measure Config} [IsProbabilityMeasure P]
    (hP : IsTranslationErgodic P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ)
    (A : Plane ≃ₗᵢ[ℝ] Plane) {q c ε : ℝ} (hq : 0 < q)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 1000)
    (hdiamond : ∀ p : Plane, μ.1 p = q * (|(A p) 0| + |(A p) 1|)) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ g ∈ rays ω 0,
      (range g ∩ diamondTarget A ε n).Nonempty →
      Disjoint (range g) (diamondAnnulus A c ε n) := by
  let α := q * (min (7 - 10 * c) 8 * ε)
  let β := q * (1 - c - 4 * ε)
  have hα : 0 < α := mul_pos hq (mul_pos
    (lt_min (by linarith only [hc1]) (by norm_num)) hε0)
  have hβ : 0 < β := mul_pos hq (by linarith only [hc1, hε1])
  refine ae_ray_avoids_of_uniform_norm_gaps hP hμ (diamondTarget A ε)
    (diamondAnnulus A c ε) (R := 4) (κ := min α β) (by norm_num) (lt_min hα hβ) ?_ ?_ ?_
  · intro n w hw
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hεn : ε * n ≤ (n : ℝ) :=
      mul_le_of_le_one_left hn (hε1.trans (by norm_num))
    have hcoords : |(A (toPlane w)) 0| ≤ 2 * n ∧ |(A (toPlane w)) 1| ≤ 2 * n := by
      rcases hw with hw | hw
      · have hr := abs_sub_abs_le_abs_sub ((A (toPlane w)) 0) (n : ℝ)
        rw [abs_of_nonneg hn] at hr
        exact ⟨by linarith only [hr, hw.1, hεn], by linarith only [hw.2, hεn, hn]⟩
      · exact ⟨(le_max_left _ _).trans (hw.2.2.trans (by linarith only [hn])),
          (le_max_right _ _).trans (hw.2.2.trans (by linarith only [hn]))⟩
    have h := original_coordinates_le_of_frame A w hcoords.1 hcoords.2
    constructor <;> linarith only [h.1, h.2]
  · intro n z hz y hy
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hgap := diamond_first_gap hc0 hc1 hε0.le hn hz.1 hz.2 hy.1 hy.2.1
    calc
      min α β * n ≤ α * n := mul_le_mul_of_nonneg_right (min_le_left α β) hn
      _ = q * (min (7 - 10 * c) 8 * ε * n) := by dsimp [α]; ring
      _ ≤ q * ((|(A (toPlane z)) 0 - (A (toPlane y)) 0| +
          |(A (toPlane z)) 1 - (A (toPlane y)) 1|) -
          (|(A (toPlane z)) 0| + |(A (toPlane z)) 1|)) :=
        mul_le_mul_of_nonneg_left hgap hq.le
      _ = μ.1 (toPlane (y - z)) - μ.1 (toPlane z) := by
        rw [hdiamond, hdiamond, R418.toPlane_sub, map_sub]
        simp only [PiLp.sub_apply, abs_sub_comm]
        ring
  · intro n z hz y hy
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hys : |(A (toPlane y)) 1| ≤ (n : ℝ) / 2 := (le_max_right _ _).trans hy.2.2
    have hgap := diamond_second_gap hc0 hε0.le hn hz.1 hz.2 hy.1 hys
    calc
      min α β * n ≤ β * n := mul_le_mul_of_nonneg_right (min_le_right α β) hn
      _ = q * ((1 - c - 4 * ε) * n) := by dsimp [β]; ring
      _ ≤ q * ((|(A (toPlane z)) 0 - (A (toPlane y)) 0| +
          |(A (toPlane z)) 1 - (A (toPlane y)) 1|) -
          (|(A (toPlane y)) 0| + |(A (toPlane y)) 1|)) :=
        mul_le_mul_of_nonneg_left hgap hq.le
      _ = μ.1 (toPlane (y - z)) - μ.1 (toPlane y) := by
        rw [hdiamond, hdiamond, R418.toPlane_sub, map_sub]
        simp only [PiLp.sub_apply, abs_sub_comm]
        ring

end AhlbergHoffman.A2.PartB.Late
