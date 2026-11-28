/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.Planar.DigitalPath

/-! # The signs and slope of the digital west ray of a frame -/

@[expose] public section

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman
open Set Filter

/-- Signs `σx, σy` and a slope `α` such that the combination `(1-α) σx X + α σy Y` of the two
lattice steps is `-c` times the first frame vector, with `c ∈ [2/3, 1]`; moreover one of the two
steps goes strictly down in the second frame coordinate. -/
theorem exists_west_data (A : Plane ≃ₗᵢ[ℝ] Plane) :
    ∃ σx σy : ℤ, (σx = 1 ∨ σx = -1) ∧ (σy = 1 ∨ σy = -1) ∧ ∃ α c : ℝ, 0 ≤ α ∧ α ≤ 1 ∧
      2 / 3 ≤ c ∧ c ≤ 1 ∧
      (1 - α) * (σx * frameX A 0) + α * (σy * frameY A 0) = -c ∧
      (1 - α) * (σx * frameX A 1) + α * (σy * frameY A 1) = 0 ∧
      ((σx : ℝ) * frameX A 1 < 0 ∨ (σy : ℝ) * frameY A 1 < 0) := by
  obtain ⟨c1, c2, c3⟩ := frame_columns' A
  set w : Plane := A.symm (EuclideanSpace.single 0 (-1)) with hw
  set p : ℝ := w 0 with hp
  set q : ℝ := w 1 with hq
  have hdec : w = p • toPlane (1, 0) + q • toPlane (0, 1) := by
    ext j
    fin_cases j <;> simp [toPlane, hp, hq]
  have hAw : A w = EuclideanSpace.single 0 (-1) := by simp [hw]
  have e0 : p * frameX A 0 + q * frameY A 0 = -1 := by
    have := congrArg (fun x : Plane => x 0) hAw
    simp only [hdec, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
    simpa [frameX, frameY] using this
  have e1 : p * frameX A 1 + q * frameY A 1 = 0 := by
    have := congrArg (fun x : Plane => x 1) hAw
    simp only [hdec, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
    simpa [frameX, frameY] using this
  have hpq : p ^ 2 + q ^ 2 = 1 := by
    have h : (p * frameX A 0 + q * frameY A 0) ^ 2 + (p * frameX A 1 + q * frameY A 1) ^ 2 = 1 := by
      rw [e0, e1]; norm_num
    linear_combination h - p ^ 2 * c1 - q ^ 2 * c2 - 2 * p * q * c3
  -- signs
  obtain ⟨σx, hσx, hσxp, hσxz⟩ : ∃ σx : ℤ, (σx = 1 ∨ σx = -1) ∧ (σx : ℝ) * p = |p| ∧
      (p = 0 → (σx : ℝ) * frameX A 1 < 0) := by
    by_cases h : p = 0
    · by_cases h1 : frameX A 1 < 0
      · exact ⟨1, Or.inl rfl, by simp [h], fun _ => by simpa using h1⟩
      · refine ⟨-1, Or.inr rfl, by simp [h], fun _ => ?_⟩
        have hne : frameX A 1 ≠ 0 := by
          have hq2 : q ^ 2 = 1 := by rw [h] at hpq; linarith
          have hq0 : q ≠ 0 := by intro h0; rw [h0] at hq2; norm_num at hq2
          have hY1 : frameY A 1 = 0 := by
            rw [h] at e1; simpa [hq0] using e1
          have hY0 : frameY A 0 ≠ 0 := by
            intro h0; rw [h, h0] at e0; simp at e0
          have hX0 : frameX A 0 = 0 := by
            rw [hY1] at c3; simpa [hY0] using c3
          intro hX1; rw [hX0, hX1] at c1; norm_num at c1
        have : 0 < frameX A 1 := lt_of_le_of_ne (not_lt.1 h1) (Ne.symm hne)
        simp only [Int.cast_neg, Int.cast_one]; linarith
    · rcases lt_or_gt_of_ne h with hlt | hgt
      · exact ⟨-1, Or.inr rfl, by simp [abs_of_neg hlt], fun h' => absurd h' h⟩
      · exact ⟨1, Or.inl rfl, by simp [abs_of_pos hgt], fun h' => absurd h' h⟩
  obtain ⟨σy, hσy, hσyq, hσyz⟩ : ∃ σy : ℤ, (σy = 1 ∨ σy = -1) ∧ (σy : ℝ) * q = |q| ∧
      (q = 0 → (σy : ℝ) * frameY A 1 < 0) := by
    by_cases h : q = 0
    · by_cases h1 : frameY A 1 < 0
      · exact ⟨1, Or.inl rfl, by simp [h], fun _ => by simpa using h1⟩
      · refine ⟨-1, Or.inr rfl, by simp [h], fun _ => ?_⟩
        have hne : frameY A 1 ≠ 0 := by
          have hp2 : p ^ 2 = 1 := by rw [h] at hpq; linarith
          have hp0 : p ≠ 0 := by intro h0; rw [h0] at hp2; norm_num at hp2
          have hX1 : frameX A 1 = 0 := by
            rw [h] at e1; simpa [hp0] using e1
          have hX0 : frameX A 0 ≠ 0 := by
            intro h0; rw [h, h0] at e0; simp at e0
          have hY0 : frameY A 0 = 0 := by
            rw [hX1] at c3; simpa [hX0] using c3
          intro hY1; rw [hY0, hY1] at c2; norm_num at c2
        have : 0 < frameY A 1 := lt_of_le_of_ne (not_lt.1 h1) (Ne.symm hne)
        simp only [Int.cast_neg, Int.cast_one]; linarith
    · rcases lt_or_gt_of_ne h with hlt | hgt
      · exact ⟨-1, Or.inr rfl, by simp [abs_of_neg hlt], fun h' => absurd h' h⟩
      · exact ⟨1, Or.inl rfl, by simp [abs_of_pos hgt], fun h' => absurd h' h⟩
  have hx2 : (σx : ℝ) ^ 2 = 1 := by rcases hσx with rfl | rfl <;> norm_num
  have hy2 : (σy : ℝ) ^ 2 = 1 := by rcases hσy with rfl | rfl <;> norm_num
  have hpx : |p| * σx = p := by
    have : (σx : ℝ) * p * σx = p * σx ^ 2 := by ring
    rw [← hσxp, this, hx2, mul_one]
  have hqy : |q| * σy = q := by
    have : (σy : ℝ) * q * σy = q * σy ^ 2 := by ring
    rw [← hσyq, this, hy2, mul_one]
  have hpX : ∀ x : ℝ, |p| * (σx * x) = p * x := fun x => by
    calc |p| * (σx * x) = (|p| * σx) * x := by ring
      _ = p * x := by rw [hpx]
  have hqY : ∀ x : ℝ, |q| * (σy * x) = q * x := fun x => by
    calc |q| * (σy * x) = (|q| * σy) * x := by ring
      _ = q * x := by rw [hqy]
  have hs : 0 < |p| + |q| := by
    by_contra hneg
    have hp0 : |p| = 0 := by linarith [abs_nonneg p, abs_nonneg q]
    have hq0 : |q| = 0 := by linarith [abs_nonneg p, abs_nonneg q]
    rw [abs_eq_zero] at hp0 hq0
    rw [hp0, hq0] at hpq; norm_num at hpq
  set s : ℝ := |p| + |q| with hsdef
  have hs2 : 1 ≤ s ∧ s ≤ 3 / 2 := by
    have hpp : |p| ^ 2 = p ^ 2 := sq_abs p
    have hqq : |q| ^ 2 = q ^ 2 := sq_abs q
    constructor
    · by_contra h
      push Not at h
      have hsq : 1 ≤ s * s := by
        rw [hsdef]; linarith only [hpq, hpp, hqq, mul_nonneg (abs_nonneg p) (abs_nonneg q)]
      linarith only [hsq, mul_pos hs (sub_pos.mpr h), h]
    · by_contra h
      push Not at h
      have hsq : s * s ≤ 2 := by
        rw [hsdef]; linarith only [hpq, hpp, hqq, sq_nonneg (|p| - |q|)]
      linarith only [hsq, mul_pos hs (sub_pos.mpr h), h]
  refine ⟨σx, σy, hσx, hσy, |q| / s, 1 / s, by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_one hs]; linarith [abs_nonneg p]
  · rw [le_div_iff₀ hs]; linarith [hs2.2]
  · rw [div_le_one hs]; exact hs2.1
  · have h1 : 1 - |q| / s = |p| / s := by field_simp; linarith [hsdef]
    rw [h1]
    field_simp
    have : |p| * (σx * frameX A 0) + |q| * (σy * frameY A 0) = -1 := by
      rw [hpX, hqY]; exact e0
    linarith
  · have h1 : 1 - |q| / s = |p| / s := by field_simp; linarith [hsdef]
    rw [h1]
    field_simp
    have : |p| * (σx * frameX A 1) + |q| * (σy * frameY A 1) = 0 := by
      rw [hpX, hqY]; exact e1
    linarith
  · by_cases hp0 : p = 0
    · exact Or.inl (hσxz hp0)
    by_cases hq0 : q = 0
    · exact Or.inr (hσyz hq0)
    by_contra hcon
    push Not at hcon
    have h1 : 1 - |q| / s = |p| / s := by field_simp; linarith [hsdef]
    have hE : |p| * (σx * frameX A 1) + |q| * (σy * frameY A 1) = 0 := by
      rw [hpX, hqY]; exact e1
    have hpp : 0 < |p| := abs_pos.2 hp0
    have hqp : 0 < |q| := abs_pos.2 hq0
    have hz1 : (σx : ℝ) * frameX A 1 = 0 := by
      have := mul_nonneg hpp.le hcon.1
      have := mul_nonneg hqp.le hcon.2
      have : |p| * (σx * frameX A 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hpp.ne'
      · exact h
    have hz2 : (σy : ℝ) * frameY A 1 = 0 := by
      have := mul_nonneg hpp.le hcon.1
      have := mul_nonneg hqp.le hcon.2
      have : |q| * (σy * frameY A 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hqp.ne'
      · exact h
    have hX1 : frameX A 1 = 0 := by
      rcases mul_eq_zero.1 hz1 with h | h
      · exfalso; rcases hσx with rfl | rfl <;> simp at h
      · exact h
    have hY1 : frameY A 1 = 0 := by
      rcases mul_eq_zero.1 hz2 with h | h
      · exfalso; rcases hσy with rfl | rfl <;> simp at h
      · exact h
    rw [hX1] at c1
    rw [hY1] at c2
    rw [hX1, hY1] at c3
    have : (frameX A 0 * frameY A 0) ^ 2 = 1 := by
      rw [mul_pow]; linear_combination frameX A 0 ^ 2 * c2 + c1
    rw [show frameX A 0 * frameY A 0 = 0 by linarith] at this
    norm_num at this

end AhlbergHoffman.A2.PartB.Late
