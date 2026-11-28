/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.PlaneNorm
public import AhlbergHoffman.R418.Basic.Plane

/-!
# The upper error at bounded ratio `|z| / |b|`

Auxiliary lemmas for the upper error (Part I, Section 7): the upper error
`T(0, z) - T(b, z) - μ(z) + μ(z - b)` is `o(|b|)` uniformly over the terminals `z` with `|z| ≤ C |b|`, a consequence
of the uniform shape estimate `|T(x, y) - μ(y - x)| ≤ ε (|x| + |y|) + K`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.DifferenceLimsupAux

/-- The upper error `E_z(0, b) = T(0, z) - T(b, z) - μ(z) + μ(z - b)` of a configuration `ω`. -/
noncomputable def upperErr (μ : PlaneNorm) (ω : Config) (b z : ℤ × ℤ) : ℝ :=
  (passageTime ω 0 z : ℝ) - passageTime ω b z - μ.1 (toPlane z) + μ.1 (toPlane (z - b))

/-- **Bounded ratio.** If `|T(x, y) - μ(y - x)| ≤ ε (|x| + |y|) + K` holds for all `x, y` (for every `ε` with a
suitable `K`), then for every `C ≥ 0` and `ε > 0` the upper error is at most `ε |b|` whenever `|b|` is large and
`|z| ≤ C |b|`. -/
theorem exists_upperErr_le_of_norm_le (μ : PlaneNorm) (ω : Config)
    (hshape : ∀ ε > 0, ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : ℤ × ℤ,
      |(passageTime ω x y : ℝ) - μ.1 (toPlane y - toPlane x)| ≤ ε * (‖toPlane x‖ + ‖toPlane y‖) + K)
    {C : ℝ} (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ b z : ℤ × ℤ, B ≤ ‖toPlane b‖ → ‖toPlane z‖ ≤ C * ‖toPlane b‖ →
      upperErr μ ω b z ≤ ε * ‖toPlane b‖ := by
  have hC1 : 0 < C + 1 := by linarith
  obtain ⟨K, hK0, hK⟩ := hshape (ε / (4 * (C + 1))) (by positivity)
  refine ⟨4 * K / ε, fun b z hb hz => ?_⟩
  have hKb : K ≤ ε / 4 * ‖toPlane b‖ := by
    rw [div_le_iff₀ hε] at hb
    linarith
  have h1 := hK 0 z
  have h2 := hK b z
  rw [R418.toPlane_zero', sub_zero, norm_zero, zero_add] at h1
  rw [abs_le] at h1 h2
  unfold upperErr
  rw [R418.toPlane_sub]
  set η := ε / (4 * (C + 1)) with hη
  have hη0 : 0 ≤ η := by positivity
  have hηC : η * (2 * C + 1) ≤ ε / 2 := by
    rw [hη, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hzb : η * ‖toPlane z‖ ≤ η * (C * ‖toPlane b‖) := mul_le_mul_of_nonneg_left hz hη0
  have hb0 : 0 ≤ ‖toPlane b‖ := norm_nonneg _
  have hηb : η * (2 * C + 1) * ‖toPlane b‖ ≤ ε / 2 * ‖toPlane b‖ :=
    mul_le_mul_of_nonneg_right hηC hb0
  nlinarith [h1.1, h1.2, h2.1, h2.2]

end AhlbergHoffman.Ordinary.DifferenceLimsupAux
