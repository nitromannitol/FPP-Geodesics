/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Marked.Zero

/-!
# Two-sided bounds for the shifted speed

`2^{-|z|₁} ≤ ∑ e, c_{e-z} |∂ₜ b_t(e)| ≤ 2^{|z|₁}` almost everywhere on `(0, ℓ)`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace AhlbergHoffman.A2.PartB.CornerFlux.Marked

variable {ω : Config} {Ga Gb : Config → Vertex → Ray} {ℓ : ℝ} {B : ℝ → Cocycle}
  {τ : ℕ → ℝ} {σ : ℕ → Ray} {Ba Bb : Cocycle}

/-- The Lipschitz constant of the weight shift. -/
noncomputable def shiftConst (z : Vertex) : ℝ := (2 : ℝ) ^ (|z.1| + |z.2|)

theorem shiftConst_pos (z : Vertex) : 0 < shiftConst z := zpow_pos (by norm_num) _

theorem edgeCoeff_shift_le (z : Vertex) (e : EdgeIndex) :
    edgeCoeff (shiftEdge z e) ≤ shiftConst z * edgeCoeff e := by
  unfold edgeCoeff shiftConst shiftEdge
  rw [← zpow_add₀ (by norm_num)]
  refine zpow_le_zpow_right₀ (by norm_num) ?_
  have h1 : |e.1.1| ≤ |e.1.1 - z.1| + |z.1| := by
    simpa using abs_add_le (e.1.1 - z.1) z.1
  have h2 : |e.1.2| ≤ |e.1.2 - z.2| + |z.2| := by
    simpa using abs_add_le (e.1.2 - z.2) z.2
  simp only [Prod.fst_sub, Prod.snd_sub]
  linarith

theorem edgeCoeff_le_shift (z : Vertex) (e : EdgeIndex) :
    edgeCoeff e ≤ shiftConst z * edgeCoeff (shiftEdge z e) := by
  unfold edgeCoeff shiftConst shiftEdge
  rw [← zpow_add₀ (by norm_num)]
  refine zpow_le_zpow_right₀ (by norm_num) ?_
  have h1 : |e.1.1 - z.1| ≤ |e.1.1| + |z.1| := abs_sub _ _
  have h2 : |e.1.2 - z.2| ≤ |e.1.2| + |z.2| := abs_sub _ _
  simp only [Prod.fst_sub, Prod.snd_sub]
  linarith

theorem tsum_toReal_nonneg {ι : Type*} (f : ι → ℝ) (h0 : ∀ i, 0 ≤ f i) :
    ∑' i, f i = (∑' i, ENNReal.ofReal (f i)).toReal := by
  rw [ENNReal.tsum_toReal_eq fun i => ENNReal.ofReal_ne_top]
  exact tsum_congr fun i => (ENNReal.toReal_ofReal (h0 i)).symm

theorem speed_bounds (h : VariationPath ω Ga Gb ℓ B τ σ Ba Bb)
    (hmeas : ∀ e, Measurable (speedE B e)) (z : Vertex) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 ℓ),
      (shiftConst z)⁻¹ ≤ ∑' e, edgeCoeff (shiftEdge z e) * speedE B e t ∧
        ∑' e, edgeCoeff (shiftEdge z e) * speedE B e t ≤ shiftConst z := by
  filter_upwards [ae_speedSum_eq_one h hmeas] with t ht
  set K := shiftConst z with hK
  have hKpos : 0 < K := shiftConst_pos z
  set Mz : ℝ≥0∞ := ∑' e, ENNReal.ofReal (edgeCoeff (shiftEdge z e) * speedE B e t) with hMz
  have hup : Mz ≤ ENNReal.ofReal K := by
    calc Mz ≤ ∑' e, ENNReal.ofReal K * ENNReal.ofReal (edgeCoeff e * speedE B e t) := by
          refine ENNReal.tsum_le_tsum fun e => ?_
          rw [← ENNReal.ofReal_mul hKpos.le]
          refine ENNReal.ofReal_le_ofReal ?_
          calc edgeCoeff (shiftEdge z e) * speedE B e t
              ≤ (K * edgeCoeff e) * speedE B e t :=
                mul_le_mul_of_nonneg_right (edgeCoeff_shift_le z e) (speedE_nonneg B e t)
            _ = K * (edgeCoeff e * speedE B e t) := by ring
      _ = ENNReal.ofReal K := by rw [ENNReal.tsum_mul_left, ht, mul_one]
  have hlow : 1 ≤ ENNReal.ofReal K * Mz := by
    calc (1 : ℝ≥0∞) = ∑' e, ENNReal.ofReal (edgeCoeff e * speedE B e t) := ht.symm
      _ ≤ ∑' e, ENNReal.ofReal K *
            ENNReal.ofReal (edgeCoeff (shiftEdge z e) * speedE B e t) := by
          refine ENNReal.tsum_le_tsum fun e => ?_
          rw [← ENNReal.ofReal_mul hKpos.le]
          refine ENNReal.ofReal_le_ofReal ?_
          calc edgeCoeff e * speedE B e t
              ≤ (K * edgeCoeff (shiftEdge z e)) * speedE B e t :=
                mul_le_mul_of_nonneg_right (edgeCoeff_le_shift z e) (speedE_nonneg B e t)
            _ = K * (edgeCoeff (shiftEdge z e) * speedE B e t) := by ring
      _ = ENNReal.ofReal K * Mz := by rw [ENNReal.tsum_mul_left]
  have hne : Mz ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  have hreal := tsum_toReal_nonneg (fun e => edgeCoeff (shiftEdge z e) * speedE B e t)
    fun e => mul_nonneg (edgeCoeff_pos _).le (speedE_nonneg B e t)
  rw [hreal]
  change (K)⁻¹ ≤ Mz.toReal ∧ Mz.toReal ≤ K
  refine ⟨?_, ?_⟩
  · have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne) hlow
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hKpos.le, ENNReal.toReal_one] at this
    rw [inv_le_iff_one_le_mul₀ hKpos]
    linarith
  · have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hup
    rwa [ENNReal.toReal_ofReal hKpos.le] at this

end AhlbergHoffman.A2.PartB.CornerFlux.Marked
