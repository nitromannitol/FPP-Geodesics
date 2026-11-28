/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part2.OrderExtAux2

/-!
# Helpers: strictly upper labels of prescribed order coordinate, and base labels near them
-/

@[expose] public section

open Set Filter Topology Metric

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm}

local notation "⟪" a ", " b "⟫" => (inner ℝ a b : ℝ)

theorem norm_cos_sin (F : R418.Frame) (θ : ℝ) :
    ‖Real.cos θ • F.e₁ + Real.sin θ • F.e₂‖ = 1 := by
  have h1 := Convex.frame_norm_fst F.orth
  have h2 := Convex.frame_norm_snd F.orth
  have h3 := Convex.frame_inner F.orth
  have : ‖Real.cos θ • F.e₁ + Real.sin θ • F.e₂‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, h3, h1, h2]
    simp only [Real.norm_eq_abs, mul_one, mul_zero, add_zero, sq_abs]
    have := Real.sin_sq_add_cos_sq θ
    nlinarith
  have h0 := norm_nonneg (Real.cos θ • F.e₁ + Real.sin θ • F.e₂)
  nlinarith

/-- There is a strictly upper supporting functional with any prescribed order coordinate in `(-μ e₁, μ e₁)`. -/
theorem exists_upper_with_r
    (h16 : ∀ p : Plane, μ.1 p = 1 → ∃! ρ : Plane →L[ℝ] ℝ, IsSupporting μ ρ ∧ ρ p = 1)
    (F : R418.Frame) {t : ℝ} (ht1 : -μ.1 F.e₁ < t) (ht2 : t < μ.1 F.e₁) :
    ∃ ρ₂ : Plane →L[ℝ] ℝ, IsSupporting μ ρ₂ ∧ (∀ d ∈ contactArc μ ρ₂, 0 < ⟪F.e₂, d⟫) ∧ ρ₂ F.e₁ = t := by
  obtain ⟨Φ, hΦc, hΦ⟩ := exists_continuousOn_supporting h16
  have hμ := μ.2
  set γ : ℝ → Plane := fun θ => Real.cos θ • F.e₁ + Real.sin θ • F.e₂ with hγ
  have hγn : ∀ θ, ‖γ θ‖ = 1 := norm_cos_sin F
  have hγc : Continuous γ := by simp only [hγ]; fun_prop
  -- contact property of `Φ u`
  have hcont : ∀ u : Plane, ‖u‖ = 1 → (Φ u) u = μ.1 u := by
    intro u hu
    obtain ⟨-, h1, -⟩ := hΦ u hu
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu
    have hpos := Convex.pos_of_ne_zero hμ hu0
    rw [map_smul, smul_eq_mul] at h1
    field_simp at h1
    exact h1
  have he1 : ‖F.e₁‖ = 1 := Convex.frame_norm_fst F.orth
  have hg : ContinuousOn (fun θ : ℝ => (Φ (γ θ)) F.e₁) (uIcc 0 Real.pi) := by
    have h1 : ContinuousOn (fun θ : ℝ => Φ (γ θ)) (uIcc 0 Real.pi) :=
      hΦc.comp hγc.continuousOn fun θ _ => by simpa using hγn θ
    exact (ContinuousLinearMap.apply ℝ ℝ F.e₁).continuous.comp_continuousOn h1
  have hγ0 : γ 0 = F.e₁ := by simp [hγ]
  have hγπ : γ Real.pi = -F.e₁ := by simp [hγ]
  have hg0 : (Φ (γ 0)) F.e₁ = μ.1 F.e₁ := by rw [hγ0]; exact hcont _ he1
  have hgπ : (Φ (γ Real.pi)) F.e₁ = -μ.1 F.e₁ := by
    rw [hγπ]
    have := hcont (-F.e₁) (by simpa using he1)
    rw [map_neg, mu_neg] at this
    linarith
  have hmem : t ∈ uIcc ((Φ (γ 0)) F.e₁) ((Φ (γ Real.pi)) F.e₁) := by
    rw [hg0, hgπ, uIcc_comm, uIcc_of_le (by have := apply_nonneg μ.1 F.e₁; linarith)]
    exact ⟨ht1.le, ht2.le⟩
  obtain ⟨θ, hθ, hθt⟩ := intermediate_value_uIcc hg hmem
  rw [uIcc_of_le Real.pi_pos.le] at hθ
  have hθt : (Φ (γ θ)) F.e₁ = t := hθt
  have hθ0 : θ ≠ 0 := by
    rintro rfl; rw [hg0] at hθt; linarith
  have hθπ : θ ≠ Real.pi := by
    rintro rfl; rw [hgπ] at hθt; linarith
  have hsin : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hθ.1 (Ne.symm hθ0)) (lt_of_le_of_ne hθ.2 hθπ)
  obtain ⟨hs, -, -⟩ := hΦ (γ θ) (hγn θ)
  have hup : ∃ d ∈ contactArc μ (Φ (γ θ)), 0 < ⟪F.e₂, d⟫ := by
    refine ⟨γ θ, ⟨hγn θ, (hcont _ (hγn θ)).symm⟩, ?_⟩
    have h21 : ⟪F.e₂, F.e₁⟫ = 0 := by rw [real_inner_comm]; exact Convex.frame_inner F.orth
    have h22 : ⟪F.e₂, F.e₂⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, Convex.frame_norm_snd F.orth]; norm_num
    simp only [hγ, inner_add_right, real_inner_smul_right, h21, h22]
    simpa using hsin
  exact ⟨Φ (γ θ), hs, all_up_of_mem hs hup (by linarith) (by linarith), hθt⟩

/-- A base label strictly upper with order coordinate in a prescribed interval. -/
theorem exists_base_upper
    (h16 : ∀ p : Plane, μ.1 p = 1 → ∃! ρ : Plane →L[ℝ] ℝ, IsSupporting μ ρ ∧ ρ p = 1)
    {D₀ : Set (Plane →L[ℝ] ℝ)} (hD₀ : IsChartBase μ D₀) (F : R418.Frame) {t₀ t₁ : ℝ}
    (h0 : -μ.1 F.e₁ ≤ t₀) (h01 : t₀ < t₁) (h1 : t₁ ≤ μ.1 F.e₁) :
    ∃ q ∈ D₀, (∃ d ∈ contactArc μ q, 0 < ⟪F.e₂, d⟫) ∧ t₀ < q F.e₁ ∧ q F.e₁ < t₁ := by
  obtain ⟨ρ₂, hρ₂, hall, hr⟩ := exists_upper_with_r h16 F (t := (t₀ + t₁) / 2) (by linarith) (by linarith)
  obtain ⟨ε, hε, hεq⟩ := exists_eps_upper F hall
  obtain ⟨q, hqD, hq⟩ := hD₀.2.2.2.2 ρ₂ hρ₂ (min ε ((t₁ - t₀) / 2)) (lt_min hε (by linarith))
  have hqs : IsSupporting μ q := hD₀.2.1 q hqD
  have hq1 : ‖q - ρ₂‖ < ε := lt_of_lt_of_le hq (min_le_left _ _)
  have hq2 : ‖q - ρ₂‖ < (t₁ - t₀) / 2 := lt_of_lt_of_le hq (min_le_right _ _)
  have hdiff : |q F.e₁ - ρ₂ F.e₁| ≤ ‖q - ρ₂‖ := by
    have := (q - ρ₂).le_opNorm F.e₁
    rw [Convex.frame_norm_fst F.orth, mul_one] at this
    simpa using this.trans' (le_of_eq (by simp))
  rw [abs_le] at hdiff
  refine ⟨q, hqD, hεq q hqs hq1, ?_, ?_⟩ <;> linarith [hdiff.1, hdiff.2]

end AhlbergHoffman.Bigeo.Part2
