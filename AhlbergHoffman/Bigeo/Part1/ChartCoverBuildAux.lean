/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core.Chart
public import AhlbergHoffman.Bigeo.Part1.ChartCoverAux
public import AhlbergHoffman.Bigeo.Part1.ChartCoverArcAux
public import AhlbergHoffman.Bigeo.Part1.ContactContAux
public import AhlbergHoffman.Infra.Convex.Chart

/-!
# Countable chart cover: one chart around a label (P1-24)

Around a label `ρ ∉ D₀` (singleton contact arc) there is a chart in one of the four quarter-turn frames
whose relative interior contains `ρ`.
-/

@[expose] public section

open Set Filter Topology

namespace AhlbergHoffman.Bigeo.Part1

open AhlbergHoffman

theorem abs_apply_sub_le (F : R418.Frame) (σ τ : Plane →L[ℝ] ℝ) :
    |σ F.e₁ - τ F.e₁| ≤ ‖σ - τ‖ := by
  have := (σ - τ).le_opNorm F.e₁
  rw [F.norm_e₁, mul_one, Real.norm_eq_abs] at this
  simpa using this

theorem frame_orth_swap (F : R418.Frame) : Orthonormal ℝ ![F.e₂, F.e₁] := by
  rw [R418.orthonormal_pair_iff]
  exact ⟨F.norm_e₂, F.norm_e₁, frame_inner_swap F⟩

/-- The cone facts for contact directions near `d`. -/
theorem cone_of_near (F : R418.Frame) {d v : Plane} (hd : ‖d‖ = 1) (hβ : 0 < inner ℝ F.e₂ d)
    (hv : ‖v - d‖ < min (inner ℝ F.e₂ d / 4) 1) :
    inner ℝ F.e₂ d / 2 ≤ inner ℝ F.e₂ v ∧
      2 * (inner ℝ F.e₂ d / 16) * |inner ℝ F.e₁ v| < inner ℝ F.e₂ v := by
  have h1 := lt_min_iff.1 hv
  have e2 : |inner ℝ F.e₂ (v - d)| ≤ ‖v - d‖ := (abs_inner_le F _).2
  have e1 : |inner ℝ F.e₁ (v - d)| ≤ ‖v - d‖ := (abs_inner_le F _).1
  rw [inner_sub_right] at e1 e2
  have a1 : |inner ℝ F.e₁ d| ≤ 1 := by simpa [hd] using (abs_inner_le F d).1
  have b2 := (abs_le.1 e2).1
  have b1 : |inner ℝ F.e₁ v| ≤ 2 := by
    have : |inner ℝ F.e₁ v| ≤ |inner ℝ F.e₁ d| + |inner ℝ F.e₁ v - inner ℝ F.e₁ d| := by
      calc _ = |inner ℝ F.e₁ d + (inner ℝ F.e₁ v - inner ℝ F.e₁ d)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    linarith
  constructor
  · linarith
  · have := mul_le_mul_of_nonneg_left b1 (by positivity : (0 : ℝ) ≤ inner ℝ F.e₂ d / 16)
    linarith

theorem exists_D0_above (μ : PlaneNorm) (D₀ : Set (Plane →L[ℝ] ℝ)) (hD₀ : IsChartBase μ D₀)
    (F : R418.Frame) (ρ : Plane →L[ℝ] ℝ) (ρn : ℕ → Plane →L[ℝ] ℝ)
    (hs : ∀ n, IsSupporting μ (ρn n)) (hlim : Tendsto ρn atTop (𝓝 ρ))
    (hgt : ∀ n, ρ F.e₁ < ρn n F.e₁) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ q ∈ D₀, ‖q - ρ‖ < δ ∧ ρ F.e₁ < q F.e₁ ∧ q F.e₁ < ρ F.e₁ + η := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (min (δ / 2) (η / 2)) (by positivity)
  have h1 := hN N le_rfl
  rw [dist_eq_norm] at h1
  have h2 := abs_apply_sub_le F (ρn N) ρ
  have h3 := lt_min_iff.1 h1
  have hg : 0 < ρn N F.e₁ - ρ F.e₁ := sub_pos.2 (hgt N)
  obtain ⟨q, hq, hqd⟩ := hD₀.2.2.2.2 (ρn N) (hs N)
    (min (δ / 2) (min (ρn N F.e₁ - ρ F.e₁) (η / 2))) (by positivity)
  have h4 := lt_min_iff.1 hqd
  have h5 := lt_min_iff.1 h4.2
  have h6 := abs_apply_sub_le F q (ρn N)
  have h7 := abs_lt.1 (lt_of_le_of_lt h6 hqd)
  have h8 := abs_lt.1 (lt_of_le_of_lt h2 h1)
  refine ⟨q, hq, ?_, ?_, ?_⟩
  · calc ‖q - ρ‖ = ‖(q - ρn N) + (ρn N - ρ)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖q - ρn N‖ + ‖ρn N - ρ‖ := norm_add_le _ _
      _ < δ := by linarith
  · have := (abs_lt.1 (lt_of_le_of_lt h6 h5.1)).1
    linarith
  · have := (abs_lt.1 (lt_of_le_of_lt h6 h5.2)).2
    have h9 := h3.2
    have h10 := (abs_lt.1 (lt_of_le_of_lt h2 h3.2)).2
    linarith

theorem exists_D0_below (μ : PlaneNorm) (D₀ : Set (Plane →L[ℝ] ℝ)) (hD₀ : IsChartBase μ D₀)
    (F : R418.Frame) (ρ : Plane →L[ℝ] ℝ) (ρn : ℕ → Plane →L[ℝ] ℝ)
    (hs : ∀ n, IsSupporting μ (ρn n)) (hlim : Tendsto ρn atTop (𝓝 ρ))
    (hlt : ∀ n, ρn n F.e₁ < ρ F.e₁) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ q ∈ D₀, ‖q - ρ‖ < δ ∧ ρ F.e₁ - η < q F.e₁ ∧ q F.e₁ < ρ F.e₁ := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (min (δ / 2) (η / 2)) (by positivity)
  have h1 := hN N le_rfl
  rw [dist_eq_norm] at h1
  have h2 := abs_apply_sub_le F (ρn N) ρ
  have h3 := lt_min_iff.1 h1
  have hg : 0 < ρ F.e₁ - ρn N F.e₁ := sub_pos.2 (hlt N)
  obtain ⟨q, hq, hqd⟩ := hD₀.2.2.2.2 (ρn N) (hs N)
    (min (δ / 2) (min (ρ F.e₁ - ρn N F.e₁) (η / 2))) (by positivity)
  have h4 := lt_min_iff.1 hqd
  have h5 := lt_min_iff.1 h4.2
  have h6 := abs_apply_sub_le F q (ρn N)
  refine ⟨q, hq, ?_, ?_, ?_⟩
  · calc ‖q - ρ‖ = ‖(q - ρn N) + (ρn N - ρ)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖q - ρn N‖ + ‖ρn N - ρ‖ := norm_add_le _ _
      _ < δ := by linarith
  · have := (abs_lt.1 (lt_of_le_of_lt h6 h5.2)).1
    have h10 := (abs_lt.1 (lt_of_le_of_lt h2 h3.2)).1
    linarith
  · have := (abs_lt.1 (lt_of_le_of_lt h6 h5.1)).2
    linarith

end AhlbergHoffman.Bigeo.Part1
