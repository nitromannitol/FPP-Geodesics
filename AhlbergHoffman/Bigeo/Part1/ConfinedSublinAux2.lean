/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part1.ConfinedSublinAux

/-!
# Sublinear confinement offsets: the deterministic assembly

Almost surely, the four canonical families `G_{±ρ_ℓ}`, `G_{±ρ_r}` exist (`ae_family`); given them, the uniform
shape bound and the confinement criterion of P1-30 (as a hypothesis), every vertex is confined with an offset
that is `ε n` on `|z| ≤ L n` for large `n` (`sublinear_det`).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace

namespace AhlbergHoffman.Bigeo.Part1

open AhlbergHoffman

theorem ae_family (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (lam : Plane →L[ℝ] ℝ) (hl : IsSupporting μ lam) :
    ∀ᵐ ω ∂P, ∃ G : ℤ × ℤ → ℕ → ℤ × ℤ, (∀ z, G z ∈ rays ω z ∧ BusemannLinearTo ω (G z) lam) ∧
      (∀ z g, g ∈ rays ω z → BusemannLinearTo ω g lam → g = G z) ∧
      ∀ x y, R418.Coalesce (G x) (G y) := by
  obtain ⟨Ωρ, G, hm, h1, -, -, -, hG⟩ := canonical_family P hP μ hμ lam hl
  filter_upwards [(mem_ae_iff.2 ((prob_compl_eq_zero_iff hm).2 h1) : ∀ᵐ ω ∂P, ω ∈ Ωρ)] with ω hω
  refine ⟨G ω, fun z => ⟨((hG ω hω).1 z).1, ((hG ω hω).1 z).2.1⟩,
    fun z g hg hl => ((hG ω hω).1 z).2.2.1 g hg hl, (hG ω hω).2.1⟩

theorem sublinear_det {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀) (ω : Config)
    (hT : ∀ δ > 0, ∃ K, 0 ≤ K ∧ ∀ x y : ℤ × ℤ,
      |(passageTime ω x y : ℝ) - μ.1 (toPlane y - toPlane x)| ≤
        δ * (‖toPlane x‖ + ‖toPlane y‖) + K)
    (hfam : ∀ lam : Plane →L[ℝ] ℝ, (lam = J.ρl ∨ lam = J.ρr ∨ lam = -J.ρl ∨ lam = -J.ρr) →
      ∃ G : ℤ × ℤ → ℕ → ℤ × ℤ, (∀ z, G z ∈ rays ω z ∧ BusemannLinearTo ω (G z) lam) ∧
        (∀ z g, g ∈ rays ω z → BusemannLinearTo ω g lam → g = G z) ∧
        ∀ x y, R418.Coalesce (G x) (G y))
    (h30 : ∀ (z : ℤ × ℤ) (H : ℝ), 1 ≤ H →
      (∀ g ∈ rays ω z, (BusemannLinearTo ω g J.ρl ∨ BusemannLinearTo ω g J.ρr) →
        ∀ n, toPlane (g n) ∈ upperCone J z H) →
      (∀ g ∈ rays ω z, (BusemannLinearTo ω g (-J.ρl) ∨ BusemannLinearTo ω g (-J.ρr)) →
        ∀ n, toPlane (g n) ∈ lowerCone J z H) → Confined J ω z H) :
    (∀ z : ℤ × ℤ, ∃ H : ℕ, Confined J ω z H) ∧
      ∀ L : ℝ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ z : ℤ × ℤ, ‖toPlane z‖ ≤ L * n →
        Confined J ω z (ε * n) := by
  have hU : ∀ lam : Plane →L[ℝ] ℝ, (lam = J.ρl ∨ lam = J.ρr ∨ lam = -J.ρl ∨ lam = -J.ρr) →
      ∀ δ > 0, ∃ K, 0 ≤ K ∧ ∀ z : ℤ × ℤ, ∀ g ∈ rays ω z, BusemannLinearTo ω g lam →
      ∀ k : ℕ, |μ.1 (toPlane (g k) - toPlane z) - lam (toPlane (g k) - toPlane z)| ≤
        δ * (‖toPlane z‖ + ‖toPlane (g k)‖) + K := fun lam hlam => by
    obtain ⟨G, h1, h2, h3⟩ := hfam lam hlam
    exact uniform_calib hT G h1 h2 h3
  have hsecU : ∀ ρ ∈ J.arc, ∀ d ∈ contactArc μ ρ,
      2 * J.s * |⟪J.F.e₁, d⟫| < ⟪J.F.e₂, d⟫ := fun ρ hρ d hd => (J.sector_mem hρ hd).2
  have hsecL : ∀ ρ ∈ J.arc, ∀ d ∈ contactArc μ (-ρ),
      2 * J.s * |⟪J.F.e₁, d⟫| < ⟪-J.F.e₂, d⟫ := by
    intro ρ hρ d hd
    have hd' : -d ∈ contactArc μ ρ := by
      refine ⟨by rw [norm_neg]; exact hd.1, ?_⟩
      have := hd.2
      rw [map_neg_eq_map]; simpa using this
    have := J.sector_mem hρ hd'
    simpa [inner_neg_left, inner_neg_right, abs_neg] using this.2
  have hsl := J.isSupporting_of_mem_arc J.ρl_mem_arc
  have hsr := J.isSupporting_of_mem_arc J.ρr_mem_arc
  set C : ℝ := J.s * ‖J.F.e₁‖ + ‖J.F.e₂‖ with hC
  have hC0 : 0 ≤ C := by have := J.s_pos; positivity
  have key : ∀ L ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ z : ℤ × ℤ, ‖toPlane z‖ ≤ L * n →
      Confined J ω z (ε * n) := by
    intro L ε hε
    set η : ℝ := ε / (C + 1) with hη
    have hη0 : 0 < η := by positivity
    have hCη : C * η ≤ ε := by
      rw [hη, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    have e1 := offset_of_lam J.s_pos hsl (hsecU _ J.ρl_mem_arc) (hU _ (Or.inl rfl)) L η hη0
    have e2 := offset_of_lam J.s_pos hsr (hsecU _ J.ρr_mem_arc) (hU _ (Or.inr (Or.inl rfl))) L η hη0
    have e3 := offset_of_lam (e₁ := J.F.e₁) (e₂ := -J.F.e₂) J.s_pos (isSupporting_neg hsl)
      (hsecL _ J.ρl_mem_arc) (hU _ (Or.inr (Or.inr (Or.inl rfl)))) L η hη0
    have e4 := offset_of_lam (e₁ := J.F.e₁) (e₂ := -J.F.e₂) J.s_pos (isSupporting_neg hsr)
      (hsecL _ J.ρr_mem_arc) (hU _ (Or.inr (Or.inr (Or.inr rfl)))) L η hη0
    filter_upwards [e1, e2, e3, e4, eventually_ge_atTop ⌈1 / ε⌉₊] with n h1 h2 h3 h4 hn
    intro z hz
    have hεn : 1 ≤ ε * n := by
      have : 1 / ε ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      rw [div_le_iff₀ hε] at this
      linarith
    have hCn : C * η * n ≤ ε * n := mul_le_mul_of_nonneg_right hCη (Nat.cast_nonneg n)
    have hnorm : ‖-J.F.e₂‖ = ‖J.F.e₂‖ := norm_neg _
    refine h30 z (ε * n) hεn ?_ ?_
    · intro g hg hor k
      have := hor.elim (h1 z hz g hg) (h2 z hz g hg) k
      show J.s * |inner ℝ J.F.e₁ (toPlane (g k) - toPlane z)| - ε * n ≤
        inner ℝ J.F.e₂ (toPlane (g k) - toPlane z)
      linarith
    · intro g hg hor k
      have := hor.elim (h3 z hz g hg) (h4 z hz g hg) k
      rw [hnorm, inner_neg_left] at this
      show J.s * |inner ℝ J.F.e₁ (toPlane (g k) - toPlane z)| - ε * n ≤
        -inner ℝ J.F.e₂ (toPlane (g k) - toPlane z)
      linarith
  refine ⟨fun z => ?_, fun L ε hε => key L ε hε⟩
  obtain ⟨n, hn1, hn⟩ := ((eventually_ge_atTop 1).and (key ‖toPlane z‖ 1 one_pos)).exists
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  refine ⟨n, ?_⟩
  have := hn z (by nlinarith [norm_nonneg (toPlane z)])
  rwa [one_mul] at this

end AhlbergHoffman.Bigeo.Part1
