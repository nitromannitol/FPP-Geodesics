/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Squeeze.Main

/-!
# The `squeeze` lemma: the final estimate

`Squeeze.squeeze`: for a squeezing pair (`Squeeze.Pair`) in a configuration with positive weights,
unique finite geodesics and the uniform shape estimate, every ray `g` from the origin ending inside
`W_0(A, B)` satisfies, for every reference functional `ρ`, every `κ ∈ (0, 1/2]`, every `C` with
`μ ≤ C |·|` and every `η > 0`,
`|B_g(0, y) - ρ(y)| ≤ (M (1 + 4(δ + κ)) + (C + ‖ρ‖) 4(δ + κ) + η) |y| + K` for all `y`, where
`M = max (‖α - ρ‖, ‖β - ρ‖)` and `K` does not depend on `g`. With `ρ = α` this gives
`limsup |B_g(0, y) - α(y)| / |y| ≤ K (ε + ‖α - β‖)`, the angular width `ε` being `O(δ)`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.R418.Squeeze

open Trap Crossing

variable {μ : PlaneNorm} {ω : Config} {F : Frame} {m δ κ : ℝ} {α β : Plane →L[ℝ] ℝ}
  {A B : ℤ × ℤ → ℕ → ℤ × ℤ} {bA bB : ℤ × ℤ → ℤ × ℤ → ℝ}

/-- The vertical move into the exterior. -/
theorem exists_ext_near (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1 / 2) (y : ℤ × ℤ) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∃ v : ℤ × ℤ, Ext F m δ κ σ v ∧
      ‖toPlane (y - v)‖ ≤ 4 * (δ + κ) * ‖toPlane y‖ + 1 := by
  set s : ℝ := ((F.R y).1 : ℝ)
  set t : ℝ := ((F.R y).2 : ℝ)
  obtain ⟨σ, hσ, hσt⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ (σ : ℝ) * (t - m * s) = |t - m * s| := by
    by_cases h : 0 ≤ t - m * s
    · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h]; simp⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg (by linarith)]; simp⟩
  set L : ℕ := ⌈2 * (δ + κ) * fnorm F y⌉₊
  have hL1 : 2 * (δ + κ) * fnorm F y ≤ L := Nat.le_ceil _
  have hL2 : (L : ℝ) < 2 * (δ + κ) * fnorm F y + 1 :=
    Nat.ceil_lt_add_one (by have := fnorm_nonneg F y; positivity)
  set w : ℤ × ℤ := F.R.symm (0, σ * L)
  have hRw : F.R w = (0, σ * L) := by simp [w]
  have hfw : fnorm F w = L := by
    unfold fnorm; rw [hRw]; rcases hσ with rfl | rfl <;> simp
  refine ⟨σ, hσ, y + w, ?_, ?_⟩
  · unfold Ext
    have hfv := fnorm_add_le F y w
    rw [hfw] at hfv
    rw [map_add, hRw, Prod.fst_add, Prod.snd_add]
    push_cast
    have hs : |s| ≤ fnorm F y := by unfold fnorm; have := abs_nonneg t; simp only [s]; linarith
    have hσσ : (σ : ℝ) * (σ * L) = L := by rcases hσ with rfl | rfl <;> simp
    have e : (σ : ℝ) * (t + σ * L - m * (s + 0)) = (σ : ℝ) * (t - m * s) + σ * (σ * L) := by ring
    simp only [add_zero] at e ⊢
    rw [show ((F.R y).1 : ℝ) = s from rfl, show ((F.R y).2 : ℝ) = t from rfl, e, hσσ, hσt]
    have h1 : δ * |s| ≤ δ * fnorm F y := mul_le_mul_of_nonneg_left hs hδ
    have h2 : κ * fnorm F (y + w) ≤ κ * (fnorm F y + L) := mul_le_mul_of_nonneg_left hfv hκ
    have h3 : κ * (L : ℝ) ≤ 1 / 2 * L := mul_le_mul_of_nonneg_right hκ1 (Nat.cast_nonneg L)
    have := abs_nonneg (t - m * s)
    nlinarith
  · rw [show y - (y + w) = -w by abel, toPlane_neg, norm_neg]
    have h1 := norm_le_fnorm F w
    have h2 := fnorm_le F y
    rw [hfw] at h1
    have : 2 * (δ + κ) * fnorm F y ≤ 2 * (δ + κ) * (2 * ‖toPlane y‖) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith

/-- **The `squeeze` lemma.** -/
theorem squeeze (hsmooth : ∀ x ≠ 0, DifferentiableAt ℝ μ.1 x)
    (hpos : ∀ e : Edge, 0 < ω e) (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    (hshape : UniformShape μ ω) (hp : Pair μ ω F m δ α β A B bA bB) (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1 / 2) (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 2) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ v, μ.1 v ≤ C * ‖v‖) (ρ : Plane →L[ℝ] ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ K, ∀ g ∈ rays ω 0, ∀ Bg : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω g Bg →
      (∀ᶠ k in atTop, InSector F (A 0) (B 0) (g k)) → ∀ y,
        |Bg 0 y - ρ (toPlane y)| ≤ (max ‖α - ρ‖ ‖β - ρ‖ * (1 + 4 * (δ + κ)) +
          (C + ‖ρ‖) * (4 * (δ + κ)) + η) * ‖toPlane y‖ + K := by
  set M := max ‖α - ρ‖ ‖β - ρ‖
  have hM0 : 0 ≤ M := le_max_of_le_left (norm_nonneg _)
  set η' := η / 11
  have hη' : 0 < η' := by positivity
  obtain ⟨KA, hKA0, hKA⟩ := exists_bound_of_tendsto hp.linA hη'
  obtain ⟨KB, hKB0, hKB⟩ := exists_bound_of_tendsto hp.linB hη'
  obtain ⟨Ks, hKs0, hKs⟩ := hshape η' hη'
  obtain ⟨R₀, hR₀⟩ := bracket hsmooth hpos hu hshape hp hδ hκ (by linarith)
  set R := max R₀ 0
  set K₁ := (C + η' + ‖ρ‖) * R + Ks
  have hK₁ : 0 ≤ K₁ := by positivity
  refine ⟨(M + 2 * η') + (C + ‖ρ‖) + KA + KB + K₁ + Ks, fun g hg Bg hBg hgin y => ?_⟩
  obtain ⟨σ, hσ, v, hext, hyv⟩ := exists_ext_near (F := F) (m := m) hδ hκ.le hκ1 y
  set D := 4 * (δ + κ) * ‖toPlane y‖ + 1
  have hnv : ‖toPlane v‖ ≤ ‖toPlane y‖ + D := by
    have : toPlane v = toPlane y - toPlane (y - v) := by rw [toPlane_sub]; abel
    rw [this]
    exact (norm_sub_le _ _).trans (by linarith)
  have hρle : ∀ z : ℤ × ℤ, |ρ (toPlane z)| ≤ ‖ρ‖ * ‖toPlane z‖ := fun z => by
    rw [← Real.norm_eq_abs]; exact ρ.le_opNorm _
  -- the estimate at `v`
  have hv : |Bg 0 v - ρ (toPlane v)| ≤ (M + η') * ‖toPlane v‖ + KA + KB + K₁ := by
    by_cases hvR : R₀ ≤ ‖toPlane v‖
    · obtain ⟨hlo, hhi⟩ := hR₀ v hvR σ hσ hext g hg Bg hBg hgin
      have hA' : |bA 0 v - ρ (toPlane v)| ≤ (M + η') * ‖toPlane v‖ + KA := by
        have h1 := hKA v
        have h2 : |(α - ρ) (toPlane v)| ≤ M * ‖toPlane v‖ :=
          (by rw [← Real.norm_eq_abs]; exact (α - ρ).le_opNorm _ : |(α - ρ) (toPlane v)| ≤
            ‖α - ρ‖ * ‖toPlane v‖).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
              (norm_nonneg _))
        rw [sub_apply] at h2
        rw [abs_le] at h1 h2 ⊢
        constructor <;> nlinarith
      have hB' : |bB 0 v - ρ (toPlane v)| ≤ (M + η') * ‖toPlane v‖ + KB := by
        have h1 := hKB v
        have h2 : |(β - ρ) (toPlane v)| ≤ M * ‖toPlane v‖ :=
          (by rw [← Real.norm_eq_abs]; exact (β - ρ).le_opNorm _ : |(β - ρ) (toPlane v)| ≤
            ‖β - ρ‖ * ‖toPlane v‖).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
              (norm_nonneg _))
        rw [sub_apply] at h2
        rw [abs_le] at h1 h2 ⊢
        constructor <;> nlinarith
      rw [abs_le] at hA' hB' ⊢
      rcases min_cases (bA 0 v) (bB 0 v) with ⟨hm, -⟩ | ⟨hm, -⟩ <;>
        rcases max_cases (bA 0 v) (bB 0 v) with ⟨hM, -⟩ | ⟨hM, -⟩ <;>
        rw [hm] at hlo <;> rw [hM] at hhi <;> constructor <;> linarith
    · push Not at hvR
      have hT := hKs 0 v
      have hd := isBusemann_abs_le hBg 0 v
      rw [toPlane_zero', sub_zero, norm_zero, zero_add] at hT
      have hμv := hC (toPlane v)
      have hρv := hρle v
      have hvR' : ‖toPlane v‖ ≤ R := hvR.le.trans (le_max_left _ _)
      have k1 : C * ‖toPlane v‖ ≤ C * R := mul_le_mul_of_nonneg_left hvR' hC0
      have k2 : η' * ‖toPlane v‖ ≤ η' * R := mul_le_mul_of_nonneg_left hvR' hη'.le
      have k3 : ‖ρ‖ * ‖toPlane v‖ ≤ ‖ρ‖ * R := mul_le_mul_of_nonneg_left hvR' (norm_nonneg _)
      have : 0 ≤ (M + η') * ‖toPlane v‖ := by positivity
      rw [abs_le] at hT hρv hd ⊢
      simp only [K₁]
      constructor <;> nlinarith
  -- moving from `v` to `y`
  have hadd := isBusemann_add hBg 0 v y
  have hdom := isBusemann_abs_le hBg v y
  have hT := hKs v y
  have hμ' : μ.1 (toPlane y - toPlane v) ≤ C * ‖toPlane (y - v)‖ := by
    rw [← toPlane_sub]; exact hC _
  have hρyv : |ρ (toPlane y) - ρ (toPlane v)| ≤ ‖ρ‖ * ‖toPlane (y - v)‖ := by
    rw [← map_sub, ← toPlane_sub]; exact hρle _
  have k1 : C * ‖toPlane (y - v)‖ ≤ C * D := mul_le_mul_of_nonneg_left hyv hC0
  have k2 : ‖ρ‖ * ‖toPlane (y - v)‖ ≤ ‖ρ‖ * D := mul_le_mul_of_nonneg_left hyv (norm_nonneg _)
  have k3 : (M + 2 * η') * ‖toPlane v‖ ≤ (M + 2 * η') * (‖toPlane y‖ + D) :=
    mul_le_mul_of_nonneg_left hnv (by positivity)
  have hδκ : δ + κ ≤ 1 := by linarith
  have hfin : |Bg 0 y - ρ (toPlane y)| ≤ (M + 2 * η') * ‖toPlane v‖ + η' * ‖toPlane y‖ +
      (C + ‖ρ‖) * D + KA + KB + K₁ + Ks := by
    rw [hadd]
    rw [abs_le] at hv hdom hT hρyv ⊢
    constructor <;> linarith
  have hD : (M + 2 * η') * (‖toPlane y‖ + D) + η' * ‖toPlane y‖ + (C + ‖ρ‖) * D =
      (M * (1 + 4 * (δ + κ)) + (C + ‖ρ‖) * (4 * (δ + κ)) + 2 * η' * (1 + 4 * (δ + κ)) + η') *
        ‖toPlane y‖ + ((M + 2 * η') + (C + ‖ρ‖)) := by
    simp only [D]; ring
  have hηeq : η = 11 * η' := by simp only [η']; ring
  have k5 : 2 * η' * (1 + 4 * (δ + κ)) * ‖toPlane y‖ + η' * ‖toPlane y‖ ≤
      η * ‖toPlane y‖ := by
    rw [hηeq]
    have hy0 := norm_nonneg (toPlane y)
    have : 2 * η' * (1 + 4 * (δ + κ)) ≤ 2 * η' * 5 := by nlinarith
    nlinarith
  linarith

end AhlbergHoffman.R418.Squeeze
