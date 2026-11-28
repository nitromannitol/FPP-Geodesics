/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part2.GainBoundAux

/-!
# Helpers for the gain bound: Busemann labels under a finite modification, and uniqueness of labels
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace AhlbergHoffman.Bigeo.Part2

/-- **Labels survive a finite modification** (`h05` is the statement of `abs_passageTime_sub_le_of_finite`): if `ω, ω'` differ only on
the finite edge set `F`, `g` is a ray of `ω'` and the Busemann function of `g` in `ω` is linear to `ρ`, then
so is the one in `ω'`. -/
theorem busemannLinearTo_of_finite_modification
    (h05 : ∀ (ω ω' : Config) (F : Finset Edge), (∀ e ∉ F, ω' e = ω e) → ∀ x y : ℤ × ℤ,
      |(passageTime ω' x y : ℝ) - passageTime ω x y| ≤ ∑ e ∈ F, |(ω' e : ℝ) - ω e|)
    (ω ω' : Config) (F : Finset Edge) (hF : ∀ e ∉ F, ω' e = ω e) {g : ℕ → ℤ × ℤ}
    (hg' : IsRay ω' g) {ρ : Plane →L[ℝ] ℝ} (h : BusemannLinearTo ω g ρ) :
    BusemannLinearTo ω' g ρ := by
  obtain ⟨B, hB, hlin⟩ := h
  obtain ⟨B', hB'⟩ := R418.exists_isBusemann ω' hg'
  set K : ℝ := ∑ e ∈ F, |(ω' e : ℝ) - ω e| with hK
  have hBB : ∀ x z, |B' x z - B x z| ≤ 2 * K := fun x z => by
    have ht := ((hB' x z).sub (hB x z)).abs
    refine le_of_tendsto' ht fun n => ?_
    have h1 := h05 ω ω' F hF x (g n)
    have h2 := h05 ω ω' F hF z (g n)
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  refine ⟨B', hB', ?_⟩
  have hg : Tendsto (fun y : ℤ × ℤ => (2 * K) / ‖toPlane y‖) cofinite (𝓝 0) :=
    tendsto_const_nhds.div_atTop Shape.tendsto_norm_toPlane_cofinite
  have hsum := hlin.add hg
  rw [add_zero] at hsum
  refine squeeze_zero (fun y => by positivity) (fun y => ?_) hsum
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  have := hBB 0 y
  calc |B' 0 y - ρ (toPlane y)| = |(B' 0 y - B 0 y) + (B 0 y - ρ (toPlane y))| := by ring_nf
    _ ≤ |B' 0 y - B 0 y| + |B 0 y - ρ (toPlane y)| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- **A ray has at most one linear label.** -/
theorem eq_of_busemannLinearTo_same {ω : Config} {g : ℕ → ℤ × ℤ} {ρ ρ' : Plane →L[ℝ] ℝ}
    (h : BusemannLinearTo ω g ρ) (h' : BusemannLinearTo ω g ρ') : ρ = ρ' := by
  obtain ⟨B, hB, hl⟩ := h
  obtain ⟨B', hB', hl'⟩ := h'
  have hBB : B' = B := funext fun x => funext fun y => tendsto_nhds_unique (hB' x y) (hB x y)
  subst hBB
  set φ : Plane →L[ℝ] ℝ := ρ - ρ' with hφ
  have hf : Tendsto (fun y : ℤ × ℤ => |φ (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0) := by
    refine squeeze_zero (fun y => by positivity) (fun y => ?_) (by simpa using hl.add hl')
    · rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
      calc |φ (toPlane y)| = |(B' 0 y - ρ' (toPlane y)) - (B' 0 y - ρ (toPlane y))| := by
            simp only [hφ, sub_apply]; ring_nf
        _ ≤ _ := by
            refine (abs_sub _ _).trans ?_
            rw [abs_sub_comm (B' 0 y) (ρ (toPlane y))]
            linarith
  have hz : ∀ z : ℤ × ℤ, z ≠ 0 → φ (toPlane z) = 0 := by
    intro z hz0
    have hinj : Function.Injective fun n : ℕ => n • z := by
      intro m n hmn
      have h1 : (m : ℤ) * z.1 = n * z.1 := by simpa using congrArg Prod.fst hmn
      have h2 : (m : ℤ) * z.2 = n * z.2 := by simpa using congrArg Prod.snd hmn
      by_contra hne
      have : (m : ℤ) ≠ n := by exact_mod_cast hne
      have h3 : z.1 = 0 := by
        by_contra h; exact this (mul_right_cancel₀ h h1)
      have h4 : z.2 = 0 := by
        by_contra h; exact this (mul_right_cancel₀ h h2)
      exact hz0 (Prod.ext h3 h4)
    have ht : Tendsto (fun n : ℕ => n • z) atTop cofinite := by
      rw [← Nat.cofinite_eq_atTop]; exact hinj.tendsto_cofinite
    have hn0 : ‖toPlane z‖ ≠ 0 := by
      intro h0
      have := norm_eq_zero.1 h0
      apply hz0
      have h1 := congrArg (fun v : Plane => v 0) this
      have h2 := congrArg (fun v : Plane => v 1) this
      simp [toPlane] at h1 h2
      exact Prod.ext h1 h2
    have hc : ∀ᶠ n : ℕ in atTop, |φ (toPlane (n • z))| / ‖toPlane (n • z)‖ =
        |φ (toPlane z)| / ‖toPlane z‖ := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have e : toPlane (n • z) = (n : ℝ) • toPlane z := by
        ext i; fin_cases i <;> simp [toPlane]
      rw [e, map_smul, norm_smul, smul_eq_mul, abs_mul, Real.norm_natCast, Nat.abs_cast]
      have : (n : ℝ) ≠ 0 := by positivity
      field_simp
    have := tendsto_nhds_unique_of_eventuallyEq (hf.comp ht) tendsto_const_nhds
      (hc.mono fun n hn => hn)
    have h0 : |φ (toPlane z)| / ‖toPlane z‖ = 0 := this.symm
    rcases div_eq_zero_iff.1 h0 with h | h
    · exact abs_eq_zero.1 h
    · exact absurd h hn0
  ext x
  have hx : x = (x 0) • toPlane (1, 0) + (x 1) • toPlane (0, 1) := by
    ext i; fin_cases i <;> simp [toPlane]
  have h1 := hz (1, 0) (by simp)
  have h2 := hz (0, 1) (by simp)
  have : φ x = 0 := by
    rw [hx, map_add, map_smul, map_smul, h1, h2]; simp
  simpa [hφ, sub_eq_zero] using this

end AhlbergHoffman.Bigeo.Part2
