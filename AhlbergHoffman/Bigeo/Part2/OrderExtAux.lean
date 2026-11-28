/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Infra.Convex.Chart

/-!
# Helpers: strictly upper labels

In a frame `(e₁, e₂)`, a supporting functional `ρ` all of whose contact directions have positive
`e₂`-component ("strictly upper") is characterised by `ρ ∈ upperDual` and `|ρ e₁| < μ e₁`.
-/

@[expose] public section

open Set Filter Topology Metric

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm}

local notation "⟪" a ", " b "⟫" => (inner ℝ a b : ℝ)

theorem mu_neg (x : Plane) : μ.1 (-x) = μ.1 x := map_neg_eq_map μ.1 x

/-- A nonzero horizontal vector at which `ρ` meets `μ` forces `ρ e₁ = ± μ e₁`. -/
theorem horiz_of_contact (F : R418.Frame) {ρ : Plane →L[ℝ] ℝ} {v : Plane} (hv : μ.1 v = ρ v)
    (hv0 : v ≠ 0) (hv2 : ⟪F.e₂, v⟫ = 0) : ρ F.e₁ = μ.1 F.e₁ ∨ ρ F.e₁ = -μ.1 F.e₁ := by
  have hexp := Convex.frame_expand F.orth v
  rw [hv2, zero_smul, add_zero] at hexp
  set l := ⟪F.e₁, v⟫ with hl
  have hl0 : l ≠ 0 := by
    intro h; rw [h, zero_smul] at hexp; exact hv0 hexp
  have h1 : μ.1 v = |l| * μ.1 F.e₁ := by
    rw [hexp]; simp only [map_smul_eq_mul, Real.norm_eq_abs]
  have h2 : ρ v = l * ρ F.e₁ := by
    conv_lhs => rw [hexp]
    simp
  rw [h1, h2] at hv
  rcases lt_or_gt_of_ne hl0 with hneg | hpos
  · right
    rw [abs_of_neg hneg] at hv
    have : l * ρ F.e₁ = l * (-μ.1 F.e₁) := by linarith
    exact (mul_left_cancel₀ hl0 this).symm.symm
  · left
    rw [abs_of_pos hpos] at hv
    exact (mul_left_cancel₀ hl0.symm.symm hv).symm

theorem cone_contact {ρ : Plane →L[ℝ] ℝ} (hρ : IsSupporting μ ρ) {d d' : Plane} (hd : μ.1 d = ρ d)
    (hd' : μ.1 d' = ρ d') {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    μ.1 (a • d + b • d') = ρ (a • d + b • d') := by
  have hle := Convex.IsSupporting.le μ.2 hρ (a • d + b • d')
  have h1 : μ.1 (a • d + b • d') ≤ a * μ.1 d + b * μ.1 d' := by
    refine (map_add_le_add μ.1 _ _).trans ?_
    simp only [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]; exact le_rfl
  have h2 : ρ (a • d + b • d') = a * μ.1 d + b * μ.1 d' := by
    simp [hd, hd']
  linarith

/-- Contact directions on both sides of the horizontal force `ρ e₁ = ± μ e₁`. -/
theorem horiz_of_two_contacts (F : R418.Frame) {ρ : Plane →L[ℝ] ℝ} (hρ : IsSupporting μ ρ) {d d' : Plane}
    (hd : d ∈ contactArc μ ρ) (hd' : d' ∈ contactArc μ ρ) (h1 : ⟪F.e₂, d⟫ ≤ 0) (h2 : 0 ≤ ⟪F.e₂, d'⟫) :
    ρ F.e₁ = μ.1 F.e₁ ∨ ρ F.e₁ = -μ.1 F.e₁ := by
  have hd0 : d ≠ 0 := by rintro rfl; simp [contactArc] at hd
  have hd'0 : d' ≠ 0 := by rintro rfl; simp [contactArc] at hd'
  rcases eq_or_lt_of_le h1 with h1' | h1'
  · exact horiz_of_contact F hd.2 hd0 h1'
  rcases eq_or_lt_of_le h2 with h2' | h2'
  · exact horiz_of_contact F hd'.2 hd'0 h2'.symm
  set x := ⟪F.e₂, d⟫ with hx
  set y := ⟪F.e₂, d'⟫ with hy
  have hv2 : ⟪F.e₂, y • d + (-x) • d'⟫ = 0 := by
    simp only [inner_add_right, real_inner_smul_right]; rw [← hx, ← hy]; ring
  have hvc := cone_contact hρ hd.2 hd'.2 (a := y) (b := -x) h2'.le (by linarith)
  by_cases hv0 : y • d + (-x) • d' = 0
  · exfalso
    have hn : y = -x := by
      have := congrArg (fun v => ⟪F.e₂, v⟫) hv0
      simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at this
      rw [← hx, ← hy] at this
      have h3 : y • d = x • d' := by
        rw [add_eq_zero_iff_eq_neg] at hv0
        rw [hv0]; simp
      have h4 := congrArg norm h3
      rw [norm_smul, norm_smul, hd.1, hd'.1, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one] at h4
      rw [abs_of_pos h2', abs_of_neg h1'] at h4
      linarith
    have hdd : d' = -d := by
      have : y • (d + d') = 0 := by
        rw [smul_add]; rw [← hn] at hv0; exact hv0
      have := (smul_eq_zero.1 this).resolve_left h2'.ne'
      exact eq_neg_of_add_eq_zero_right this
    have h5 : μ.1 d = ρ d := hd.2
    have h6 : μ.1 d' = ρ d' := hd'.2
    rw [hdd, mu_neg, map_neg] at h6
    have : μ.1 d = 0 := by linarith
    exact hd0 (μ.2 d this)
  · exact horiz_of_contact F hvc hv0 hv2

/-- A label in the open upper half circle strictly between the horizontal extremes is strictly upper. -/
theorem all_up_of_mem {F : R418.Frame} {ρ : Plane →L[ℝ] ℝ} (hρ : IsSupporting μ ρ)
    (hup : ∃ d ∈ contactArc μ ρ, 0 < ⟪F.e₂, d⟫) (h1 : -μ.1 F.e₁ < ρ F.e₁) (h2 : ρ F.e₁ < μ.1 F.e₁) :
    ∀ d ∈ contactArc μ ρ, 0 < ⟪F.e₂, d⟫ := by
  intro d hd
  by_contra hneg
  obtain ⟨d', hd', hpos⟩ := hup
  rcases horiz_of_two_contacts F hρ hd hd' (not_lt.1 hneg) hpos.le with h | h <;> linarith

theorem mem_Ioo_of_all_up {F : R418.Frame} {ρ : Plane →L[ℝ] ℝ} (hρ : IsSupporting μ ρ)
    (hall : ∀ d ∈ contactArc μ ρ, 0 < ⟪F.e₂, d⟫) : -μ.1 F.e₁ < ρ F.e₁ ∧ ρ F.e₁ < μ.1 F.e₁ := by
  have hle := Convex.IsSupporting.le μ.2 hρ F.e₁
  have hle' := Convex.IsSupporting.le μ.2 hρ (-F.e₁)
  rw [map_neg, mu_neg] at hle'
  have he : ‖F.e₁‖ = 1 := Convex.frame_norm_fst F.orth
  have h12 : ⟪F.e₂, F.e₁⟫ = 0 := by rw [real_inner_comm]; exact Convex.frame_inner F.orth
  refine ⟨lt_of_le_of_ne (by linarith) ?_, lt_of_le_of_ne hle ?_⟩
  · intro h
    have hc : -F.e₁ ∈ contactArc μ ρ := ⟨by simpa using he, by rw [mu_neg, map_neg]; linarith⟩
    have := hall _ hc
    rw [inner_neg_right, h12] at this; simp at this
  · intro h
    have hc : F.e₁ ∈ contactArc μ ρ := ⟨he, h.symm⟩
    have := hall _ hc
    rw [h12] at this; simp at this

end AhlbergHoffman.Bigeo.Part2
