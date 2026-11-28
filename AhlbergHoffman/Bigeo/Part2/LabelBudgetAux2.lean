/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.R418.Rayb.Cocycle

/-!
# Label budget helpers: Busemann functions along the horizontal sites

`toPlane (J.site k) = k • e₁`, hence `ρ (toPlane (J.site k)) = k * r(ρ)`, and a Busemann function linear to `ρ`
satisfies `B(0, k_m) = m l r(ρ) + o(m)` along the sites `k_m = (m l, 0)` (the canonical family of rays).
-/

@[expose] public section

open Filter AhlbergHoffman AhlbergHoffman.R418 AhlbergHoffman.Bigeo

namespace AhlbergHoffman.Bigeo.Part2.LabelBudget

theorem frame_expand (F : Frame) (v : Plane) :
    v = (inner ℝ F.e₁ v) • F.e₁ + (inner ℝ F.e₂ v) • F.e₂ := by
  have hli := F.orth.linearIndependent
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range ![F.e₁, F.e₂]) :=
    (hli.span_eq_top_of_card_eq_finrank (by simp [Plane, finrank_euclideanSpace])).ge
  let bs := OrthonormalBasis.mk F.orth hsp
  have := bs.sum_repr' v
  simpa [Fin.sum_univ_two, bs, real_inner_comm] using this.symm

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀)

theorem toPlane_site (k : ℤ) : toPlane (J.site k) = (k : ℝ) • J.F.e₁ := by
  have h1 : inner ℝ J.F.e₁ (toPlane (J.site k)) = (k : ℝ) := by
    rw [← J.F.fst_eq]
    have := J.x1_site k
    unfold Chart.x1 at this
    simp [this]
  have h2 : inner ℝ J.F.e₂ (toPlane (J.site k)) = 0 := by
    rw [← J.F.snd_eq]
    have := J.x2_site k
    unfold Chart.x2 at this
    simp [this]
  conv_lhs => rw [frame_expand J.F (toPlane (J.site k))]
  rw [h1, h2, zero_smul, add_zero]

theorem apply_toPlane_site (ρ : Plane →L[ℝ] ℝ) (k : ℤ) :
    ρ (toPlane (J.site k)) = (k : ℝ) * J.r ρ := by
  rw [toPlane_site, map_smul, smul_eq_mul]
  rfl

theorem norm_toPlane_site (k : ℤ) : ‖toPlane (J.site k)‖ = |(k : ℝ)| := by
  rw [toPlane_site, norm_smul]
  simp [Real.norm_eq_abs, show ‖J.F.e₁‖ = 1 by simpa using J.F.orth.1 0]

theorem site_injective : Function.Injective J.site := by
  intro a b h
  have := J.F.R.symm.injective h
  simpa using this

/-- A Busemann function linear to `ρ` along the sites `k_m = (m l, 0)`. -/
theorem busemann_site {ω : Config} {g : ℕ → ℤ × ℤ} {ρ : Plane →L[ℝ] ℝ}
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω g B) (hl : BusemannLinearTo ω g ρ) (l : ℕ)
    (hl1 : 1 ≤ l) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      |B 0 (J.site ((m : ℤ) * l)) - (m : ℝ) * l * J.r ρ| ≤ ε * m := by
  obtain ⟨B', hB', ht⟩ := hl
  have hBB : B = B' := isBusemann_unique hB hB'
  subst hBB
  have hinj : Function.Injective fun m : ℕ => J.site ((m : ℤ) * l) := by
    intro a b h
    have := site_injective J h
    have hl0 : (l : ℤ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
    have := mul_right_cancel₀ hl0 this
    exact_mod_cast this
  have ht' := ht.comp hinj.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at ht'
  have hlpos : (0 : ℝ) < l := by exact_mod_cast hl1
  have hev := ht'.eventually (gt_mem_nhds (show (0 : ℝ) < ε / l by positivity))
  filter_upwards [hev, eventually_gt_atTop 0] with m hm hm0
  simp only [Function.comp_apply] at hm
  rw [apply_toPlane_site, norm_toPlane_site] at hm
  have hpos : (0 : ℝ) < m := by exact_mod_cast hm0
  have habs : |(((m : ℤ) * l : ℤ) : ℝ)| = m * l := by
    push_cast
    exact abs_of_nonneg (by positivity)
  rw [habs] at hm
  have e1 : (((m : ℤ) * l : ℤ) : ℝ) * J.r ρ = (m : ℝ) * l * J.r ρ := by push_cast; ring
  rw [e1, div_lt_iff₀ (by positivity)] at hm
  have : ε / l * (m * l) = ε * m := by field_simp
  linarith
end AhlbergHoffman.Bigeo.Part2.LabelBudget
