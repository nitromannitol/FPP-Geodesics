/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core.Chart
public import AhlbergHoffman.Infra.Convex.Chart

/-!
# Countable chart cover: the order coordinate controls the norm (P1-24)

Near a label `ρ` with singleton contact arc `{d}` and `d₂ > 0`, every supporting functional of the open
upper arc whose order coordinate `ρ'(e₁)` is close to `ρ(e₁)` is close to `ρ` in norm.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Bigeo.Part1

open AhlbergHoffman

theorem frame_inner_swap (F : R418.Frame) : inner ℝ F.e₂ F.e₁ = (0 : ℝ) := by
  rw [real_inner_comm]
  exact (R418.orthonormal_pair_iff.1 F.orth).2.2

theorem frame_sq_sum (F : R418.Frame) (d : Plane) (hd : ‖d‖ = 1) :
    inner ℝ F.e₁ d ^ 2 + inner ℝ F.e₂ d ^ 2 = 1 := by
  have h := Convex.frame_apply F.orth (innerSL ℝ d) d
  simp only [innerSL_apply_apply] at h
  rw [real_inner_self_eq_norm_sq, hd, real_inner_comm F.e₁ d, real_inner_comm F.e₂ d] at h
  nlinarith

theorem abs_inner_le (F : R418.Frame) (x : Plane) : |inner ℝ F.e₁ x| ≤ ‖x‖ ∧
    |inner ℝ F.e₂ x| ≤ ‖x‖ := by
  constructor
  · simpa [F.norm_e₁] using abs_real_inner_le_norm F.e₁ x
  · simpa [F.norm_e₂] using abs_real_inner_le_norm F.e₂ x

theorem norm_sub_le_of_coords (F : R418.Frame) (ρ' ρ : Plane →L[ℝ] ℝ) :
    ‖ρ' - ρ‖ ≤ |ρ' F.e₁ - ρ F.e₁| + |ρ' F.e₂ - ρ F.e₂| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have h1 := Convex.frame_apply F.orth ρ' x
  have h2 := Convex.frame_apply F.orth ρ x
  have hx : (ρ' - ρ) x = inner ℝ F.e₁ x * (ρ' F.e₁ - ρ F.e₁) +
      inner ℝ F.e₂ x * (ρ' F.e₂ - ρ F.e₂) := by
    simp only [sub_apply]
    rw [h1, h2]; ring
  rw [hx, Real.norm_eq_abs]
  obtain ⟨a1, a2⟩ := abs_inner_le F x
  calc _ ≤ |inner ℝ F.e₁ x * (ρ' F.e₁ - ρ F.e₁)| + |inner ℝ F.e₂ x * (ρ' F.e₂ - ρ F.e₂)| :=
        abs_add_le _ _
    _ = |inner ℝ F.e₁ x| * |ρ' F.e₁ - ρ F.e₁| + |inner ℝ F.e₂ x| * |ρ' F.e₂ - ρ F.e₂| := by
        rw [abs_mul, abs_mul]
    _ ≤ _ := by
        have := abs_nonneg (ρ' F.e₁ - ρ F.e₁)
        have := abs_nonneg (ρ' F.e₂ - ρ F.e₂)
        nlinarith [mul_le_mul_of_nonneg_right a1 (abs_nonneg (ρ' F.e₁ - ρ F.e₁)),
          mul_le_mul_of_nonneg_right a2 (abs_nonneg (ρ' F.e₂ - ρ F.e₂))]

/-- A supporting functional is dominated by the norm. -/
theorem le_of_isSupporting (μ : PlaneNorm) {σ : Plane →L[ℝ] ℝ} (hσ : IsSupporting μ σ) (q : Plane) :
    σ q ≤ μ.1 q := Convex.IsSupporting.le μ.2 hσ q

/-- The strict gap `|ρ(e₁)| < μ(e₁)` for a label with singleton contact arc not containing `±e₁`. -/
theorem abs_r_lt (μ : PlaneNorm) (F : R418.Frame) (ρ : Plane →L[ℝ] ℝ) (hρ : IsSupporting μ ρ)
    (d : Plane) (hd : contactArc μ ρ = {d}) (hd2 : 0 < inner ℝ F.e₂ d) :
    |ρ F.e₁| < μ.1 F.e₁ := by
  have h1 : ρ F.e₁ < μ.1 F.e₁ := by
    refine lt_of_le_of_ne (le_of_isSupporting μ hρ _) fun h => ?_
    have hm : F.e₁ ∈ contactArc μ ρ := ⟨F.norm_e₁, h.symm⟩
    rw [hd, mem_singleton_iff] at hm
    rw [← hm, frame_inner_swap] at hd2
    exact lt_irrefl _ hd2
  have h2 : -ρ F.e₁ < μ.1 F.e₁ := by
    refine lt_of_le_of_ne ?_ fun h => ?_
    · have := le_of_isSupporting μ hρ (-F.e₁)
      rwa [map_neg ρ, map_neg_eq_map μ.1] at this
    · have hm : -F.e₁ ∈ contactArc μ ρ := by
        refine ⟨by rw [norm_neg, F.norm_e₁], ?_⟩
        rw [map_neg ρ, map_neg_eq_map μ.1]
        exact h.symm
      rw [hd, mem_singleton_iff] at hm
      rw [← hm, inner_neg_right, frame_inner_swap, neg_zero] at hd2
      exact lt_irrefl _ hd2
  exact abs_lt.2 ⟨by linarith, h1⟩

theorem lower_bound_aux {a b r r' t t' m₁ m₂ δ η μd : ℝ} (hb : 0 < b) (hsq : a ^ 2 + b ^ 2 = 1)
    (hδ : 0 < δ) (hη : 0 < η) (hg0 : 0 < m₁ - |r|) (hm₂ : 0 ≤ m₂) (hη3 : η ≤ (m₁ - |r|) / 2)
    (hη4 : η ≤ δ / 8) (hη6 : η * (8 * m₂ + 1) ≤ (m₁ - |r|) * (δ / 4)) (hrr : |r' - r| < η)
    (ht' : |t'| ≤ m₂) (hcon : t' < t - δ / 4) (h2 : a * r + b * t ≤ a * r' + b * t')
    (hμlow : |a| * m₁ ≤ μd + b * m₂) (hμeq : μd = a * r' + b * t') : False := by
  have hκ : 0 < δ / 4 := by positivity
  have ha1 : |a| ≤ 1 := by
    have : |a| ^ 2 ≤ 1 := by rw [sq_abs]; nlinarith [sq_nonneg b]
    nlinarith [abs_nonneg a]
  have hb_lt : b * (δ / 4) < η := by
    have h3 : b * (t - t') ≤ |a| * η := by
      have : b * (t - t') ≤ a * (r' - r) := by linarith
      calc _ ≤ a * (r' - r) := this
        _ ≤ |a * (r' - r)| := le_abs_self _
        _ = |a| * |r' - r| := abs_mul _ _
        _ ≤ |a| * η := mul_le_mul_of_nonneg_left hrr.le (abs_nonneg _)
    have h4 : b * (δ / 4) < b * (t - t') := mul_lt_mul_of_pos_left (by linarith) hb
    have h5 : |a| * η ≤ 1 * η := mul_le_mul_of_nonneg_right ha1 hη.le
    linarith
  have hb_small : b < 1 / 2 := by
    by_contra hb2
    push Not at hb2
    have := mul_le_mul_of_nonneg_right hb2 hκ.le
    linarith
  have ha_big : 1 / 2 < |a| := by
    by_contra hcon2
    push Not at hcon2
    have h0 := abs_nonneg a
    have h1 : |a| ^ 2 ≤ 1 / 4 := by nlinarith
    have h2 : a ^ 2 = |a| ^ 2 := (sq_abs a).symm
    have h3 : b ^ 2 < 1 / 4 := by nlinarith
    nlinarith
  have hμup : μd ≤ |a| * (|r| + η) + b * m₂ := by
    rw [hμeq]
    have h6 : a * r' ≤ |a| * (|r| + η) := by
      calc a * r' ≤ |a * r'| := le_abs_self _
        _ = |a| * |r'| := abs_mul _ _
        _ ≤ |a| * (|r| + η) := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            have : |r'| ≤ |r| + |r' - r| := by
              calc |r'| = |r + (r' - r)| := by ring_nf
                _ ≤ _ := abs_add_le _ _
            linarith
    have h7 : b * t' ≤ b * m₂ := mul_le_mul_of_nonneg_left (le_of_abs_le ht') hb.le
    linarith
  have hfin : |a| * (m₁ - |r|) ≤ 2 * (b * m₂) + |a| * η := by linarith
  have h8 : |a| * η ≤ |a| * ((m₁ - |r|) / 2) := mul_le_mul_of_nonneg_left hη3 (abs_nonneg a)
  have h9' : (1 / 2) * (m₁ - |r|) < |a| * (m₁ - |r|) := mul_lt_mul_of_pos_right ha_big hg0
  have h9 : m₁ - |r| < 8 * (b * m₂) := by linarith
  have h10 : (m₁ - |r|) * (δ / 4) < 8 * (b * m₂) * (δ / 4) := mul_lt_mul_of_pos_right h9 hκ
  have h11 : 8 * m₂ * (b * (δ / 4)) ≤ 8 * m₂ * η :=
    mul_le_mul_of_nonneg_left hb_lt.le (by positivity)
  linarith

theorem norm_sub_lt_of_r_close (μ : PlaneNorm) (F : R418.Frame) (ρ : Plane →L[ℝ] ℝ)
    (hρ : IsSupporting μ ρ) (d : Plane) (hd : contactArc μ ρ = {d}) (hd2 : 0 < inner ℝ F.e₂ d)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ ρ' : Plane →L[ℝ] ℝ, IsSupporting μ ρ' →
      (∃ d' ∈ contactArc μ ρ', 0 < inner ℝ F.e₂ d') → |ρ' F.e₁ - ρ F.e₁| < η →
        ‖ρ' - ρ‖ < δ := by
  have hgap := abs_r_lt μ F ρ hρ d hd hd2
  have hdmem : d ∈ contactArc μ ρ := by rw [hd]; exact mem_singleton d
  have hρd : μ.1 d = ρ d := hdmem.2
  set β := inner ℝ F.e₂ d with hβ
  set g := μ.1 F.e₁ - |ρ F.e₁| with hg
  set m₂ := μ.1 F.e₂ with hm₂
  have hm₂0 : 0 ≤ m₂ := apply_nonneg _ _
  have hg0 : 0 < g := sub_pos.2 hgap
  have hκ : 0 < δ / 4 := by positivity
  have hD : 0 < g * (δ / 4) / (8 * m₂ + 1) := by positivity
  refine ⟨min (min (δ / 4) (β * δ / 4)) (min (g / 2) (min (δ / 8) (g * (δ / 4) / (8 * m₂ + 1)))),
    lt_min (lt_min hκ (by positivity)) (lt_min (by positivity) (lt_min (by positivity) hD)), ?_⟩
  intro ρ' hρ' ⟨d', hd', hd'2⟩ hη
  set η := min (min (δ / 4) (β * δ / 4)) (min (g / 2) (min (δ / 8) (g * (δ / 4) / (8 * m₂ + 1))))
    with hηdef
  have hη1 : η ≤ δ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ β * δ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : η ≤ g / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη4 : η ≤ δ / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη5 : η ≤ g * (δ / 4) / (8 * m₂ + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [abs_lt] at hη
  set r := ρ F.e₁ with hr
  set t := ρ F.e₂ with ht
  set r' := ρ' F.e₁ with hr'
  set t' := ρ' F.e₂ with ht'
  have hρ'dom := le_of_isSupporting μ hρ'
  have ht'abs : |t'| ≤ m₂ := by
    rw [abs_le]
    refine ⟨?_, hρ'dom _⟩
    have := hρ'dom (-F.e₂)
    rwa [map_neg ρ', map_neg_eq_map μ.1, neg_le] at this
  -- upper bound for t'
  have hup : t' - t ≤ δ / 4 := by
    have h1 := hρ'dom d
    rw [hρd] at h1
    have e1 := Convex.frame_apply F.orth ρ' d
    have e2 := Convex.frame_apply F.orth ρ d
    have hα : |inner ℝ F.e₁ d| ≤ 1 := by simpa [hdmem.1] using (abs_inner_le F d).1
    have hmain : β * (t' - t) ≤ η := by
      have : -(inner ℝ F.e₁ d * (r' - r)) ≤ η := by
        calc _ ≤ |inner ℝ F.e₁ d * (r' - r)| := neg_le_abs _
          _ = |inner ℝ F.e₁ d| * |r' - r| := abs_mul _ _
          _ ≤ 1 * η := mul_le_mul hα (abs_lt.2 hη).le (abs_nonneg _) zero_le_one
          _ = η := one_mul _
      rw [e1, e2] at h1
      linarith
    have : β * (t' - t) ≤ β * (δ / 4) := by linarith
    exact le_of_mul_le_mul_left this hd2
  -- lower bound for t'
  have hηpos : 0 < η := lt_min (lt_min hκ (by positivity)) (lt_min (by positivity)
    (lt_min (by positivity) hD))
  have hη6 : η * (8 * m₂ + 1) ≤ g * (δ / 4) := by
    have := mul_le_mul_of_nonneg_right hη5 (by positivity : (0 : ℝ) ≤ 8 * m₂ + 1)
    rwa [div_mul_cancel₀ _ (by positivity)] at this
  have hlow : t - δ / 4 ≤ t' := by
    by_contra hcon
    push Not at hcon
    have hsq := frame_sq_sum F d' hd'.1
    have hρ'd' : μ.1 d' = ρ' d' := hd'.2
    have e1 := Convex.frame_apply F.orth ρ' d'
    have e2 := Convex.frame_apply F.orth ρ d'
    have h2 := le_of_isSupporting μ hρ d'
    rw [hρ'd', e1, e2] at h2
    have hd'dec := Convex.frame_expand F.orth d'
    have hμlow : |inner ℝ F.e₁ d'| * μ.1 F.e₁ ≤ μ.1 d' + inner ℝ F.e₂ d' * m₂ := by
      have h5 : μ.1 (inner ℝ F.e₁ d' • F.e₁) ≤ μ.1 d' + μ.1 ((-inner ℝ F.e₂ d') • F.e₂) := by
        have : inner ℝ F.e₁ d' • F.e₁ = d' + (-inner ℝ F.e₂ d') • F.e₂ := by
          rw [neg_smul, ← sub_eq_add_neg]
          exact ((sub_eq_iff_eq_add).2 hd'dec).symm
        rw [this]
        exact map_add_le_add _ _ _
      rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
        abs_of_pos hd'2] at h5
      linarith
    exact lower_bound_aux hd'2 hsq hδ hηpos hg0 hm₂0 hη3 hη4 hη6 (abs_lt.2 hη) ht'abs hcon h2 hμlow
      (by rw [hρ'd', e1])
  -- conclude
  have hr_abs : |r' - r| < δ / 4 := by linarith [abs_lt.2 hη]
  have ht_abs : |t' - t| ≤ δ / 4 := abs_le.2 ⟨by linarith, hup⟩
  calc ‖ρ' - ρ‖ ≤ |r' - r| + |t' - t| := norm_sub_le_of_coords F ρ' ρ
    _ < δ := by linarith

end AhlbergHoffman.Bigeo.Part1
