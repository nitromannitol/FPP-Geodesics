/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Auxiliary facts for the coarea step on one bond

Real-variable form of the per-bond identity `∫₀¹ (Ã - t₀) dJ̃ = ∫_{J x}^{J y} (min(...) - t₀) ds`.
Each bond interpolation `bondPath fx fy D` has slope `-D` before its kink `(fx - fy + D) / (2 D)` and slope
`D` after it. The difference `J̃ = φ̃_b - φ̃_a` has slope `2 D` between the kinks of `b` and `a` (when the
kink of `b` comes first) and slope `-2 D` between the kinks of `a` and `b` (otherwise), and is flat elsewhere.
On the interval between the kinks the integrand is an affine change of variable `s = J̃(τ)` away from the
integrand of the right side, whatever the third potential does.
-/

public section

open MeasureTheory Set Filter Topology

namespace AhlbergHoffman.A2.Faces

/-- Before its kink the bond interpolation is the first affine branch. -/
theorem coareaPath_bondPath_left {fx fy D τ : ℝ} (hD : 0 < D)
    (hτ : τ ≤ (fx - fy + D) / (2 * D)) : bondPath fx fy D τ = fx - τ * D := by
  unfold bondPath
  apply max_eq_left
  rw [le_div_iff₀ (by positivity)] at hτ
  linarith

/-- After its kink the bond interpolation is the second affine branch. -/
theorem coareaPath_bondPath_right {fx fy D τ : ℝ} (hD : 0 < D)
    (hτ : (fx - fy + D) / (2 * D) ≤ τ) : bondPath fx fy D τ = fy + τ * D - D := by
  unfold bondPath
  apply max_eq_right
  rw [div_le_iff₀ (by positivity)] at hτ
  linarith

/-- Away from its kink the bond interpolation is differentiable with slope `-D` before the kink and `D` after
it. -/
theorem coareaPath_hasDerivAt {fx fy D τ : ℝ} (hD : 0 < D)
    (hτ : τ ≠ (fx - fy + D) / (2 * D)) :
    HasDerivAt (bondPath fx fy D) (if τ < (fx - fy + D) / (2 * D) then -D else D) τ := by
  rcases lt_or_gt_of_ne hτ with h | h
  · rw [ite_eq_left h]
    have h1 : HasDerivAt (fun τ : ℝ => fx - τ * D) (-D) τ := by
      simpa using ((hasDerivAt_id τ).mul_const D).const_sub fx
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with u hu using coareaPath_bondPath_left hD (le_of_lt hu)
  · rw [ite_eq_right (not_lt.2 h.le)]
    have h1 : HasDerivAt (fun τ : ℝ => fy + τ * D - D) D τ := by
      simpa using (((hasDerivAt_id τ).mul_const D).const_add fy).sub_const D
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with u hu using coareaPath_bondPath_right hD (le_of_lt hu)

/-- The derivative of the difference of two interpolations away from the two kinks. -/
theorem coareaPath_deriv_sub {a0 a1 b0 b1 D τ : ℝ} (hD : 0 < D)
    (hτa : τ ≠ (a0 - a1 + D) / (2 * D)) (hτb : τ ≠ (b0 - b1 + D) / (2 * D)) :
    deriv (fun τ : ℝ => bondPath b0 b1 D τ - bondPath a0 a1 D τ) τ =
      (if τ < (b0 - b1 + D) / (2 * D) then -D else D) -
        (if τ < (a0 - a1 + D) / (2 * D) then -D else D) :=
  ((coareaPath_hasDerivAt hD hτb).sub (coareaPath_hasDerivAt hD hτa)).deriv

/-- A continuous function times a function that is almost everywhere the constant `c` on `(p, q)` and `0`
elsewhere integrates over `[0, 1] ⊇ [p, q]` to its integral over `[p, q]` times `c`. -/
theorem coareaPath_integral_indicator {g h : ℝ → ℝ} {p q c : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1)
    (hpq : p ≤ q) (hh : ∀ᵐ τ ∂(volume : Measure ℝ), h τ = Set.indicator (Set.Ioo p q) (fun _ => c) τ) :
    ∫ τ in (0 : ℝ)..1, g τ * h τ = ∫ τ in p..q, g τ * c := by
  have h1 : ∫ τ in (0 : ℝ)..1, g τ * h τ =
      ∫ τ in (0 : ℝ)..1, Set.indicator (Set.Ioo p q) (fun τ => g τ * c) τ := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hh] with τ hτ _
    rw [hτ]
    by_cases hm : τ ∈ Set.Ioo p q
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, mul_zero]
  rw [h1, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hpq,
    MeasureTheory.integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hsub : Set.Ioo p q ∩ Set.Ioc 0 1 = Set.Ioo p q := by
    apply Set.inter_eq_left.2
    intro τ hτ
    exact ⟨lt_of_le_of_lt hp hτ.1, le_trans hτ.2.le hq⟩
  rw [hsub]

/-- `u - max X Y` is the minimum of `u - X` and `u - Y`. -/
theorem coareaPath_sub_max (u X Y : ℝ) : u - max X Y = min (u - X) (u - Y) := by
  rcases le_total X Y with h | h
  · rw [max_eq_right h, min_eq_right (by linarith)]
  · rw [max_eq_left h, min_eq_left (by linarith)]

/-- The per-bond identity for a nondegenerate bond (`D > 0`). -/
theorem coareaPath_core {D : ℝ} (hD : 0 < D) {a0 a1 b0 b1 d0 d1 t₀ : ℝ}
    (ha : |a0 - a1| ≤ D) (hb : |b0 - b1| ≤ D) :
    ∫ τ in (0 : ℝ)..1, (bondPath a0 a1 D τ - bondPath d0 d1 D τ - t₀) *
        deriv (fun τ : ℝ => bondPath b0 b1 D τ - bondPath a0 a1 D τ) τ =
      ∫ s in (b0 - a0)..(b1 - a1),
        ((if b0 - a0 ≤ b1 - a1 then min (a0 - d0) (b1 - d1 - s)
          else min (b0 - d0 - s) (a1 - d1)) - t₀) := by
  have h2D : 0 < 2 * D := by positivity
  obtain ⟨κa, hκa⟩ : ∃ κ : ℝ, κ = (a0 - a1 + D) / (2 * D) := ⟨_, rfl⟩
  obtain ⟨κb, hκb⟩ : ∃ κ : ℝ, κ = (b0 - b1 + D) / (2 * D) := ⟨_, rfl⟩
  have hga : (2 * D) * κa = a0 - a1 + D := by rw [hκa]; field_simp
  have hgb : (2 * D) * κb = b0 - b1 + D := by rw [hκb]; field_simp
  have ha' := abs_le.1 ha
  have hb' := abs_le.1 hb
  have hκa0 : 0 ≤ κa := by rw [hκa]; exact div_nonneg (by linarith) h2D.le
  have hκb0 : 0 ≤ κb := by rw [hκb]; exact div_nonneg (by linarith) h2D.le
  have hκa1 : κa ≤ 1 := by rw [hκa]; exact (div_le_one h2D).2 (by linarith)
  have hκb1 : κb ≤ 1 := by rw [hκb]; exact (div_le_one h2D).2 (by linarith)
  have hdiff : (2 * D) * (κa - κb) = (b1 - a1) - (b0 - a0) := by linarith
  have hcont : Continuous (fun τ : ℝ => bondPath a0 a1 D τ - bondPath d0 d1 D τ - t₀) := by
    unfold bondPath
    fun_prop
  have hfin : ∀ᵐ τ ∂(volume : Measure ℝ), τ ∉ ({κa, κb} : Set ℝ) :=
    (Set.toFinite _).countable.ae_notMem _
  by_cases hle : b0 - a0 ≤ b1 - a1
  · -- the kink of `b` comes first: `J̃` increases with slope `2 D` between the kinks
    have hκ : κb ≤ κa := by
      have : 0 ≤ (2 * D) * (κa - κb) := by rw [hdiff]; linarith
      have := nonneg_of_mul_nonneg_right this h2D
      linarith
    have hae : ∀ᵐ τ ∂(volume : Measure ℝ),
        deriv (fun τ : ℝ => bondPath b0 b1 D τ - bondPath a0 a1 D τ) τ =
          Set.indicator (Set.Ioo κb κa) (fun _ => 2 * D) τ := by
      filter_upwards [hfin] with τ hτ
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hτ
      rw [coareaPath_deriv_sub hD (by rw [← hκa]; exact hτ.1) (by rw [← hκb]; exact hτ.2),
        ← hκa, ← hκb]
      rcases lt_or_gt_of_ne hτ.2 with h1 | h1
      · have h2 : τ < κa := lt_of_lt_of_le h1 hκ
        rw [ite_eq_left h1, ite_eq_left h2, Set.indicator_of_notMem (by
          intro hm; exact absurd hm.1 (not_lt.2 h1.le))]
        ring
      · rcases lt_or_gt_of_ne hτ.1 with h2 | h2
        · have hm : τ ∈ Set.Ioo κb κa := ⟨h1, h2⟩
          rw [ite_eq_right (not_lt.2 h1.le), ite_eq_left h2, Set.indicator_of_mem hm]
          ring
        · rw [ite_eq_right (not_lt.2 h1.le), ite_eq_right (not_lt.2 h2.le), Set.indicator_of_notMem (by
            intro hm; exact absurd hm.2 (not_lt.2 h2.le))]
          ring
    rw [coareaPath_integral_indicator hκb0 hκa1 hκ hae]
    simp only [ite_eq_left hle]
    obtain ⟨c₀, hc₀⟩ : ∃ c : ℝ, c = b1 - a0 - D := ⟨_, rfl⟩
    have e1 : b0 - a0 = (2 * D) * κb + c₀ := by rw [hc₀]; linarith
    have e2 : b1 - a1 = (2 * D) * κa + c₀ := by rw [hc₀]; linarith
    have hsm := intervalIntegral.smul_integral_comp_mul_add (a := κb) (b := κa) (c := 2 * D)
      (d := c₀) (f := fun s : ℝ => min (a0 - d0) (b1 - d1 - s) - t₀)
    rw [← e1, ← e2] at hsm
    rw [← hsm, smul_eq_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro τ hτ
    rw [Set.uIcc_of_le hκ] at hτ
    have hτa : τ ≤ (a0 - a1 + D) / (2 * D) := by rw [← hκa]; exact hτ.2
    have key : a0 - τ * D - max (d0 - τ * D) (d1 + τ * D - D) =
        min (a0 - d0) (b1 - d1 - (2 * D * τ + c₀)) := by
      rw [coareaPath_sub_max]
      congr 1 <;> (subst hc₀; ring)
    beta_reduce
    rw [coareaPath_bondPath_left hD hτa]
    unfold bondPath
    rw [key]
    ring
  · -- the kink of `a` comes first: `J̃` decreases with slope `-2 D` between the kinks
    have hlt : b1 - a1 < b0 - a0 := not_le.1 hle
    have hκ : κa ≤ κb := by
      have : (2 * D) * (κb - κa) ≥ 0 := by linarith
      have := nonneg_of_mul_nonneg_right this h2D
      linarith
    have hae : ∀ᵐ τ ∂(volume : Measure ℝ),
        deriv (fun τ : ℝ => bondPath b0 b1 D τ - bondPath a0 a1 D τ) τ =
          Set.indicator (Set.Ioo κa κb) (fun _ => -(2 * D)) τ := by
      filter_upwards [hfin] with τ hτ
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hτ
      rw [coareaPath_deriv_sub hD (by rw [← hκa]; exact hτ.1) (by rw [← hκb]; exact hτ.2),
        ← hκa, ← hκb]
      rcases lt_or_gt_of_ne hτ.1 with h1 | h1
      · have h2 : τ < κb := lt_of_lt_of_le h1 hκ
        rw [ite_eq_left h1, ite_eq_left h2, Set.indicator_of_notMem (by
          intro hm; exact absurd hm.1 (not_lt.2 h1.le))]
        ring
      · rcases lt_or_gt_of_ne hτ.2 with h2 | h2
        · have hm : τ ∈ Set.Ioo κa κb := ⟨h1, h2⟩
          rw [ite_eq_right (not_lt.2 h1.le), ite_eq_left h2, Set.indicator_of_mem hm]
          ring
        · rw [ite_eq_right (not_lt.2 h1.le), ite_eq_right (not_lt.2 h2.le),
            Set.indicator_of_notMem (by
              intro hm; exact absurd hm.2 (not_lt.2 h2.le))]
          ring
    rw [coareaPath_integral_indicator hκa0 hκb1 hκ hae]
    simp only [ite_eq_right hle]
    obtain ⟨c₁, hc₁⟩ : ∃ c : ℝ, c = b0 - a1 + D := ⟨_, rfl⟩
    have e1 : b0 - a0 = (-(2 * D)) * κa + c₁ := by rw [hc₁]; linarith
    have e2 : b1 - a1 = (-(2 * D)) * κb + c₁ := by rw [hc₁]; linarith
    have hsm := intervalIntegral.smul_integral_comp_mul_add (a := κa) (b := κb) (c := -(2 * D))
      (d := c₁) (f := fun s : ℝ => min (b0 - d0 - s) (a1 - d1) - t₀)
    rw [← e1, ← e2] at hsm
    rw [← hsm, smul_eq_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro τ hτ
    rw [Set.uIcc_of_le hκ] at hτ
    have hτa : (a0 - a1 + D) / (2 * D) ≤ τ := by rw [← hκa]; exact hτ.1
    have key : a1 + τ * D - D - max (d0 - τ * D) (d1 + τ * D - D) =
        min (b0 - d0 - (-(2 * D) * τ + c₁)) (a1 - d1) := by
      rw [coareaPath_sub_max]
      congr 1 <;> (subst hc₁; ring)
    beta_reduce
    rw [coareaPath_bondPath_right hD hτa]
    unfold bondPath
    rw [key]
    ring

/-- The per-bond identity of the coarea step, in real variables. -/
theorem coareaPath_real {D : ℝ} (hD : 0 ≤ D) {a0 a1 b0 b1 d0 d1 t₀ : ℝ}
    (ha : |a0 - a1| ≤ D) (hb : |b0 - b1| ≤ D) :
    ∫ τ in (0 : ℝ)..1, (bondPath a0 a1 D τ - bondPath d0 d1 D τ - t₀) *
        deriv (fun τ : ℝ => bondPath b0 b1 D τ - bondPath a0 a1 D τ) τ =
      ∫ s in (b0 - a0)..(b1 - a1),
        ((if b0 - a0 ≤ b1 - a1 then min (a0 - d0) (b1 - d1 - s)
          else min (b0 - d0 - s) (a1 - d1)) - t₀) := by
  rcases hD.lt_or_eq with hpos | hzero
  · exact coareaPath_core hpos ha hb
  · subst hzero
    have h1 : a0 = a1 := by have := abs_nonpos_iff.1 ha; linarith
    have h2 : b0 = b1 := by have := abs_nonpos_iff.1 hb; linarith
    subst h1
    subst h2
    simp [bondPath_zero_length]

end AhlbergHoffman.A2.Faces
