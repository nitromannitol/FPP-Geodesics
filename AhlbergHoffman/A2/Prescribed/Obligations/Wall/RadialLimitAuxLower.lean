/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.RadialLimitAuxCosts
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.RadialLimitAuxDensity
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.RadialSeparation
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.RadialInequality

/-!
# Lower bound from a pair of bracketing staircases
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- The asymptotic lower bound supplied by any fixed pair of bracketing words. -/
theorem ae_radial_bracket_lower_bound (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ (u : Plane), ‖u‖ = 1 →
      ∀ (w₁ w₂ : List (ℤ × ℤ)), IsPeriodWord w₁ → IsPeriodWord w₂ →
      0 < dotZ w₁.sum w₂.sum →
      w₁.sum.1 * w₂.sum.2 - w₁.sum.2 * w₂.sum.1 ≠ 0 →
      (∃ s t : ℝ, 0 < s ∧ 0 < t ∧ u = s • toPlane w₁.sum + t • toPlane w₂.sum) →
      ∀ η : ℚ, 0 < η → η < 1 →
      ∀ (R : ℕ → ℝ) (x p z : ℕ → ℤ × ℤ), Tendsto R atTop atTop →
      (∃ C : ℝ, ∀ n, ‖toPlane (x n)‖ ≤ C * R n) →
      Tendsto (fun n => ‖toPlane (z n)‖ / R n) atTop atTop →
      Tendsto (fun n => unitDir (z n)) atTop (𝓝 u) →
      Tendsto (fun n => (R n)⁻¹ • (toPlane (x n) - toPlane (p n))) atTop (𝓝 u) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        min ((1 - (η : ℝ)) * μ.1 (‖toPlane w₁.sum‖⁻¹ • toPlane w₁.sum) -
            μ.1 (u - ‖toPlane w₁.sum‖⁻¹ • toPlane w₁.sum))
          ((1 - (η : ℝ)) * μ.1 (‖toPlane w₂.sum‖⁻¹ • toPlane w₂.sum) -
            μ.1 (u - ‖toPlane w₂.sum‖⁻¹ • toPlane w₂.sum)) - ε <
          ((passageTime ω (p n) (z n) : ℝ) - passageTime ω (x n) (z n)) / R n := by
  filter_upwards [ae_radial_halfwall_centers P hP μ hμ,
    ae_radial_wall_costs P hP μ hμ, ae_isMetricConfig P hP] with ω hcenters hcost hmetric
  intro u hu w₁ w₂ hw₁ hw₂ hdot hdet hbr η hη hη1 R x p z hR hx hz hzu hp ε hε
  obtain ⟨M, hM⟩ := hcenters w₁ w₂ hw₁ hw₂ η hη hη1
  obtain ⟨c, hc, hc₁, hc₂⟩ := hM R x hR hx
  have hx' : ∃ C : ℝ, ∀ᶠ n in atTop, ‖toPlane (x n)‖ ≤ C * R n := by
    obtain ⟨C, hC⟩ := hx
    exact ⟨C, Filter.Eventually.of_forall hC⟩
  have hcb := radial_neighbor_bound hR hx' hc
  obtain ⟨hznorm, hzdir⟩ := radial_terminal_shift hR hu hcb hz hzu
  obtain ⟨hpnorm, hpdir⟩ := radial_rear_shift hR hu hp hc
  obtain ⟨δ, R₀, hδ, hsep⟩ :=
    exists_mem_support_staircases_of_opposite w₁ w₂ hw₁ hw₂ hdot hdet u hu hbr
  let f : (ℤ × ℤ) → ℕ → ℝ := fun q n =>
    ((1 - (η : ℝ)) * (passageTime ω (radialPeriodStart (R n) (c n) q) (c n) : ℝ) - M -
      passageTime ω (p n) (radialPeriodStart (R n) (c n) q) - passageTime ω (x n) (c n)) / R n
  let L : (ℤ × ℤ) → ℝ := fun q =>
    (1 - (η : ℝ)) * μ.1 (‖toPlane q‖⁻¹ • toPlane q) - μ.1 (u - ‖toPlane q‖⁻¹ • toPlane q)
  have hf (q : ℤ × ℤ) : Tendsto (f q) atTop (𝓝 (L q)) := by
    obtain ⟨h₁, h₂, h₃⟩ := hcost R x p c u hR hx hp hc q
    have h := (((h₁.const_mul (1 - (η : ℝ))).sub (hR.const_div_atTop (M : ℝ))).sub h₂).sub h₃
    simp only [sub_zero] at h
    convert h using 1
    funext n
    dsimp only [f]
    ring
  have hlower := ((hf w₁.sum).min (hf w₂.sum)).eventually
    (lt_mem_nhds (sub_lt_self _ hε))
  have hzd : ∀ᶠ n in atTop, ‖unitDir (z n - c n) - u‖ < δ := by
    simpa only [dist_eq_norm] using (Metric.tendsto_nhds.1 hzdir) δ hδ
  have hpd : ∀ᶠ n in atTop, ‖unitDir (p n - c n) + u‖ < δ := by
    simpa only [dist_eq_norm, sub_neg_eq_add] using (Metric.tendsto_nhds.1 hpdir) δ hδ
  filter_upwards [hlower, hzd, hpd, hznorm.eventually (eventually_ge_atTop R₀),
    hpnorm.eventually (eventually_ge_atTop R₀), hR.eventually (eventually_gt_atTop 0)]
    with n hn hzdn hpdn hzn hpn hRn
  obtain ⟨Γ, hΓ, _⟩ := hmetric.2.2 (p n) (z n)
  obtain ⟨v, hv, hv₁ | hv₂⟩ := hsep (c n) (p n) (z n) Γ hzn hzdn hpn hpdn
  · obtain ⟨m, hm, rfl⟩ := hv₁
    have hv' : staircaseLine (c n) w₁ (m.toNat : ℤ) ∈ Γ.support := by
      simpa only [Int.toNat_of_nonneg hm] using hv
    have hi := radial_difference_lower_bound ω (c n) w₁ (η : ℝ) M (hc₁ n)
      (x n) (p n) (z n) Γ hΓ m.toNat hv'
      (⌊‖toPlane w₁.sum‖⁻¹ * R n⌋₊ * w₁.length)
    rw [← radialPeriodStart_eq_staircase (R n) (c n) hw₁] at hi
    have hfi : f w₁.sum n ≤
        ((passageTime ω (p n) (z n) : ℝ) - passageTime ω (x n) (z n)) / R n :=
      div_le_div_of_nonneg_right hi hRn.le
    exact hn.trans_le ((min_le_left _ _).trans hfi)
  · obtain ⟨m, hm, rfl⟩ := hv₂
    have hv' : staircaseLine (c n) w₂ (m.toNat : ℤ) ∈ Γ.support := by
      simpa only [Int.toNat_of_nonneg hm] using hv
    have hi := radial_difference_lower_bound ω (c n) w₂ (η : ℝ) M (hc₂ n)
      (x n) (p n) (z n) Γ hΓ m.toNat hv'
      (⌊‖toPlane w₂.sum‖⁻¹ * R n⌋₊ * w₂.length)
    rw [← radialPeriodStart_eq_staircase (R n) (c n) hw₂] at hi
    have hfi : f w₂.sum n ≤
        ((passageTime ω (p n) (z n) : ℝ) - passageTime ω (x n) (z n)) / R n :=
      div_le_div_of_nonneg_right hi hRn.le
    exact hn.trans_le ((min_le_right _ _).trans hfi)

/-- Bracketing directions close to `u` and a small rational tolerance give a
coefficient arbitrarily close to the radial norm. -/
theorem radial_coefficients_close (μ : PlaneNorm) (u : Plane) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ η : ℚ, 0 < η ∧ η < 1 ∧
      ∀ v : Plane, ‖v - u‖ < δ →
        μ.1 u - ε < (1 - (η : ℝ)) * μ.1 v - μ.1 (u - v) := by
  have hμ0 : 0 ≤ μ.1 u := apply_nonneg μ.1 u
  have hden : 0 < 4 * (μ.1 u + 1) := by positivity
  obtain ⟨η, hη0, hηbound⟩ := exists_rat_btwn
    (lt_min (by norm_num : (0 : ℝ) < 1) (div_pos hε hden))
  have hη1 : (η : ℝ) < 1 := hηbound.trans_le (min_le_left _ _)
  have hηε : (η : ℝ) * μ.1 u < ε / 4 := by
    have h := (lt_div_iff₀ hden).1 (hηbound.trans_le (min_le_right _ _))
    nlinarith only [h, hη0]
  let F : Plane → ℝ := fun v => (1 - (η : ℝ)) * μ.1 v - μ.1 (u - v)
  have hcont : Continuous F :=
    ((Convex.continuous_seminorm μ.1).const_mul _).sub
      ((Convex.continuous_seminorm μ.1).comp (continuous_const.sub continuous_id))
  obtain ⟨δ, hδ, hclose⟩ := (Metric.continuousAt_iff.1 hcont.continuousAt) (ε / 2) (by positivity)
  refine ⟨δ, hδ, η, by exact_mod_cast hη0, by exact_mod_cast hη1, fun v hv => ?_⟩
  have h := hclose (show dist v u < δ by simpa only [dist_eq_norm] using hv)
  rw [Real.dist_eq] at h
  have hlow := (abs_lt.1 h).1
  have hFu : F u = (1 - (η : ℝ)) * μ.1 u := by
    simp only [F, sub_self, map_zero, sub_zero]
  change μ.1 u - ε < F v
  rw [hFu] at hlow
  nlinarith only [hlow, hηε, hε]

end AhlbergHoffman.A2.Prescribed
