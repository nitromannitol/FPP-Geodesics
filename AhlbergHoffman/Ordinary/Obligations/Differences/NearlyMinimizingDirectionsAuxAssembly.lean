/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Infra.Convex.Smooth
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Ordinary.Obligations.Differences.NearlyMinimizingDirectionsAuxGeometry
public import AhlbergHoffman.Ordinary.Obligations.Differences.NearlyMinimizingDirectionsAuxEstimate

/-!
# Assembly of the directions of nearly minimizing paths (7.5)

Source: Part I, Section 7 ((7.5): directions of nearly minimizing paths).

Pathwise on an environment satisfying (M) and (7.4): the gap `μ(û_n) - f(û_n)` of the unit directions
`û_n = (w_n - x_n)/d_n` tends to zero (a support `ρ_n` at `z_n - x_n` has `μ(w_n - x_n) - ρ_n(w_n - x_n) = o(d_n)`
and `ρ_n → f`), so every cluster point of `û_n` lies in the contact of `f`.
-/

public section

open Filter Set Topology Metric

namespace AhlbergHoffman.Ordinary.NearlyMinimizingDirectionsAux

/-- **Directions of nearly minimizing paths (7.5), pathwise.** On an environment with the box shape estimate (M)
and the uniform bound (7.4), every cluster point of the unit directions of `w n - x n` lies in the contact of `f`. -/
theorem mem_contactArc_of_pathwise (μ : PlaneNorm) (ω : Config)
    (hbox : ∀ A : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ x y : ℤ × ℤ,
      (Shape.supNorm x : ℝ) ≤ A * m → (Shape.supNorm y : ℝ) ≤ A * m →
        |(passageTime ω x y : ℝ) - μ.1 (toPlane y - toPlane x)| ≤ ε * m)
    (hdiff : ∀ A : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop, ∀ a b z : ℤ × ℤ,
      Shape.supNorm a ≤ A * R → Shape.supNorm b ≤ A * R →
      |(passageTime ω a z : ℝ) - passageTime ω b z - μ.1 (toPlane (z - a)) + μ.1 (toPlane (z - b))| ≤ ε * R)
    {K : Set Plane} {f : Plane →L[ℝ] ℝ} (hK : IsCompact K)
    (hKf : ∀ u ∈ K, ‖u‖ = 1 ∧ HasFDerivAt (⇑μ.1) f u) {x w z : ℕ → ℤ × ℤ}
    (hd : Tendsto (fun n => ‖toPlane (w n - x n)‖) atTop atTop)
    (hC : ∃ C : ℝ, ∀ n, ‖toPlane (x n)‖ ≤ C * ‖toPlane (w n - x n)‖)
    (hxz : Tendsto (fun n => ‖toPlane (x n)‖ / ‖toPlane (z n)‖) atTop (𝓝 0))
    (hzK : Tendsto z atTop (toContact K))
    (hexc : Tendsto (fun n => passExcess ω (w n) (x n) (z n) / ‖toPlane (w n - x n)‖) atTop (𝓝 0))
    {v : Plane} (hv : MapClusterPt v atTop (fun n => unitDir (w n - x n))) : v ∈ contactArc μ f := by
  have hne := nonempty_of_tendsto_toContact hzK
  obtain ⟨hzc, hzdist⟩ := (tendsto_toContact_iff hK hne).1 hzK
  have hdist := tendsto_infDist_unitDir_sub hzdist hzc hxz
  have hnz := eventually_toPlane_sub_ne_zero hzc hxz
  have hgap : Tendsto (fun n => μ.1 (unitDir (w n - x n)) - f (unitDir (w n - x n))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := exists_forall_isSupportAt_dist_lt μ hK hne (fun u hu => (hKf u hu).2)
      (ε := ε / 3) (by positivity)
    have hk := eventually_support_gap_le μ ω hbox hdiff hd hC hexc (ε := ε / 3) (by positivity)
    filter_upwards [hk, hnz, hdist.eventually (gt_mem_nhds hδ), hd.eventually_gt_atTop 0] with n hkn hnzn hdn hdpos
    obtain ⟨ρ, hρ⟩ := AhlbergHoffman.Convex.exists_isSupportAt μ.2 hnzn
    have hρ' := (AhlbergHoffman.Convex.isSupportAt_iff μ.2).1 hρ
    have h1 := hkn ρ hρ'.1 hρ'.2
    have hunit : ‖unitDir (z n - x n)‖ = 1 := by
      show ‖‖toPlane (z n - x n)‖⁻¹ • toPlane (z n - x n)‖ = 1
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hnzn)]
    have h2 : ‖ρ - f‖ < ε / 3 :=
      hδ' (unitDir (z n - x n)) hunit hdn ρ (isSupportAt_smul (inv_nonneg.2 (norm_nonneg _)) hρ)
    set b : Plane := toPlane (w n - x n) with hb
    have h3 : |ρ b - f b| ≤ ε / 3 * ‖b‖ := by
      have := (ρ - f).le_opNorm b
      rw [sub_apply, Real.norm_eq_abs] at this
      exact this.trans (mul_le_mul_of_nonneg_right h2.le (norm_nonneg _))
    have h4 : |μ.1 b - f b| ≤ 2 * ε / 3 * ‖b‖ := by
      have h5 := abs_le.1 h3
      have h6 := hρ'.1 b
      rw [abs_le]
      constructor <;> nlinarith [h5.1, h5.2, norm_nonneg b]
    have e : unitDir (w n - x n) = ‖b‖⁻¹ • b := rfl
    rw [e, map_smul_eq_mul, map_smul, smul_eq_mul, Real.dist_eq, sub_zero, norm_inv, norm_norm,
      ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hdpos)]
    calc ‖b‖⁻¹ * |μ.1 b - f b| ≤ ‖b‖⁻¹ * (2 * ε / 3 * ‖b‖) :=
          mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hdpos.le)
      _ = 2 * ε / 3 := by field_simp
      _ < ε := by linarith
  have hunit : ∀ᶠ n in atTop, ‖unitDir (w n - x n)‖ = 1 := by
    filter_upwards [hd.eventually_gt_atTop 0] with n hn
    show ‖‖toPlane (w n - x n)‖⁻¹ • toPlane (w n - x n)‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  refine ⟨(isClosed_eq continuous_norm continuous_const).mem_of_mapClusterPt hv hunit, ?_⟩
  have hcont : Continuous (fun q : Plane => μ.1 q - f q) :=
    (AhlbergHoffman.Convex.continuous_seminorm μ.1).sub f.continuous
  have hg : MapClusterPt (μ.1 v - f v) atTop (fun n => μ.1 (unitDir (w n - x n)) - f (unitDir (w n - x n))) :=
    hv.tendsto_comp (hcont.tendsto v)
  have h0 : μ.1 v - f v = 0 := by
    refine eq_of_forall_dist_le fun ε hε => ?_
    refine (isClosed_closedBall (x := (0 : ℝ)) (ε := ε)).mem_of_mapClusterPt hg ?_
    filter_upwards [Metric.tendsto_nhds.1 hgap ε hε] with n hn
    exact mem_closedBall.2 hn.le
  exact sub_eq_zero.1 h0

end AhlbergHoffman.Ordinary.NearlyMinimizingDirectionsAux
