/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.PlaneNorm
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Infra.Convex.Smooth
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.R418.Rayb.Supporting

/-!
# Geometry of the directions of nearly minimizing paths

Source: Part I, Section 7 ((7.5): directions of nearly minimizing paths).

Deterministic ingredients on supporting functionals: positive multiples of a point carry the same supports
(`isSupportAt_smul`); supports at points near a compact set `K` of unit vectors, at all of which `μ` has the same
derivative `f`, are uniformly close to `f` (`exists_forall_isSupportAt_dist_lt`); a terminal tending to `K` stays
directed towards `K` after a translation `o(|z|)` (`tendsto_infDist_unitDir_sub`).
-/

public section

open Filter Set Topology Metric

namespace AhlbergHoffman.Ordinary.NearlyMinimizingDirectionsAux

/-- The displacement of a difference of lattice points. -/
theorem toPlane_sub (x y : ℤ × ℤ) : toPlane (x - y) = toPlane x - toPlane y := by
  ext i
  fin_cases i <;> simp [toPlane]

/-- A nonnegative multiple of a point carries the same supporting functionals. -/
theorem isSupportAt_smul {μ : PlaneNorm} {ρ : Plane →L[ℝ] ℝ} {a : Plane} {c : ℝ} (hc : 0 ≤ c)
    (h : AhlbergHoffman.Convex.IsSupportAt μ.1 ρ a) : AhlbergHoffman.Convex.IsSupportAt μ.1 ρ (c • a) := by
  rw [AhlbergHoffman.Convex.isSupportAt_iff μ.2] at h ⊢
  refine ⟨h.1, ?_⟩
  rw [map_smul, map_smul_eq_mul, smul_eq_mul, h.2, Real.norm_eq_abs, abs_of_nonneg hc]

/-- **Uniform continuity of supports at a compact set of smooth directions.** If `μ` has the same derivative `f` at
every point of the compact nonempty set `K`, then every supporting functional at a unit vector within `δ` of `K` is
within `ε` of `f`, for a suitable `δ > 0`. -/
theorem exists_forall_isSupportAt_dist_lt (μ : PlaneNorm) {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty)
    {f : Plane →L[ℝ] ℝ} (hf : ∀ u ∈ K, HasFDerivAt (⇑μ.1) f u) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a : Plane, ‖a‖ = 1 → infDist a K < δ → ∀ ρ : Plane →L[ℝ] ℝ,
      AhlbergHoffman.Convex.IsSupportAt μ.1 ρ a → ‖ρ - f‖ < ε := by
  by_contra h
  push Not at h
  choose a ha1 hak ρ hρ hρε using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  have hex : ∀ n, ∃ y ∈ K, infDist (a n) K = dist (a n) y := fun n => hK.exists_infDist_eq_dist hne (a n)
  choose k hkK hk using hex
  obtain ⟨u, huK, φ, hφ, hlim⟩ := hK.tendsto_subseq hkK
  have hlim' : Tendsto (fun n => a (φ n)) atTop (𝓝 u) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h1 : Tendsto (fun n => 1 / (((φ n : ℕ) : ℝ) + 1) + dist (k (φ n)) u) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).add
        (tendsto_iff_dist_tendsto_zero.1 hlim)
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) h1
    calc dist (a (φ n)) u ≤ dist (a (φ n)) (k (φ n)) + dist (k (φ n)) u := dist_triangle _ _ _
      _ ≤ 1 / (((φ n : ℕ) : ℝ) + 1) + dist (k (φ n)) u := by
        refine add_le_add ?_ le_rfl
        rw [← hk (φ n)]
        exact (hak (φ n)).le
  have hd : DifferentiableAt ℝ (⇑μ.1) u := (hf u huK).differentiableAt
  have hρlim := AhlbergHoffman.Convex.tendsto_of_isSupportAt μ.2 hd hlim' (fun n => hρ (φ n))
  rw [(hf u huK).fderiv] at hρlim
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 hρlim ε hε).exists
  rw [dist_eq_norm] at hn
  exact absurd (hρε (φ n)) (not_le.2 hn)

/-- A compact set that the terminals tend to is nonempty. -/
theorem nonempty_of_tendsto_toContact {K : Set Plane} {z : ℕ → ℤ × ℤ} (h : Tendsto z atTop (toContact K)) :
    K.Nonempty := by
  by_contra hK
  rw [Set.not_nonempty_iff_eq_empty] at hK
  subst hK
  have hbot : toContact (∅ : Set Plane) = ⊥ := by
    simp [toContact]
  rw [hbot] at h
  have := h.neBot
  exact (Filter.neBot_iff.1 this) rfl

/-- A terminal sequence escaping to infinity with `|x| = o(|z|)` has `z - x ≠ 0` eventually. -/
theorem eventually_toPlane_sub_ne_zero {x z : ℕ → ℤ × ℤ} (hzc : Tendsto z atTop cofinite)
    (hx : Tendsto (fun n => ‖toPlane (x n)‖ / ‖toPlane (z n)‖) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, toPlane (z n - x n) ≠ 0 := by
  have hz : Tendsto (fun n => ‖toPlane (z n)‖) atTop atTop :=
    R418.tendsto_norm_toPlane_cofinite.comp hzc
  filter_upwards [hx.eventually (gt_mem_nhds (zero_lt_one' ℝ)), hz.eventually_gt_atTop 0] with n h1 h2 h3
  rw [toPlane_sub] at h3
  rw [div_lt_one h2] at h1
  rw [sub_eq_zero.1 h3] at h1
  exact lt_irrefl _ h1

/-- **Directions of `z - x`.** If `z → K` and `|x| = o(|z|)`, then the unit directions of `z - x` have distance
to `K` tending to zero. -/
theorem tendsto_infDist_unitDir_sub {K : Set Plane} {x z : ℕ → ℤ × ℤ}
    (hz : Tendsto (fun n => infDist (unitDir (z n)) K) atTop (𝓝 0)) (hzc : Tendsto z atTop cofinite)
    (hx : Tendsto (fun n => ‖toPlane (x n)‖ / ‖toPlane (z n)‖) atTop (𝓝 0)) :
    Tendsto (fun n => infDist (unitDir (z n - x n)) K) atTop (𝓝 0) := by
  have hb : Tendsto (fun n => infDist (unitDir (z n)) K + 2 * (‖toPlane (x n)‖ / ‖toPlane (z n)‖)) atTop
      (𝓝 0) := by
    simpa using hz.add (hx.const_mul 2)
  refine squeeze_zero' (Eventually.of_forall fun n => infDist_nonneg) ?_ hb
  filter_upwards [hzc.eventually (eventually_cofinite_ne 0)] with n hn
  refine (infDist_le_infDist_add_dist (y := unitDir (z n))).trans (add_le_add le_rfl ?_)
  rw [dist_eq_norm]
  have h := R418.Trap.norm_unitDir_sub_le (a := toPlane (z n - x n)) (Shape.toPlane_ne_zero hn)
  have e : toPlane (z n - x n) - toPlane (z n) = -toPlane (x n) := by
    rw [toPlane_sub]
    abel
  rw [e, norm_neg] at h
  refine h.trans (le_of_eq ?_)
  ring

end AhlbergHoffman.Ordinary.NearlyMinimizingDirectionsAux
