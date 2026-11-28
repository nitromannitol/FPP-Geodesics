/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.ContactAuxDynamics
public import AhlbergHoffman.R418.Deductions.Basic
public import AhlbergHoffman.R418.Basic.Plane

/-!
# The defect along a ray directed in a supporting contact arc

Shape error, the uniform cocycle asymptote, and contact directions give an error of order o(|x_n|).
The nearest-neighbor path bound |x_n| ≤ 2n turns this into o(n). No velocity or differentiability of
the shape is assumed.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

theorem norm_arrowPath_zero_le {ω : Config} {d : ℤ × ℤ → ℤ × ℤ}
    (hg : arrowPath d 0 ∈ rays ω 0) (n : ℕ) :
    ‖toPlane (arrowPath d 0 n)‖ ≤ 2 * (n : ℝ) := by
  have h := R418.Trap.mem_pathBox_of_mem_rays hg n (Set.mem_univ n)
  have h₁ : |((arrowPath d 0 n).1 : ℝ)| ≤ (n : ℝ) := by
    exact_mod_cast (by simpa using h.1 : |(arrowPath d 0 n).1| ≤ (n : ℤ))
  have h₂ : |((arrowPath d 0 n).2 : ℝ)| ≤ (n : ℝ) := by
    exact_mod_cast (by simpa using h.2 : |(arrowPath d 0 n).2| ≤ (n : ℤ))
  exact (R418.norm_toPlane_le_abs_add_abs _).trans (by linarith only [h₁, h₂])

theorem tendsto_contact_gap_of_directed (μ : PlaneNorm) {s : Plane →L[ℝ] ℝ}
    {g : ℕ → ℤ × ℤ} (hg : R418.IsDirectedIn (contactArc μ s) g) :
    Tendsto (fun n => (μ.1 (toPlane (g n)) - s (toPlane (g n))) /
      ‖toPlane (g n)‖) atTop (𝓝 0) := by
  have hm : Continuous fun u : Plane => μ.1 u - s u :=
    (AhlbergHoffman.Convex.continuous_seminorm μ.1).sub s.continuous
  have hzero : Tendsto (fun n => μ.1 (unitDir (g n)) - s (unitDir (g n)))
      atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hU : {u : Plane | |μ.1 u - s u| < ε} ∈ 𝓝ˢ (contactArc μ s) := by
      refine (isOpen_lt hm.abs continuous_const).mem_nhdsSet.mpr fun u hu => ?_
      simp only [Set.mem_ofPred_eq, hu.2, sub_self, abs_zero]
      exact hε
    have hh : ∀ᶠ n in atTop, |μ.1 (unitDir (g n)) - s (unitDir (g n))| < ε := hg.2 hU
    simpa only [Real.dist_eq, sub_zero] using hh
  convert hzero using 1
  funext n
  rw [unitDir, map_smul_eq_mul, map_smul, smul_eq_mul,
    norm_inv, norm_norm]
  ring

/-- The unnormalized passage-time defect is o(n) along the tested graph ray. -/
theorem tendsto_ray_defect_div (μ : PlaneNorm) {ω : Config}
    (hω : IsMetricConfig ω)
    (hshape : Tendsto (fun z : ℤ × ℤ =>
      |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0))
    {s : Plane →L[ℝ] ℝ} {b : ℤ × ℤ → ℤ × ℤ → ℝ}
    (hlin : R418.AsympLinearTo (b 0) s) {d : ℤ × ℤ → ℤ × ℤ}
    (hg : arrowPath d 0 ∈ rays ω 0)
    (hdir : dir (arrowPath d 0) ⊆ contactArc μ s) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ((passageTime ω 0 (arrowPath d 0 n) : ℝ) - b 0 (arrowPath d 0 n)))
      atTop (𝓝 0) := by
  let g := arrowPath d 0
  have hesc : Tendsto g atTop cofinite :=
    R418.Deductions.tendsto_cofinite_of_isRay hω.1 hg.2
  have hsh : Tendsto (fun n => ((passageTime ω 0 (g n) : ℝ) - μ.1 (toPlane (g n))) /
      ‖toPlane (g n)‖) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    simpa only [Function.comp_def, abs_div, abs_norm] using hshape.comp hesc
  have hbl : Tendsto (fun n => (b 0 (g n) - s (toPlane (g n))) /
      ‖toPlane (g n)‖) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    simpa only [Function.comp_def, abs_div, abs_norm] using hlin.comp hesc
  have hgap := tendsto_contact_gap_of_directed μ
    (R418.Deductions.isDirectedIn_of_dir_subset hesc hdir)
  have herr : Tendsto (fun n => ((passageTime ω 0 (g n) : ℝ) - b 0 (g n)) /
      ‖toPlane (g n)‖) atTop (𝓝 0) := by
    convert (hsh.add hgap).sub hbl using 1
    · funext n
      ring
    · norm_num
  have hlo : ∀ᶠ n : ℕ in atTop, (0 : ℝ) ≤ ‖toPlane (g n)‖ / n :=
    Eventually.of_forall fun n => div_nonneg (norm_nonneg _) (Nat.cast_nonneg n)
  have hhi : ∀ᶠ n : ℕ in atTop, ‖toPlane (g n)‖ / n ≤ (2 : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (div_le_iff₀ (by exact_mod_cast hn)).mpr (norm_arrowPath_zero_le hg n)
  have ht := bdd_le_mul_tendsto_zero hlo hhi herr
  apply ht.congr'
  filter_upwards [hesc.eventually (eventually_cofinite_ne 0)] with n hn
  have hnorm : ‖toPlane (g n)‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    intro he
    apply hn
    have h₀ := congrArg (fun q : Plane => q 0) he
    have h₁ := congrArg (fun q : Plane => q 1) he
    exact Prod.ext (by simpa [toPlane] using h₀) (by simpa [toPlane] using h₁)
  change ‖toPlane (g n)‖ / (n : ℝ) *
    (((passageTime ω 0 (g n) : ℝ) - b 0 (g n)) / ‖toPlane (g n)‖) = _
  rw [div_mul_div_comm, mul_comm (n : ℝ), mul_div_mul_left _ _ hnorm]
  ring

end AhlbergHoffman.A2.PartA
