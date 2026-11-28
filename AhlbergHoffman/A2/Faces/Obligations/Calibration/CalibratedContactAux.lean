/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.R418.Trap.Compact

/-!
# Helpers for `dir_subset_contactArc_of_calibrates`

* `calibratedContact_dir_subset`: if `|μ(g_n) - r(g_n)| = o(|g_n|)` along a path escaping to infinity,
  then every accumulation direction of the path lies in the contact arc of `r`.
* `calibratedContact_tendsto`: on the rooted shape event, a calibrated ray from `x` along which a
  cocycle has the linear asymptote `r` satisfies `|μ(g_n) - r(g_n)| = o(|g_n|)`.
-/

@[expose] public section

open Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- Subtraction on lattice points is subtraction on the plane. -/
theorem calibratedContact_toPlane_sub (a c : ℤ × ℤ) : toPlane (a - c) = toPlane a - toPlane c := by
  ext i
  fin_cases i <;> simp [toPlane]

/-- Accumulation directions of a path with `|μ - r| = o(|·|)` lie in the contact arc. -/
theorem calibratedContact_dir_subset (μ : PlaneNorm) (r : Plane →L[ℝ] ℝ) (g : ℕ → ℤ × ℤ)
    (hz : Tendsto (fun n => ‖toPlane (g n)‖) atTop atTop)
    (hlim : Tendsto (fun n => |μ.1 (toPlane (g n)) - r (toPlane (g n))| / ‖toPlane (g n)‖)
      atTop (𝓝 0)) :
    dir g ⊆ contactArc μ r := by
  rintro u ⟨hu1, hu⟩
  have hev : ∀ᶠ n in atTop, 0 < ‖toPlane (g n)‖ := hz.eventually_gt_atTop 0
  have hwlim : Tendsto (fun n => |μ.1 (unitDir (g n)) - r (unitDir (g n))|) atTop (𝓝 0) := by
    refine hlim.congr' (hev.mono fun n hn => ?_)
    simp only [unitDir]
    rw [map_smul_eq_mul, map_smul, smul_eq_mul, norm_inv, norm_norm, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.2 hn), div_eq_inv_mul]
  obtain ⟨ψ, hψ, hconv⟩ := hu.tendsto_subseq
  refine ⟨hu1, ?_⟩
  have h1 := ((((Convex.continuous_seminorm μ.1).sub r.continuous).abs).tendsto u).comp hconv
  have h2 := hwlim.comp hψ.tendsto_atTop
  have h3 := tendsto_nhds_unique h1 h2
  have h4 : μ.1 u - r u = 0 := abs_eq_zero.1 h3
  linarith

/-- On the rooted shape event, a calibrated ray from `x` along which `b 0 ·` has the linear asymptote
`r` satisfies `|μ(g_n) - r(g_n)| = o(|g_n|)`. -/
theorem calibratedContact_tendsto (μ : PlaneNorm) (ω : Config) (hω : IsShapeConfig μ ω)
    (b : ℤ × ℤ → ℤ × ℤ → ℝ) (hb : IsCocycle b) (r : Plane →L[ℝ] ℝ)
    (hr : Tendsto (fun z : ℤ × ℤ => |b 0 z - r (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0))
    (x : ℤ × ℤ) (g : ℕ → ℤ × ℤ) (hg : g ∈ rays ω x) (hcal : Calibrates ω b g) :
    Tendsto (fun n => |μ.1 (toPlane (g n)) - r (toPlane (g n))| / ‖toPlane (g n)‖)
      atTop (𝓝 0) := by
  have hesc : Tendsto g atTop cofinite := R418.Trap.tendsto_cofinite_of_mem_rays hω.1.1 hg
  have hN : Tendsto (fun n => ‖toPlane (g n)‖) atTop atTop :=
    Shape.tendsto_norm_toPlane_cofinite.comp hesc
  have hesc' : Tendsto (fun n => g n - x) atTop cofinite :=
    (sub_left_injective (b := x)).tendsto_cofinite.comp hesc
  have hA : Tendsto (fun n => |(passageTime ω x (x + (g n - x)) : ℝ) - μ.1 (toPlane (g n - x))| /
      ‖toPlane (g n - x)‖) atTop (𝓝 0) := (hω.2 x).comp hesc'
  have hB : Tendsto (fun n => |b 0 (g n) - r (toPlane (g n))| / ‖toPlane (g n)‖) atTop (𝓝 0) :=
    hr.comp hesc
  set C : ℝ := μ.1 (toPlane x) + |b 0 x| with hC
  have hCn : Tendsto (fun n => C / ‖toPlane (g n)‖) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  have hup : Tendsto (fun n => C / ‖toPlane (g n)‖ +
      2 * (|(passageTime ω x (x + (g n - x)) : ℝ) - μ.1 (toPlane (g n - x))| /
        ‖toPlane (g n - x)‖) +
      |b 0 (g n) - r (toPlane (g n))| / ‖toPlane (g n)‖) atTop (𝓝 0) := by
    simpa using (hCn.add (hA.const_mul 2)).add hB
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hup
  filter_upwards [hN.eventually_ge_atTop (2 * ‖toPlane x‖),
    hN.eventually_gt_atTop 0] with n hn hpos
  have hsub : toPlane (g n - x) = toPlane (g n) - toPlane x := calibratedContact_toPlane_sub _ _
  have hMle : ‖toPlane (g n - x)‖ ≤ 2 * ‖toPlane (g n)‖ := by
    rw [hsub]
    have := norm_sub_le (toPlane (g n)) (toPlane x)
    linarith [norm_nonneg (toPlane x)]
  have hMpos : 0 < ‖toPlane (g n - x)‖ := by
    rw [hsub]
    have := norm_sub_norm_le (toPlane (g n)) (toPlane x)
    have h0 : 0 ≤ ‖toPlane x‖ := norm_nonneg _
    have h1 : ‖toPlane (g n)‖ - ‖toPlane x‖ ≤ ‖toPlane (g n) - toPlane x‖ := this
    have h2 : 0 < ‖toPlane (g n)‖ - ‖toPlane x‖ := by
      rcases eq_or_lt_of_le h0 with h | h
      · rw [← h]; simpa using hpos
      · linarith
    linarith
  -- the cocycle identity along the calibrated ray
  have hcoc : b 0 (g n) = b 0 x + (passageTime ω x (g n) : ℝ) := by
    have h1 := hb 0 x (g n)
    have h2 := hcal 0 n (Nat.zero_le n)
    rw [hg.1] at h2
    rw [h1, h2]
  have hT : x + (g n - x) = g n := by abel
  rw [hT]
  set T : ℝ := (passageTime ω x (g n) : ℝ) with hTdef
  set a := toPlane (g n) with ha
  have hlip : |μ.1 a - μ.1 (toPlane (g n - x))| ≤ μ.1 (toPlane x) := by
    have := abs_sub_map_le_sub μ.1 a (toPlane (g n - x))
    rw [hsub, sub_sub_cancel] at this
    rwa [hsub]
  set A : ℝ := |T - μ.1 (toPlane (g n - x))| with hAdef
  set M : ℝ := ‖toPlane (g n - x)‖ with hMdef
  have hAM : A / M * M = A := div_mul_cancel₀ _ hMpos.ne'
  have hAnn : 0 ≤ A / M := by positivity
  have hmain : |μ.1 a - r a| ≤ C + A + |b 0 (g n) - r a| := by
    have h1 := abs_le.1 hlip
    have h2 : |μ.1 (toPlane (g n - x)) - T| = A := by rw [hAdef, abs_sub_comm]
    have h2a := le_abs_self (μ.1 (toPlane (g n - x)) - T)
    have h2b := neg_abs_le (μ.1 (toPlane (g n - x)) - T)
    have h3a := le_abs_self (b 0 x)
    have h3b := neg_abs_le (b 0 x)
    have h4a := le_abs_self (b 0 (g n) - r a)
    have h4b := neg_abs_le (b 0 (g n) - r a)
    rw [h2] at h2a h2b
    rw [abs_le]
    constructor <;> linarith [norm_nonneg (toPlane x)]
  rw [div_le_iff₀ hpos]
  have hN0 : 0 < ‖a‖ := hpos
  have hexp : (C / ‖a‖ + 2 * (A / M) + |b 0 (g n) - r a| / ‖a‖) * ‖a‖ =
      C + 2 * (A / M) * ‖a‖ + |b 0 (g n) - r a| := by
    field_simp
  rw [hexp]
  have hAM2 : A ≤ 2 * (A / M) * ‖a‖ := by
    calc A = A / M * M := hAM.symm
      _ ≤ A / M * (2 * ‖a‖) := mul_le_mul_of_nonneg_left hMle hAnn
      _ = 2 * (A / M) * ‖a‖ := by ring
  linarith

end AhlbergHoffman.A2.Faces
