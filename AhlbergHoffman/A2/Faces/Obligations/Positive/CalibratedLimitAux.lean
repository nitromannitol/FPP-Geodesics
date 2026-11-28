/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.Infra.Shape.Radial
public import AhlbergHoffman.Infra.Shape.Theorem
public import AhlbergHoffman.R418.Rayb.Busemann
public import AhlbergHoffman.R418.Rayb.Cocycle

/-!
# Helpers for `false_of_calibrated_ancestors_in_arc`

* `calibratedLimit_busemann_ancestor`: if `z` is an ancestor of `w` for a represented end with Busemann
  function `B`, then `B 0 z = B 0 w - T(w, z)` (calibration along the representative `H z`).
* `calibratedLimit_rooted_tendsto`: the rooted shape estimate `T(x, z) = μ(z) + o(|z|)` at a fixed root.
* `calibratedLimit_tendsto_abs_add`: if infinitely many distinct sites are ancestors of a finite set of
  sites, then `r + μ` tends to `0` along their directions.
-/

@[expose] public section

open Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- Subtraction on lattice points is subtraction on the plane. -/
theorem calibratedLimit_toPlane_sub (a c : ℤ × ℤ) : toPlane (a - c) = toPlane a - toPlane c := by
  ext i
  fin_cases i <;> simp [toPlane]

/-- Calibration identity: an ancestor `z` of `w` satisfies `B(0, z) = B(0, w) - T(w, z)`. -/
theorem calibratedLimit_busemann_ancestor {ω : Config} {H : ℤ × ℤ → ℕ → ℤ × ℤ}
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hH : IsRepresentedEnd ω H) (hB : IsBusemann ω (H 0) B)
    {w z : ℤ × ℤ} (hz : z ∈ ancestors H w) :
    B 0 z = B 0 w - (passageTime ω w z : ℝ) := by
  obtain ⟨k, hk⟩ := hz
  have hc : R418.Coalesce (H 0) (H z) := by
    obtain ⟨i, j, hij⟩ := hH.coalesce 0 z
    exact ⟨i, j, hij⟩
  have hBz : IsBusemann ω (H z) B := R418.IsBusemann.of_coalesce hB hc
  have hcal := R418.isBusemann_calibration hBz (hH.isRay z) (Nat.zero_le k)
  rw [hH.apply_zero z, hk] at hcal
  have hadd := R418.isBusemann_add hBz 0 z w
  rw [Shape.passageTime_symm ω w z]
  linarith

/-- The rooted shape estimate at a fixed root `x`, in the variable `z` itself. -/
theorem calibratedLimit_rooted_tendsto {μ : PlaneNorm} {ω : Config} (hω : IsShapeConfig μ ω)
    (x : ℤ × ℤ) :
    Tendsto (fun z : ℤ × ℤ => |(passageTime ω x z : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖)
      cofinite (𝓝 0) := by
  have hN : Tendsto (fun z : ℤ × ℤ => ‖toPlane z‖) cofinite atTop :=
    Shape.tendsto_norm_toPlane_cofinite
  have hesc' : Tendsto (fun z : ℤ × ℤ => z - x) cofinite cofinite :=
    (sub_left_injective (b := x)).tendsto_cofinite
  have hA : Tendsto (fun z : ℤ × ℤ =>
      |(passageTime ω x (x + (z - x)) : ℝ) - μ.1 (toPlane (z - x))| / ‖toPlane (z - x)‖)
      cofinite (𝓝 0) := (hω.2 x).comp hesc'
  set C : ℝ := μ.1 (toPlane x) with hC
  have hCn : Tendsto (fun z : ℤ × ℤ => C / ‖toPlane z‖) cofinite (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  have hup : Tendsto (fun z : ℤ × ℤ => C / ‖toPlane z‖ +
      2 * (|(passageTime ω x (x + (z - x)) : ℝ) - μ.1 (toPlane (z - x))| / ‖toPlane (z - x)‖))
      cofinite (𝓝 0) := by
    simpa using hCn.add (hA.const_mul 2)
  refine squeeze_zero' (Eventually.of_forall fun z => by positivity) ?_ hup
  filter_upwards [hN.eventually_ge_atTop (2 * ‖toPlane x‖), hN.eventually_gt_atTop 0] with z hz hpos
  have hsub : toPlane (z - x) = toPlane z - toPlane x := calibratedLimit_toPlane_sub _ _
  have hMle : ‖toPlane (z - x)‖ ≤ 2 * ‖toPlane z‖ := by
    rw [hsub]
    have := norm_sub_le (toPlane z) (toPlane x)
    linarith [norm_nonneg (toPlane x)]
  have hMpos : 0 < ‖toPlane (z - x)‖ := by
    rw [hsub]
    have := norm_sub_norm_le (toPlane z) (toPlane x)
    linarith
  have hT : x + (z - x) = z := by abel
  rw [hT]
  set T : ℝ := (passageTime ω x z : ℝ) with hTdef
  set a := toPlane z with ha
  have hlip : |μ.1 a - μ.1 (toPlane (z - x))| ≤ C := by
    have := abs_sub_map_le_sub μ.1 a (toPlane (z - x))
    rw [hsub, sub_sub_cancel] at this
    rwa [hsub]
  set A : ℝ := |T - μ.1 (toPlane (z - x))| with hAdef
  set M : ℝ := ‖toPlane (z - x)‖ with hMdef
  have hAM : A / M * M = A := div_mul_cancel₀ _ hMpos.ne'
  have hAnn : 0 ≤ A / M := by positivity
  have hmain : |T - μ.1 a| ≤ C + A := by
    have h1 := abs_le.1 hlip
    have h2 : |μ.1 (toPlane (z - x)) - T| = A := by rw [hAdef, abs_sub_comm]
    have h2a := le_abs_self (μ.1 (toPlane (z - x)) - T)
    have h2b := neg_abs_le (μ.1 (toPlane (z - x)) - T)
    rw [h2] at h2a h2b
    rw [abs_le]
    constructor <;> linarith
  rw [div_le_iff₀ hpos]
  have hexp : (C / ‖a‖ + 2 * (A / M)) * ‖a‖ = C + 2 * (A / M) * ‖a‖ := by
    field_simp
  rw [hexp]
  have hAM2 : A ≤ 2 * (A / M) * ‖a‖ := by
    calc A = A / M * M := hAM.symm
      _ ≤ A / M * (2 * ‖a‖) := mul_le_mul_of_nonneg_left hMle hAnn
      _ = 2 * (A / M) * ‖a‖ := by ring
  linarith

/-- If infinitely many distinct sites are ancestors of a finite set of sites, then `r + μ` tends to
`0` along their directions: the calibration identity gives `B(0, z) = B(0, w) - T(w, z)`, while
`B(0, z) = r(z) + o(|z|)` and `T(w, z) = μ(z) + o(|z|)`. -/
theorem calibratedLimit_tendsto_abs_add (μ : PlaneNorm) (ω : Config) (hω : IsShapeConfig μ ω)
    (r : Plane →L[ℝ] ℝ) (H : ℤ × ℤ → ℕ → ℤ × ℤ) (B : ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : IsRepresentedEnd ω H) (hB : IsBusemann ω (H 0) B)
    (hlin : Tendsto (fun y : ℤ × ℤ => |B 0 y - r (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0))
    (Wf : Finset (ℤ × ℤ)) (zs : ℕ → ℤ × ℤ) (hzs : Function.Injective zs)
    (hanc : ∀ n, ∃ w ∈ Wf, zs n ∈ ancestors H w) :
    Tendsto (fun n => |r (unitDir (zs n)) + μ.1 (unitDir (zs n))|) atTop (𝓝 0) := by
  have hesc : Tendsto zs atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact hzs.tendsto_cofinite
  have hN : Tendsto (fun z : ℤ × ℤ => ‖toPlane z‖) cofinite atTop :=
    Shape.tendsto_norm_toPlane_cofinite
  set C : ℝ := ∑ w ∈ Wf, |B 0 w| with hC
  have h2 : Tendsto (fun z : ℤ × ℤ => C / ‖toPlane z‖) cofinite (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  have h3 : Tendsto (fun z : ℤ × ℤ =>
      ∑ w ∈ Wf, |(passageTime ω w z : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0) := by
    simpa using tendsto_finsetSum Wf (fun w _ => calibratedLimit_rooted_tendsto hω w)
  have hS : Tendsto (fun z : ℤ × ℤ => |B 0 z - r (toPlane z)| / ‖toPlane z‖ + C / ‖toPlane z‖ +
      ∑ w ∈ Wf, |(passageTime ω w z : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0) := by
    simpa using (hlin.add h2).add h3
  refine squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) ?_ (hS.comp hesc)
  filter_upwards [(hN.comp hesc).eventually_gt_atTop 0] with n hpos
  obtain ⟨w, hw, hzw⟩ := hanc n
  have hid := calibratedLimit_busemann_ancestor hH hB hzw
  simp only [Function.comp_apply] at hpos ⊢
  set a := toPlane (zs n) with ha
  set N : ℝ := ‖a‖ with hNdef
  have hu : |r (unitDir (zs n)) + μ.1 (unitDir (zs n))| = |r a + μ.1 a| / N := by
    simp only [unitDir]
    rw [map_smul_eq_mul μ.1, map_smul, smul_eq_mul, norm_inv, norm_norm, ← mul_add, abs_mul,
      abs_of_pos (inv_pos.2 hpos), div_eq_inv_mul]
  rw [hu]
  have hdec : r a + μ.1 a = -(B 0 (zs n) - r a) + B 0 w +
      (μ.1 a - (passageTime ω w (zs n) : ℝ)) := by
    rw [hid]; ring
  have hbound : |r a + μ.1 a| ≤ |B 0 (zs n) - r a| + |B 0 w| +
      |(passageTime ω w (zs n) : ℝ) - μ.1 a| := by
    rw [hdec]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg, abs_sub_comm (μ.1 a)]
  have hBw : |B 0 w| ≤ C :=
    Finset.single_le_sum (f := fun w => |B 0 w|) (fun _ _ => abs_nonneg _) hw
  have hTw : |(passageTime ω w (zs n) : ℝ) - μ.1 a| / N ≤
      ∑ w ∈ Wf, |(passageTime ω w (zs n) : ℝ) - μ.1 a| / N :=
    Finset.single_le_sum (f := fun w => |(passageTime ω w (zs n) : ℝ) - μ.1 a| / N)
      (fun _ _ => by positivity) hw
  have hdiv : |r a + μ.1 a| / N ≤ |B 0 (zs n) - r a| / N + |B 0 w| / N +
      |(passageTime ω w (zs n) : ℝ) - μ.1 a| / N := by
    rw [← add_div, ← add_div]
    gcongr
  have hBw' : |B 0 w| / N ≤ C / N := by gcongr
  linarith

end AhlbergHoffman.A2.Faces
