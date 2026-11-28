/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Obligations.Positive.CalibratedLimitAux
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.Infra.Shape.Radial
public import AhlbergHoffman.Infra.Shape.Theorem
public import AhlbergHoffman.R418.Basic.Geodesic
public import AhlbergHoffman.R418.Rayb.Busemann

/-!
# Helpers for B2-opposite-arm-direction

The calibration identity along the backward arm of a bigeodesic whose forward arm has a Busemann
function `B` (namely `B(0, q(-k)) = B(0, q 0) - T(q 0, q(-k))`), the resulting limit
`r + μ → 0` along the directions of the backward arm, and its consequence on accumulation points.
-/

public section

open Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- Passage times add along a bigeodesic: `T(q(-k), q m) = T(q(-k), q 0) + T(q 0, q m)`. -/
theorem oppArmDir_passageTime_back_add {ω : Config} {q : ℤ → ℤ × ℤ} (hb : IsBigeodesic ω q)
    (k m : ℕ) :
    (passageTime ω (q (-(k : ℤ))) (q (m : ℤ)) : ℝ) =
      passageTime ω (q (-(k : ℤ))) (q 0) + passageTime ω (q 0) (q (m : ℤ)) := by
  have hg : (fun j : ℕ => q (-(k : ℤ) + (j : ℤ))) ∈ rays ω (q (-(k : ℤ))) :=
    ⟨by simp, hb (-(k : ℤ))⟩
  have := R418.passageTime_ray_add hg (i := 0) (j := k) (k := k + m) (Nat.zero_le _)
    (Nat.le_add_right _ _)
  simpa using this

/-- Calibration along the backward arm: `B(0, q(-k)) = B(0, q 0) - T(q 0, q(-k))`. -/
theorem oppArmDir_busemann_back {ω : Config} {q : ℤ → ℤ × ℤ} (hb : IsBigeodesic ω q)
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω (fun k : ℕ => q (k : ℤ)) B) (k : ℕ) :
    B 0 (q (-(k : ℤ))) = B 0 (q 0) - (passageTime ω (q 0) (q (-(k : ℤ))) : ℝ) := by
  have h1 : B (q 0) (q (-(k : ℤ))) = -(passageTime ω (q 0) (q (-(k : ℤ))) : ℝ) := by
    refine tendsto_nhds_unique (hB (q 0) (q (-(k : ℤ)))) (tendsto_const_nhds.congr fun m => ?_)
    have := oppArmDir_passageTime_back_add hb k m
    rw [R418.passageTime_comm ω (q 0) (q (-(k : ℤ)))]
    linarith
  rw [R418.isBusemann_add hB 0 (q 0) (q (-(k : ℤ))), h1]
  ring

/-- If `B(0, z_n) = B(0, w) - T(w, z_n)` along an injective sequence `z_n`, `B` is asymptotically
linear to `r` and `μ` is the rooted shape, then `r + μ` tends to `0` along the directions of `z_n`. -/
theorem oppArmDir_tendsto_abs_add (μ : PlaneNorm) (ω : Config) (hω : IsShapeConfig μ ω)
    (r : Plane →L[ℝ] ℝ) (B : ℤ × ℤ → ℤ × ℤ → ℝ)
    (hlin : Tendsto (fun y : ℤ × ℤ => |B 0 y - r (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0))
    (w : ℤ × ℤ) (zs : ℕ → ℤ × ℤ) (hzs : Function.Injective zs)
    (hid : ∀ n, B 0 (zs n) = B 0 w - (passageTime ω w (zs n) : ℝ)) :
    Tendsto (fun n => |r (unitDir (zs n)) + μ.1 (unitDir (zs n))|) atTop (𝓝 0) := by
  have hesc : Tendsto zs atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact hzs.tendsto_cofinite
  have hN : Tendsto (fun z : ℤ × ℤ => ‖toPlane z‖) cofinite atTop :=
    Shape.tendsto_norm_toPlane_cofinite
  set C : ℝ := |B 0 w| with hC
  have h2 : Tendsto (fun z : ℤ × ℤ => C / ‖toPlane z‖) cofinite (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  have h3 := Faces.calibratedLimit_rooted_tendsto hω w
  have hS : Tendsto (fun z : ℤ × ℤ => |B 0 z - r (toPlane z)| / ‖toPlane z‖ + C / ‖toPlane z‖ +
      |(passageTime ω w z : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0) := by
    simpa using (hlin.add h2).add h3
  refine squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) ?_ (hS.comp hesc)
  filter_upwards [(hN.comp hesc).eventually_gt_atTop 0] with n hpos
  have hid' := hid n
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
    rw [hid']; ring
  have hbound : |r a + μ.1 a| ≤ |B 0 (zs n) - r a| + |B 0 w| +
      |(passageTime ω w (zs n) : ℝ) - μ.1 a| := by
    rw [hdec]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg, abs_sub_comm (μ.1 a)]
  have hdiv : |r a + μ.1 a| / N ≤ |B 0 (zs n) - r a| / N + |B 0 w| / N +
      |(passageTime ω w (zs n) : ℝ) - μ.1 a| / N := by
    rw [← add_div, ← add_div]
    gcongr
  exact hdiv

/-- Accumulation directions of a sequence along which `r + μ → 0` lie on `{r = -μ}`, so the opposite
point lies on the contact arc of `r`. -/
theorem oppArmDir_neg_mem_contactArc (μ : PlaneNorm) (r : Plane →L[ℝ] ℝ) (zs : ℕ → ℤ × ℤ)
    (hlim : Tendsto (fun n => |r (unitDir (zs n)) + μ.1 (unitDir (zs n))|) atTop (𝓝 0))
    (v : Plane) (hv1 : ‖v‖ = 1) (hv : MapClusterPt v atTop (fun n => unitDir (zs n))) :
    -v ∈ contactArc μ r := by
  obtain ⟨ψ, hψ, hconv⟩ := hv.tendsto_subseq
  have h1 := (((r.continuous.add (Convex.continuous_seminorm μ.1)).abs).tendsto v).comp hconv
  have h2 := hlim.comp hψ.tendsto_atTop
  have h4 : r v + μ.1 v = 0 := abs_eq_zero.1 (tendsto_nhds_unique h1 h2)
  refine ⟨by rw [norm_neg, hv1], ?_⟩
  rw [r.map_neg, map_neg_eq_map μ.1]
  linarith

end AhlbergHoffman.A2.EndBoundary
