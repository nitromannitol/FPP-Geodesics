/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.VarParamCovariance
public import AhlbergHoffman.A2.PartF.Stmt.VarParam
public import AhlbergHoffman.A2.PartB.CornerFlux.Marked.Speed
public import AhlbergHoffman.A2.PartB.CornerFlux.Marked.Param

/-!
# Bounds for the shifted speed and its primitive

The coefficient comparison in `PartB` applies to every derivative family
whose weighted absolute sum is one. Integration gives both metric bounds.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamCovarianceAux

theorem shiftConst_eq_pow (z : Vertex) :
    Marked.shiftConst z = (2 : ℝ) ^ (z.1.natAbs + z.2.natAbs) := by
  unfold Marked.shiftConst
  rw [← Int.natCast_natAbs, ← Int.natCast_natAbs, ← Nat.cast_add, zpow_natCast]

theorem speed_bounds_of_sum_one (B : Config → ℝ → Cocycle) (ω : Config) (z : Vertex) (t : ℝ)
    (ht : ∑' e : EdgeIndex, edgeCoeff e * |deriv (fun r => edgeValue (B ω r) e) t| = 1) :
    (Marked.shiftConst z)⁻¹ ≤ mShift B ω z t ∧ mShift B ω z t ≤ Marked.shiftConst z := by
  let f (e : EdgeIndex) := edgeCoeff e * |deriv (fun r => edgeValue (B ω r) e) t|
  let g (e : EdgeIndex) := edgeCoeff (shiftEdge z e) * |deriv (fun r => edgeValue (B ω r) e) t|
  let K := Marked.shiftConst z
  have hK : 0 < K := Marked.shiftConst_pos z
  have hf : Summable f := by
    by_contra hn
    have hz := tsum_eq_zero_of_not_summable hn
    have hsum : ∑' e, f e = 1 := ht
    rw [hsum] at hz
    exact one_ne_zero hz
  have hgu : ∀ e, g e ≤ K * f e := by
    intro e
    dsimp [g, f]
    calc _ ≤ (K * edgeCoeff e) * |deriv (fun r => edgeValue (B ω r) e) t| :=
          mul_le_mul_of_nonneg_right (Marked.edgeCoeff_shift_le z e) (abs_nonneg _)
      _ = _ := by ring
  have hfl : ∀ e, f e ≤ K * g e := by
    intro e
    dsimp [g, f]
    calc _ ≤ (K * edgeCoeff (shiftEdge z e)) * |deriv (fun r => edgeValue (B ω r) e) t| :=
          mul_le_mul_of_nonneg_right (Marked.edgeCoeff_le_shift z e) (abs_nonneg _)
      _ = _ := by ring
  have hg : Summable g := Summable.of_nonneg_of_le
    (fun e => mul_nonneg (edgeCoeff_pos _).le (abs_nonneg _)) hgu (Summable.mul_left K hf)
  have hu := Summable.tsum_le_tsum hgu hg (Summable.mul_left K hf)
  have hl := Summable.tsum_le_tsum hfl hf (Summable.mul_left K hg)
  have hsum : ∑' e, f e = 1 := ht
  rw [tsum_mul_left, hsum, mul_one] at hu
  rw [tsum_mul_left, hsum] at hl
  have hl' : 1 ≤ K * mShift B ω z t := hl
  rw [mul_comm] at hl'
  exact ⟨(inv_le_iff_one_le_mul₀ hK).mpr hl', hu⟩

theorem measurable_speed (B : Config → ℝ → Cocycle) (ω : Config) (z : Vertex) :
    Measurable (mShift B ω z) := by
  exact Measurable.tsum fun e => measurable_const.mul (continuous_abs.measurable.comp (measurable_deriv _))

theorem primitive_bounds {L c d : ℝ} {m : ℝ → ℝ} (hm : Measurable m)
    (hbd : ∀ᵐ t ∂volume.restrict (Ioo 0 L), c ≤ m t ∧ m t ≤ d)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ L) :
    c * (t - s) ≤ (∫ x in (0 : ℝ)..t, m x) - (∫ x in (0 : ℝ)..s, m x) ∧
      (∫ x in (0 : ℝ)..t, m x) - (∫ x in (0 : ℝ)..s, m x) ≤ d * (t - s) := by
  refine ⟨Marked.sub_ge_of_bounds hm hbd (fun _ _ => rfl) hs hst ht, ?_⟩
  have hneg : ∀ᵐ t ∂volume.restrict (Ioo 0 L), -d ≤ -m t ∧ -m t ≤ -c := by
    filter_upwards [hbd] with t ht using ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
  have h := Marked.sub_ge_of_bounds hm.neg hneg (fun _ _ => rfl) hs hst ht
  change -d * (t - s) ≤ (∫ x in (0 : ℝ)..t, -m x) - (∫ x in (0 : ℝ)..s, -m x) at h
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_neg] at h
  linarith only [h]

end VarParamCovarianceAux
end AhlbergHoffman.A2.PartF
