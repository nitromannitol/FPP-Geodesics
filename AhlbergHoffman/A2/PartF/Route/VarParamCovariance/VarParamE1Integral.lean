/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamCovariance.VarParamE1NodeVariation
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.CovRho

/-!
# The shifted parameter as a weighted sum of edge variations

Finite total variation gives integrability of every
edge derivative. The shift bound on the weights permits termwise integration.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamCovarianceAux

theorem rParam_eq_weighted_curveVariation {ω : Config} {B : Config → ℝ → Cocycle}
    (l : Config → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hsum : (∑' e : EdgeIndex, ENNReal.ofReal (edgeCoeff e) *
      eVariationOn (fun s => edgeValue (B ω s) e) (Icc 0 t)) = ENNReal.ofReal t)
    (hderiv : ∀ e : EdgeIndex,
      eVariationOn (fun s => edgeValue (B ω s) e) (Icc 0 t) =
      ENNReal.ofReal (∫ v in (0 : ℝ)..t, |deriv (fun s => edgeValue (B ω s) e) v|))
    (z : Vertex) : ENNReal.ofReal (rParam l B ω z t) =
      ∑' e : EdgeIndex, ENNReal.ofReal (edgeCoeff (shiftEdge z e)) *
        eVariationOn (fun s => edgeValue (B ω s) e) (Icc 0 t) := by
  let V (e : EdgeIndex) := ∫ v in (0 : ℝ)..t, |deriv (fun s => edgeValue (B ω s) e) v|
  have hnn (e : EdgeIndex) : 0 ≤ V e := intervalIntegral.integral_nonneg ht (fun _ _ => abs_nonneg _)
  have hfin : (∑' e : EdgeIndex, ENNReal.ofReal (edgeCoeff e) *
      eVariationOn (fun s => edgeValue (B ω s) e) (Icc 0 t)) ≠ ⊤ := by
    rw [hsum]; exact ENNReal.ofReal_ne_top
  have hbv (e : EdgeIndex) : BoundedVariationOn (fun s => edgeValue (B ω s) e) (Icc 0 t) := by
    change eVariationOn _ _ ≠ ⊤
    intro he
    have hf := ENNReal.ne_top_of_tsum_ne_top hfin e
    rw [he, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr (edgeCoeff_pos e)))] at hf
    exact hf rfl
  have hi (e : EdgeIndex) : IntervalIntegrable
      (fun v => |deriv (fun s => edgeValue (B ω s) e) v|) volume 0 t := by
    have hv : BoundedVariationOn (fun s => edgeValue (B ω s) e) (uIcc 0 t) := by
      rw [uIcc_of_le ht]; exact hbv e
    exact hv.intervalIntegrable_deriv.abs
  have hs : Summable (fun e => edgeCoeff e * V e) := by
    have hh := ENNReal.summable_toReal hfin
    have he (e : EdgeIndex) :
        (ENNReal.ofReal (edgeCoeff e) * eVariationOn (fun s => edgeValue (B ω s) e) (Icc 0 t)).toReal =
          edgeCoeff e * V e := by
      rw [hderiv, ENNReal.toReal_mul, ENNReal.toReal_ofReal (edgeCoeff_pos e).le,
        ENNReal.toReal_ofReal (hnn e)]
    simpa only [he] using hh
  have hshift : Summable (fun e => edgeCoeff (shiftEdge z e) * V e) :=
    (hs.mul_left ((2 : ℝ) ^ (|z.1| + |z.2|))).of_nonneg_of_le
      (fun e => mul_nonneg (edgeCoeff_pos _).le (hnn e)) (fun e => by
        calc edgeCoeff (shiftEdge z e) * V e ≤
            ((2 : ℝ) ^ (|z.1| + |z.2|) * edgeCoeff e) * V e :=
              mul_le_mul_of_nonneg_right (edgeCoeff_shiftEdge_le z e) (hnn e)
          _ = _ := mul_assoc _ _ _)
  have hr : rParam l B ω z t = ∑' e, edgeCoeff (shiftEdge z e) * V e := by
    unfold rParam mShift
    rw [intervalIntegral.integral_of_le ht]
    have hint (e : EdgeIndex) : Integrable (fun v => edgeCoeff (shiftEdge z e) *
        |deriv (fun s => edgeValue (B ω s) e) v|) (volume.restrict (Ioc 0 t)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp ((hi e).const_mul _)
    have hnorm (e : EdgeIndex) : ∫ v, ‖edgeCoeff (shiftEdge z e) *
        |deriv (fun s => edgeValue (B ω s) e) v|‖ ∂(volume.restrict (Ioc 0 t)) =
          edgeCoeff (shiftEdge z e) * V e := by
      rw [show V e = ∫ v in (0 : ℝ)..t, |deriv (fun s => edgeValue (B ω s) e) v| from rfl,
        intervalIntegral.integral_of_le ht, ← integral_const_mul]
      congr 1
      funext v
      exact Real.norm_of_nonneg (mul_nonneg (edgeCoeff_pos _).le (abs_nonneg _))
    have hh := integral_tsum_of_summable_integral_norm hint (by simpa only [hnorm] using hshift)
    rw [← hh]
    exact tsum_congr fun e => by
      dsimp only [V]
      rw [integral_const_mul, intervalIntegral.integral_of_le ht]
  rw [hr, ENNReal.ofReal_tsum_of_nonneg
    (fun e => mul_nonneg (edgeCoeff_pos _).le (hnn e)) hshift]
  apply tsum_congr
  intro e
  rw [hderiv, ENNReal.ofReal_mul (edgeCoeff_pos _).le]

end VarParamCovarianceAux
end AhlbergHoffman.A2.PartF
