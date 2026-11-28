/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Common
public import AhlbergHoffman.A2.Shape.NormAux
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # Summability of the corner variation weights and their mean passage times -/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2.PartB.CornerFlux

private theorem hasSum_axisCoeff :
    HasSum (fun k : ℤ => (2 : ℝ) ^ (-|k|)) 3 := by
  have hgeom : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := by
    simpa only [show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] using
      hasSum_geometric_of_norm_lt_one (ξ := (1 / 2 : ℝ)) (by norm_num)
  have hp : HasSum (fun n : ℕ => (2 : ℝ) ^ (-|(n : ℤ)|)) 2 := by
    convert hgeom using 1
    ext n
    simp only [abs_of_nonneg (Int.natCast_nonneg n), zpow_neg, zpow_natCast,
      one_div, inv_pow]
  have hn : HasSum (fun n : ℕ => (2 : ℝ) ^ (-|-(n + 1 : ℤ)|)) 1 := by
    convert hgeom.mul_left (1 / 2) using 1
    · ext n
      rw [abs_neg, abs_of_nonneg (show 0 ≤ (n : ℤ) + 1 by omega)]
      rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by simp only [Nat.cast_add, Nat.cast_one]]
      simp only [zpow_neg, zpow_natCast, pow_succ, mul_inv_rev, one_div, inv_pow]
    · norm_num
  simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using
    (HasSum.of_nat_of_neg_add_one (f := fun k : ℤ => (2 : ℝ) ^ (-|k|)) hp hn)

/-- The weights over all oriented positive edges have total sum 18. -/
theorem hasSum_edgeCoeff : HasSum edgeCoeff 18 := by
  let f : ℤ → ℝ := fun k => (2 : ℝ) ^ (-|k|)
  have hf : HasSum f 3 := hasSum_axisCoeff
  have hprod : Summable (fun v : Vertex => f v.1 * f v.2) :=
    hf.summable.mul_of_nonneg hf.summable
      (fun k => le_of_lt (zpow_pos (by norm_num) _))
      (fun k => le_of_lt (zpow_pos (by norm_num) _))
  have hv : HasSum (fun v : Vertex => f v.1 * f v.2) 9 := by
    simpa only [show (3 : ℝ) * 3 = 9 by norm_num] using hf.mul hf hprod
  have htwo : HasSum (fun _ : Fin 2 => (1 : ℝ)) 2 := by
    simpa using (hasSum_fintype (fun _ : Fin 2 => (1 : ℝ)))
  have he : Summable (fun e : EdgeIndex => (f e.1.1 * f e.1.2) * (1 : ℝ)) :=
    hprod.mul_of_nonneg htwo.summable
      (fun v => mul_nonneg (le_of_lt (zpow_pos (by norm_num) _))
        (le_of_lt (zpow_pos (by norm_num) _))) (fun _ => by norm_num)
  convert hv.mul htwo he using 1
  · ext e
    simp only [edgeCoeff, f, mul_one, neg_add_rev]
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  · norm_num

theorem summable_edgeCoeff : Summable edgeCoeff := hasSum_edgeCoeff.summable

/-- Stationarity makes the mean edge passage time depend only on its orientation. -/
theorem integral_edge_passageTime_eq {P : Measure Config} (hP : IsTranslationInvariant P)
    (e : EdgeIndex) :
    (∫ ω, (passageTime ω e.1 (edgeHead e) : ℝ) ∂P) =
      meanPT P (if e.2 = 0 then (1, 0) else (0, 1)) := by
  exact integral_passageTime_add_eq_meanPT hP _ _

/-- The deterministic right side of the path's expectation bound is a convergent series. -/
theorem summable_edgeCoeff_integral_passageTime {P : Measure Config}
    (hP : IsTranslationInvariant P) :
    Summable (fun e : EdgeIndex =>
      edgeCoeff e * ∫ ω, (passageTime ω e.1 (edgeHead e) : ℝ) ∂P) := by
  have hnn (e : EdgeIndex) :
      0 ≤ edgeCoeff e * ∫ ω, (passageTime ω e.1 (edgeHead e) : ℝ) ∂P :=
    mul_nonneg (le_of_lt (edgeCoeff_pos e))
      (integral_nonneg (fun _ => NNReal.coe_nonneg _))
  apply Summable.of_nonneg_of_le hnn _
    (summable_edgeCoeff.mul_right (meanPT P (1, 0) + meanPT P (0, 1)))
  intro e
  rw [integral_edge_passageTime_eq hP]
  apply mul_le_mul_of_nonneg_left _ (le_of_lt (edgeCoeff_pos e))
  split_ifs
  · exact le_add_of_nonneg_right (meanPT_nonneg (0, 1))
  · exact le_add_of_nonneg_left (meanPT_nonneg (1, 0))

end AhlbergHoffman.A2.PartB.CornerFlux
