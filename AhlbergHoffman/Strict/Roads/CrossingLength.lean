/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.CrossingRegion

/-! # A uniform linear lower bound on the loop-erased central crossing

A supporting form separates the two
endpoints by order n. Each lattice step has Euclidean length one, so loop
deletion cannot destroy the required number of edges.
-/

@[expose] public noncomputable section

open SimpleGraph

namespace AhlbergHoffman.Strict.Roads

open R415.P1

theorem centralCrossing_length_ge (R : ParametrizedWalk)
    (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (d : Plane) (ℓ : Plane →L[ℝ] ℝ)
    {n : ℕ+} {r : ℝ} (hdir : 1/2 ≤ ℓ d)
    (herror : ‖ℓ‖ * ‖frame.symm.toContinuousLinearMap‖ * r ≤ 1/4)
    (hR : ∀ u : ℝ, ‖frame ((1/(n : ℝ)) • walkPoint R u - R.1.2 u • d)‖ ≤ r) :
    (n : ℝ)/(2*(‖ℓ‖+1)) ≤ ((centralCrossing R).walk.length : ℝ) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
  let l := ⌊cutParameter R 99⌋
  let t := ⌈lastParameter R 101⌉
  have hlt : l ≤ t := (Int.floor_mono (cutParameter_le_lastParameter R (by norm_num))).trans
    (Int.floor_le_ceil _)
  have hNt : l + ((t-l).toNat : ℤ) = t := by
    have hh := Int.toNat_of_nonneg (show 0 ≤ t-l by omega)
    omega
  have hclockL : R.1.2 l ≤ 99 := by
    calc _ ≤ R.1.2 (cutParameter R 99) := clock_monotone R (Int.floor_le _)
         _ = 99 := clock_cutParameter R 99
  have hclockT : 101 ≤ R.1.2 t := by
    calc 101 = R.1.2 (lastParameter R 101) := (clock_lastParameter R 101).symm
         _ ≤ _ := clock_monotone R (Int.le_ceil _)
  have he (i : ℤ) : |ℓ ((1/(n : ℝ)) • toPlane (R.1.1 i)) - R.1.2 i * ℓ d| ≤
      ‖ℓ‖ * ‖frame.symm.toContinuousLinearMap‖ * r := by
    have hpos := hR i
    rw [walkPoint_int] at hpos
    have hp : ‖(1/(n : ℝ)) • toPlane (R.1.1 i) - R.1.2 i • d‖ ≤
        ‖frame.symm.toContinuousLinearMap‖ * r := by
      calc _ = ‖frame.symm (frame ((1/(n : ℝ)) • toPlane (R.1.1 i) - R.1.2 i • d))‖ := by
             rw [frame.symm_apply_apply]
           _ ≤ _ := (frame.symm.toContinuousLinearMap.le_opNorm _).trans
             (mul_le_mul_of_nonneg_left hpos (norm_nonneg _))
    have hh := (ℓ.le_opNorm ((1/(n : ℝ)) • toPlane (R.1.1 i) - R.1.2 i • d)).trans
      (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
    simpa only [map_sub, map_smul, smul_eq_mul, Real.norm_eq_abs, mul_assoc] using hh
  have hL := abs_le.mp (he l)
  have hT := abs_le.mp (he t)
  have htime : 2 ≤ R.1.2 t - R.1.2 l := by linarith only [hclockL, hclockT]
  have hprod := mul_le_mul_of_nonneg_right htime (show 0 ≤ ℓ d by linarith only [hdir])
  have hdisp : (n : ℝ)/2 ≤ ℓ (toPlane (R.1.1 t) - toPlane (R.1.1 l)) := by
    have hh : 1/2 ≤ ℓ ((1/(n : ℝ)) • toPlane (R.1.1 t)) -
        ℓ ((1/(n : ℝ)) • toPlane (R.1.1 l)) := by
      nlinarith only [hL.2, hT.1, hprod, hdir, herror]
    simp only [map_smul, smul_eq_mul, one_div, ← div_eq_inv_mul, ← sub_div] at hh
    have hmul := (le_div_iff₀ hn).mp hh
    rw [map_sub]
    linarith only [hmul]
  have hlength := norm_toPlane_sub_le_length (centralCrossing R).walk _
    (centralCrossing R).walk.end_mem_support
  change ‖toPlane (R.1.1 (l+(t-l).toNat)) - toPlane (R.1.1 l)‖ ≤
    ((centralCrossing R).walk.length : ℝ) at hlength
  rw [hNt] at hlength
  have hupper := (le_abs_self _).trans ((ℓ.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hlength (norm_nonneg ℓ)))
  apply (div_le_iff₀ (show 0 < 2*(‖ℓ‖+1) by positivity)).mpr
  have hlen0 : 0 ≤ ((centralCrossing R).walk.length : ℝ) := Nat.cast_nonneg _
  nlinarith only [hdisp, hupper, hlen0]

end AhlbergHoffman.Strict.Roads
