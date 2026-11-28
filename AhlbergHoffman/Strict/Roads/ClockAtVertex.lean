/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.WindowClock

/-! # Repeated visits cannot have widely separated nominal times

Tracking controls every occurrence
of a selected physical corner, so first-visit selection still leaves the
central interval inside the old bottom-side portion.
-/

@[expose] public noncomputable section

namespace AhlbergHoffman.Strict.Roads

open R415.P1

theorem clock_sub_le_of_same_vertex (R : ParametrizedWalk)
    (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (d offset : Plane) {n r : ℝ}
    (c : Fin 2) (hd : frame d c = 1)
    (hR : ∀ u : ℝ, ‖frame ((1/n) • walkPoint R u - (offset+R.1.2 u • d))‖ ≤ r)
    {i j : ℤ} (hij : R.1.1 i = R.1.1 j) : |R.1.2 i - R.1.2 j| ≤ 2*r := by
  have he (k : ℤ) : |frame (toPlane (R.1.1 k)) c / n - frame offset c - R.1.2 k| ≤ r := by
    have hh := (norm_le_pi_norm (frame ((1/n) • walkPoint R k -
      (offset+R.1.2 k • d))) c).trans (hR k)
    simpa only [walkPoint_int, map_sub, map_add, map_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, hd, mul_one, Real.norm_eq_abs, one_div,
      ← div_eq_inv_mul, sub_sub] using hh
  have hi := abs_le.mp (he i)
  have hj := abs_le.mp (he j)
  rw [hij] at hi
  exact abs_le.mpr ⟨by linarith only [hi.2, hj.1], by linarith only [hi.1, hj.2]⟩

theorem clock_bounds_of_corner_vertex (R : ParametrizedWalk)
    (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (d offset : Plane) {n r : ℝ}
    (hr : 0 ≤ r) (c : Fin 2) (hd : frame d c = 1)
    (hR : ∀ u : ℝ, ‖frame ((1/n) • walkPoint R u - (offset+R.1.2 u • d))‖ ≤ r)
    (hstep : ∀ k : ℤ, R.1.2 (k+1) - R.1.2 k ≤ 3*r)
    {a : ℝ} {v : ℤ × ℤ} (hv : v ∈ (recordWalk R (a-4*r) (a+4*r)).walk.support)
    {i : ℤ} (hi : R.1.1 i = v) : a-9*r ≤ R.1.2 i ∧ R.1.2 i ≤ a+9*r := by
  obtain ⟨j, hj0, hj1, hjv⟩ :=
    (mem_windowWalk_support_iff R (cutParameter_le_lastParameter R (by linarith only [hr])) v).mp hv
  have hj := clock_bounds_of_rounded_cuts R hstep hj0 hj1
  have hh := abs_le.mp (clock_sub_le_of_same_vertex R frame d offset c hd hR (hi.trans hjv.symm))
  constructor <;> linarith only [hj.1, hj.2, hh.1, hh.2]

end AhlbergHoffman.Strict.Roads
