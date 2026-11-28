/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Nominal

/-! # Bounded meetings of the actual two road directions

A common nominal center gives
integer clock windows of radius eight, independent of the label and phase.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison

open AhlbergHoffman.Strict.R415.Integrator Roads Deterministic.Slots

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

def TracksAt (I : Run P p S) (x : Plane) (o : Fin 2) (k : ℤ)
    (R : ParametrizedWalk) (ρ : ℝ) : Prop :=
  ∀ u : ℝ, ‖networkFrame I.plan.g ((1 / (I.n : ℝ)) • (walkPoint R u - x)) -
    (R.1.2 u - k) • Pi.single o (1 : ℝ)‖ ≤ ρ

theorem tracksAt_change_center (I : Run P p S) (x y : Plane) (o : Fin 2) (k : ℤ)
    (R : ParametrizedWalk) (hR : TracksAt I x o k R 2)
    (hxy : ‖networkFrame I.plan.g ((1 / (I.n : ℝ)) • (x-y))‖ ≤ 2) :
    TracksAt I y o k R 4 := by
  intro u
  have he : networkFrame I.plan.g ((1 / (I.n : ℝ)) • (walkPoint R u - y)) -
      (R.1.2 u-k) • Pi.single o (1 : ℝ) =
      (networkFrame I.plan.g ((1 / (I.n : ℝ)) • (walkPoint R u-x)) -
        (R.1.2 u-k) • Pi.single o (1 : ℝ)) +
      networkFrame I.plan.g ((1 / (I.n : ℝ)) • (x-y)) := by
    simp only [smul_sub, map_sub, map_smul]
    module
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add (hR u) hxy).trans (by norm_num))

theorem axes_determinant_ne (frame : Plane ≃L[ℝ] (Fin 2 → ℝ))
    (o o' : Fin 2) (hne : o ≠ o') :
    frame.symm (Pi.single o 1) 0 * frame.symm (Pi.single o' 1) 1 -
      frame.symm (Pi.single o 1) 1 * frame.symm (Pi.single o' 1) 0 ≠ 0 := by
  fin_cases o <;> fin_cases o'
  · exact (hne rfl).elim
  · exact P1.frame_axes_determinant_ne_zero frame
  · intro h
    change frame.symm (Pi.single 1 1) 0 * frame.symm (Pi.single 0 1) 1 -
      frame.symm (Pi.single 1 1) 1 * frame.symm (Pi.single 0 1) 0 = 0 at h
    apply P1.frame_axes_determinant_ne_zero frame
    linear_combination -h
  · exact (hne rfl).elim

theorem centered_tracking_frame (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (n : ℝ)
    (x : Plane) (T : ParametrizedWalk) (d : Fin 2) (a : ℤ) (u : ℝ) :
    frame ((1 / n) • walkPoint T u -
      ((1 / n) • x - (a : ℝ) • frame.symm (Pi.single d 1) +
        T.1.2 u • frame.symm (Pi.single d 1))) =
      frame ((1 / n) • (walkPoint T u-x)) -
        (T.1.2 u-a) • Pi.single d (1 : ℝ) := by
  simp only [map_sub, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_sub]
  module

theorem roads_meet_of_centered_tracking (N : Plane ≃L[ℝ] (Fin 2 → ℝ))
    (n : ℝ) (hn : 0 < n) (x : Plane)
    (R S' : ParametrizedWalk) (o o' : Fin 2) (k k' : ℤ) (hne : o ≠ o')
    (hR : ∀ u, ‖N ((1 / n) • (walkPoint R u-x)) - (R.1.2 u-k) • Pi.single o (1 : ℝ)‖ ≤ 4)
    (hS : ∀ u, ‖N ((1 / n) • (walkPoint S' u-x)) - (S'.1.2 u-k') • Pi.single o' (1 : ℝ)‖ ≤ 4) :
    ∃ i j : ℤ, R.1.1 i = S'.1.1 j := by
  apply P1.roads_meet_of_frame_tracking R S' N n hn
    ((1 / n) • x - (k : ℝ) • N.symm (Pi.single o 1))
    ((1 / n) • x - (k' : ℝ) • N.symm (Pi.single o' 1))
    (N.symm (Pi.single o 1)) (N.symm (Pi.single o' 1)) 4 4
    (axes_determinant_ne N o o' hne)
    (fun u => by rw [centered_tracking_frame]; exact hR u)
    (fun u => by rw [centered_tracking_frame]; exact hS u)

theorem axes_coefficients_le (o o' : Fin 2) (hne : o ≠ o') (a b : ℝ)
    (h : ‖a • (Pi.single o (1 : ℝ) : Fin 2 → ℝ) - b • Pi.single o' (1 : ℝ)‖ ≤ 8) :
    |a| ≤ 8 ∧ |b| ≤ 8 := by
  let v : Fin 2 → ℝ := a • Pi.single o (1 : ℝ) - b • Pi.single o' (1 : ℝ)
  have h0 : ‖v o‖ ≤ 8 := (norm_le_pi_norm v o).trans h
  have h1 : ‖v o'‖ ≤ 8 := (norm_le_pi_norm v o').trans h
  dsimp only [v] at h0 h1
  constructor
  · simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne hne, mul_one, mul_zero, sub_zero, Real.norm_eq_abs] using h0
  · simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne hne.symm, mul_one, mul_zero, zero_sub, Real.norm_eq_abs, abs_neg] using h1

theorem meeting_windows_of_centered_tracking (N : Plane ≃L[ℝ] (Fin 2 → ℝ))
    (n : ℝ) (x : Plane) (R S' : ParametrizedWalk) (o o' : Fin 2) (k k' : ℤ)
    (hne : o ≠ o')
    (hR : ∀ u, ‖N ((1 / n) • (walkPoint R u-x)) - (R.1.2 u-k) • Pi.single o (1 : ℝ)‖ ≤ 4)
    (hS : ∀ u, ‖N ((1 / n) • (walkPoint S' u-x)) - (S'.1.2 u-k') • Pi.single o' (1 : ℝ)‖ ≤ 4)
    (i j : ℤ) (hij : R.1.1 i = S'.1.1 j) :
    P1.windowMeeting ((k : ℝ)-8) (k+8) ((k' : ℝ)-8) (k'+8) (R,S') i j := by
  have hv : walkPoint R (i : ℝ) = walkPoint S' (j : ℝ) := by
    rw [P1.walkPoint_int, P1.walkPoint_int, hij]
  have hr := hR i
  have hs := hS j
  rw [← hv] at hs
  let q := N ((1 / n) • (walkPoint R i-x))
  let a := R.1.2 i-(k : ℝ)
  let b := S'.1.2 j-(k' : ℝ)
  have he : a • Pi.single o (1 : ℝ) - b • Pi.single o' (1 : ℝ) =
      (q-b • Pi.single o' (1 : ℝ)) - (q-a • Pi.single o (1 : ℝ)) := by module
  have hn : ‖a • Pi.single o (1 : ℝ) - b • Pi.single o' (1 : ℝ)‖ ≤ 8 := by
    rw [he]
    exact (norm_sub_le _ _).trans ((add_le_add hs hr).trans (by norm_num))
  have hb := axes_coefficients_le o o' hne a b hn
  have ha0 := (abs_le.mp hb.1).1
  have ha1 := (abs_le.mp hb.1).2
  have hb0 := (abs_le.mp hb.2).1
  have hb1 := (abs_le.mp hb.2).2
  change -8 ≤ R.1.2 i-k at ha0
  change R.1.2 i-k ≤ 8 at ha1
  change -8 ≤ S'.1.2 j-k' at hb0
  change S'.1.2 j-k' ≤ 8 at hb1
  refine ⟨?_,?_,?_,?_,hij⟩
  · linarith only [ha0]
  · linarith only [ha1]
  · linarith only [hb0]
  · linarith only [hb1]

theorem windowMeeting_of_tracking (I : Run P p S) (x : Plane)
    (R S' : ParametrizedWalk) (o o' : Fin 2) (k k' : ℤ) (hne : o ≠ o')
    (hR : TracksAt I x o k R 4) (hS : TracksAt I x o' k' S' 4) :
    ∃ i j : ℤ, P1.windowMeeting ((k : ℝ)-8) (k+8) ((k' : ℝ)-8) (k'+8) (R,S') i j := by
  obtain ⟨i,j,hij⟩ := roads_meet_of_centered_tracking (networkFrame I.plan.g) (I.n : ℝ)
    (by exact_mod_cast I.n.pos) x R S' o o' k k' hne hR hS
  exact ⟨i,j,meeting_windows_of_centered_tracking (networkFrame I.plan.g) (I.n : ℝ)
    x R S' o o' k k' hne hR hS i j hij⟩

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison
