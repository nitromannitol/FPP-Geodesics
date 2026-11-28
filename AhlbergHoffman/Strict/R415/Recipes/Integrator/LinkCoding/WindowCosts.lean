/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.PeriodCosts
import AhlbergHoffman.Strict.R415.Recipes.Primary.Measurable

/-! # Integrability on bounded nominal wall windows

This is a qualitative
integrability argument. It supplies no structural bound proportional to β.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding

def physicalPrimitive (env : Config) (R : ParametrizedWalk) : ℝ → ℝ :=
  Roads.interpolateSequence (Roads.costPrimitive env R)

theorem monotone_physicalPrimitive (env : Config) (R : ParametrizedWalk) :
    Monotone (physicalPrimitive env R) := by
  apply Roads.monotone_interpolateSequence
  apply monotone_int_of_le_succ
  intro k
  unfold Roads.costPrimitive
  rw [Roads.integerPrimitive_add_one]
  exact le_add_of_nonneg_right (NNReal.coe_nonneg _)

theorem roadPeriodCost_eq_primitive (env : Config) (R : ParametrizedWalk) (i : ℤ) :
    roadPeriodCost env R i = physicalPrimitive env R (cutParameter R ((i : ℝ) + 1)) -
      physicalPrimitive env R (cutParameter R i) := by
  simpa only [roadPeriodCost, Roads.fractionalOccurrenceCost, Roads.occurrenceOverlap,
    Int.cast_add, Int.cast_one, physicalPrimitive] using Roads.fractionalOccurrenceCost_eq_primitive env R
      (P1.cutParameter_mono R (show (i : ℝ) ≤ (i : ℝ) + 1 by linarith))

theorem sum_periodCost_eq_primitive (env : Config) (R : ParametrizedWalk) {a b : ℤ} (hab : a ≤ b) :
    (∑ i ∈ Finset.Icc a b, roadPeriodCost env R i) =
      physicalPrimitive env R (cutParameter R ((b : ℝ) + 1)) - physicalPrimitive env R (cutParameter R a) := by
  simp_rw [roadPeriodCost_eq_primitive]
  simpa only [Int.cast_add, Int.cast_one] using Roads.sum_Icc_telescope
    (fun i : ℤ => physicalPrimitive env R (cutParameter R i)) hab

theorem abs_primitive_sub_le_periodCosts (env : Config) (R : ParametrizedWalk) (M : ℕ)
    (u v : ℝ) (hu : |R.1.2 u| ≤ (M : ℝ)) (hv : |R.1.2 v| ≤ (M : ℝ)) :
    |physicalPrimitive env R v - physicalPrimitive env R u| ≤
      ∑ i ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), roadPeriodCost env R i := by
  have bounds (t : ℝ) (ht : |R.1.2 t| ≤ (M : ℝ)) :
      cutParameter R (-(M : ℝ)) ≤ t ∧ t ≤ cutParameter R ((M : ℝ) + 1) := by
    exact ⟨(P1.cutParameter_le_iff R _ _).mpr (abs_le.mp ht).1,
      ((P1.lt_cutParameter_iff R _ _).mpr ((abs_le.mp ht).2.trans_lt (by linarith))).le⟩
  have hmono := monotone_physicalPrimitive env R
  have hu0 := hmono (bounds u hu).1
  have hu1 := hmono (bounds u hu).2
  have hv0 := hmono (bounds v hv).1
  have hv1 := hmono (bounds v hv).2
  rw [sum_periodCost_eq_primitive env R (show -(M : ℤ) ≤ (M : ℤ) by omega)]
  simp only [Int.cast_neg, Int.cast_natCast]
  exact abs_le.mpr ⟨by linarith only [hv0, hu1], by linarith only [hv1, hu0]⟩

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]

open AhlbergHoffman.Strict.R415.Integrator

theorem integrable_wall_form_of_clock_bound (hPF : IsIIDWeights P F) (I : Run P p S)
    (w : WorldKey) (j : ℤ) (h : Plane →L[ℝ] ℝ) (u : I.Ω → ℝ) (hu : Measurable u)
    (M : ℕ) (hb : ∀ ω, |(Links.wall I w j ω).1.2 (u ω)| ≤ (M : ℝ)) :
    Integrable (fun ω => h (walkPoint (Links.wall I w j ω) (u ω))) (I.Q F) := by
  let r := Gauges.wallCopy I w j
  let D := ∑ a : Fin (I.plan.phaseSize : ℕ),
    ‖toPlane (Gauges.nominalOrigin I r + Gauges.offsetVector I (I.periods (Gauges.copyOrientation I r)) a)‖
  let C := (I.n : ℝ) * (‖I.plan.g.frame.symm.toContinuousLinearMap‖ * |(I.plan.g.s : ℝ) / 1000| +
    (M : ℝ) * ‖copyDirection I r‖) + D
  have hm := Primary.measurable_form_walkPoint h (measurable_road I w r) hu
  apply (integrable_const (‖h‖ * C)).mono' hm.aestronglyMeasurable
  filter_upwards [ae_road_tracking hPF I w r] with ω hω
  have hd : ‖toPlane (Gauges.displacement I r ω)‖ ≤ D :=
    Finset.single_le_sum (fun a _ => norm_nonneg
      (toPlane (Gauges.nominalOrigin I r + Gauges.offsetVector I (I.periods (Gauges.copyOrientation I r)) a)))
        (Finset.mem_univ (Gauges.phase I r ω))
  have ht := Roads.norm_le_of_tracking I.plan.g.frame (copyDirection I r)
    ((I.plan.g.s : ℝ) / 1000) ((Links.wall I w j ω).1.2 (u ω)) (hω (u ω))
  have hx : ‖walkPoint (Links.wall I w j ω) (u ω)‖ ≤ C := by
    calc
      _ ≤ ‖walkPoint (Links.wall I w j ω) (u ω) - toPlane (Gauges.displacement I r ω)‖ +
          ‖toPlane (Gauges.displacement I r ω)‖ := norm_le_norm_sub_add _ _
      _ ≤ C := add_le_add (ht.trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hb ω) (norm_nonneg (copyDirection I r))))
          (by positivity))) hd
  exact (h.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))

theorem integrable_wall_rawCost_of_clock_bounds (hPF : IsIIDWeights P F) (I : Run P p S)
    (w : WorldKey) (j : ℤ) (h : Plane →L[ℝ] ℝ) (u v : I.Ω → ℝ) (hu : Measurable u) (hv : Measurable v)
    (M : ℕ) (hub : ∀ ω, |(Links.wall I w j ω).1.2 (u ω)| ≤ (M : ℝ))
    (hvb : ∀ ω, |(Links.wall I w j ω).1.2 (v ω)| ≤ (M : ℝ)) :
    Integrable (fun ω => P2.rawOccurrenceCost h (Gauges.environment I w ω) (Links.wall I w j ω)
      (u ω) (v ω)) (I.Q F) := by
  have he : Measurable (Gauges.environment I w) := World.measurable_environment _ _
  have hR := measurable_road I w (Gauges.wallCopy I w j)
  have hcost : Integrable (fun ω => ∑ i ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      roadPeriodCost (Gauges.environment I w ω) (Links.wall I w j ω) i) (I.Q F) :=
    integrable_finsetSum _ (fun i _ => integrable_wall_periodCost hPF I w j i)
  have hprimitive : Integrable (fun ω => physicalPrimitive (Gauges.environment I w ω) (Links.wall I w j ω) (v ω) -
      physicalPrimitive (Gauges.environment I w ω) (Links.wall I w j ω) (u ω)) (I.Q F) := by
    have hm := Primary.measurable_rawOccurrenceCost (0 : Plane →L[ℝ] ℝ) he hR hu hv
    have hm' : Measurable (fun ω => physicalPrimitive (Gauges.environment I w ω) (Links.wall I w j ω) (v ω) -
        physicalPrimitive (Gauges.environment I w ω) (Links.wall I w j ω) (u ω)) := by
      simpa only [P2.rawOccurrenceCost, P2.signedOccurrencePrimitive, zero_apply,
        sub_zero, physicalPrimitive, Links.wall] using hm
    apply hcost.mono' hm'.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun ω => by
      simpa only [Real.norm_eq_abs] using
        abs_primitive_sub_le_periodCosts (Gauges.environment I w ω) (Links.wall I w j ω) M (u ω) (v ω) (hub ω) (hvb ω)
  have hi := (hprimitive.sub (integrable_wall_form_of_clock_bound hPF I w j h v hv M hvb)).add
    (integrable_wall_form_of_clock_bound hPF I w j h u hu M hub)
  apply hi.congr
  filter_upwards [] with ω
  simp only [P2.rawOccurrenceCost, P2.signedOccurrencePrimitive, physicalPrimitive,
    Pi.add_apply, Pi.sub_apply]
  ring

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding
