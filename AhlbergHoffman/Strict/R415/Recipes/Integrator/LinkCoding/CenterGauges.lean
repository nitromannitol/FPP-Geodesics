/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.WindowCosts
import AhlbergHoffman.Strict.R415.Recipes.Primary.Measurable
import Mathlib.MeasureTheory.Function.Floor

/-! # Integrable gauges and arms at the actual wall centers

Finite phase
values bound all nominal center windows deterministically. Interpolation
then uses only finitely many integrable marked gauges and integrable
physical window costs. These are qualitative bounds, not the Cβ estimate.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]

open AhlbergHoffman.Strict.R415.Integrator

theorem measurable_lowerOccurrence (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) :
    Measurable (Links.lowerOccurrence I w j row) :=
  P1.measurable_cutParameter.comp ((measurable_road I w (Gauges.wallCopy I w j)).prodMk
    ((Primary.measurable_clock (measurable_road I w (Gauges.wallCopy I w j))
      (measurable_center I w j row)).sub_const _))

theorem measurable_upperOccurrence (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) :
    Measurable (Links.upperOccurrence I w j row) :=
  P1.measurable_lastParameter.comp ((measurable_road I w (Gauges.wallCopy I w j)).prodMk
    ((Primary.measurable_clock (measurable_road I w (Gauges.wallCopy I w j))
      (measurable_center I w j row)).add_const _))

theorem exists_center_window_clock_bound (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) :
    ∃ M : ℕ, ∀ ω : I.Ω,
      |(Links.wall I w j ω).1.2 (Links.center I w j row ω)| ≤ (M : ℝ) ∧
      |(Links.wall I w j ω).1.2 (Links.lowerOccurrence I w j row ω)| ≤ (M : ℝ) ∧
      |(Links.wall I w j ω).1.2 (Links.upperOccurrence I w j row ω)| ≤ (M : ℝ) := by
  let r := Gauges.wallCopy I w j
  let level (a : Fin (I.plan.phaseSize : ℕ)) := row -
    (Links.coordinates I w (toPlane (Gauges.nominalOrigin I r +
      Gauges.offsetVector I (I.periods (Gauges.copyOrientation I r)) a))).2
  let D := ∑ a, |level a|
  obtain ⟨M, hM⟩ := exists_nat_ge (D + |(I.plan.g.s : ℝ) / 25|)
  refine ⟨M, fun ω => ?_⟩
  have hc : (Links.wall I w j ω).1.2 (Links.center I w j row ω) = level (Gauges.phase I r ω) :=
    P1.clock_cutParameter _ _
  have hd : |level (Gauges.phase I r ω)| ≤ D :=
    Finset.single_le_sum (fun a _ => abs_nonneg (level a)) (Finset.mem_univ _)
  have hbase : |(Links.wall I w j ω).1.2 (Links.center I w j row ω)| + |(I.plan.g.s : ℝ) / 25| ≤ (M : ℝ) := by
    rw [hc]
    exact (add_le_add hd le_rfl).trans hM
  refine ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hbase, ?_, ?_⟩
  · rw [Links.lowerOccurrence, P1.clock_cutParameter]
    exact (abs_sub _ _).trans hbase
  · rw [Links.upperOccurrence, P1.clock_lastParameter]
    have ht : |(Links.wall I w j ω).1.2 (Links.center I w j row ω) + (I.plan.g.s : ℝ) / 25| ≤
        |(Links.wall I w j ω).1.2 (Links.center I w j row ω)| + |(I.plan.g.s : ℝ) / 25| := by
      simpa only [Real.norm_eq_abs] using norm_add_le
        ((Links.wall I w j ω).1.2 (Links.center I w j row ω)) ((I.plan.g.s : ℝ) / 25)
    exact ht.trans hbase

theorem integrable_wall_interpolatedGauge_of_clock_bound (hPF : IsIIDWeights P F) (I : Run P p S)
    (w : WorldKey) (j : ℤ) (h : Plane →L[ℝ] ℝ) (g : ℤ → I.Ω → ℝ)
    (hg : ∀ k, Measurable (g k)) (hgi : ∀ k, Integrable (g k) (I.Q F))
    (u : I.Ω → ℝ) (hu : Measurable u) (M : ℕ)
    (hub : ∀ ω, |(Links.wall I w j ω).1.2 (u ω)| ≤ (M : ℝ)) :
    Integrable (fun ω => P2.interpolatedGauge h (Gauges.environment I w ω) (Links.wall I w j ω)
      (fun k => g k ω) (u ω)) (I.Q F) := by
  let R := Links.wall I w j
  let k (ω : I.Ω) : ℤ := ⌊(R ω).1.2 (u ω)⌋
  have hR := measurable_road I w (Gauges.wallCopy I w j)
  have hk : Measurable k := Int.measurable_floor.comp (Primary.measurable_clock hR hu)
  have hkval : Measurable (fun ω => (k ω : ℝ)) := (measurable_of_countable (fun k : ℤ => (k : ℝ))).comp hk
  have hkbound (ω : I.Ω) : |(k ω : ℝ)| ≤ ((M + 2 : ℕ) : ℝ) := by
    have h0 := Int.floor_le ((R ω).1.2 (u ω))
    have h1 := Int.lt_floor_add_one ((R ω).1.2 (u ω))
    have hb := abs_le.mp (hub ω)
    dsimp only [k]
    push_cast
    exact abs_le.mpr ⟨by linarith only [h1, hb.1], by linarith only [h0, hb.2]⟩
  have hksucc (ω : I.Ω) : |((k ω : ℝ) + 1)| ≤ ((M + 2 : ℕ) : ℝ) := by
    have h0 := Int.floor_le ((R ω).1.2 (u ω))
    have h1 := Int.lt_floor_add_one ((R ω).1.2 (u ω))
    have hb := abs_le.mp (hub ω)
    dsimp only [k]
    push_cast
    exact abs_le.mpr ⟨by linarith only [h1, hb.1], by linarith only [h0, hb.2]⟩
  let V : Finset ℤ := Finset.Icc (-(M : ℤ) - 1) ((M : ℤ) + 1)
  have hkV (ω : I.Ω) : k ω ∈ V := by
    have h0 := Int.floor_le ((R ω).1.2 (u ω))
    have h1 := Int.lt_floor_add_one ((R ω).1.2 (u ω))
    have hb := abs_le.mp (hub ω)
    simp only [V, Finset.mem_Icc]
    constructor
    · exact_mod_cast (show -(M : ℝ) - 1 ≤ (k ω : ℝ) by linarith only [h1, hb.1])
    · exact_mod_cast (show (k ω : ℝ) ≤ (M : ℝ) + 1 by linarith only [h0, hb.2])
  have hgm (shift : ℤ) : Integrable (fun ω => g (k ω + shift) ω) (I.Q F) :=
    integrable_finite_selection (I.Q F) (fun a : V => g (a.val + shift))
      (fun a => hg (a.val + shift)) (fun a => hgi (a.val + shift))
      (fun ω => ⟨k ω, hkV ω⟩) (hk.subtype_mk)
  have hg0 : Integrable (fun ω => g (k ω) ω) (I.Q F) := by simpa only [add_zero] using hgm 0
  have hg1 := hgm 1
  let a (ω : I.Ω) := cutParameter (R ω) (k ω)
  let b (ω : I.Ω) := cutParameter (R ω) ((k ω : ℝ) + 1)
  have ha : Measurable a := P1.measurable_cutParameter.comp (hR.prodMk hkval)
  have hb : Measurable b := P1.measurable_cutParameter.comp (hR.prodMk (hkval.add_const 1))
  have hab (ω : I.Ω) : |(R ω).1.2 (a ω)| ≤ ((M + 2 : ℕ) : ℝ) := by
    rw [P1.clock_cutParameter]
    exact hkbound ω
  have hbb (ω : I.Ω) : |(R ω).1.2 (b ω)| ≤ ((M + 2 : ℕ) : ℝ) := by
    rw [P1.clock_cutParameter]
    exact hksucc ω
  have hu' (ω : I.Ω) : |(R ω).1.2 (u ω)| ≤ ((M + 2 : ℕ) : ℝ) :=
    (hub ω).trans (by exact_mod_cast (show M ≤ M + 2 by omega))
  have hraw := integrable_wall_rawCost_of_clock_bounds hPF I w j h a u ha hu (M + 2) hab hu'
  have hperiod := integrable_wall_rawCost_of_clock_bounds hPF I w j h a b ha hb (M + 2) hab hbb
  have hcoef : Measurable (fun ω => (R ω).1.2 (u ω) - (k ω : ℝ)) :=
    (Primary.measurable_clock hR hu).sub hkval
  have hproduct := ((hperiod.sub hg1).add hg0).bdd_mul hcoef.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun ω => show ‖(R ω).1.2 (u ω) - (k ω : ℝ)‖ ≤ (1 : ℝ) by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
      have hlt := Int.lt_floor_add_one ((R ω).1.2 (u ω))
      linarith only [hlt]))
  apply ((hg0.add hraw).sub hproduct).congr
  filter_upwards [] with ω
  simp only [P2.interpolatedGauge, P2.gaugeInPeriod, P2.correctedPeriod,
    R, k, a, b, Pi.add_apply, Pi.sub_apply]

variable (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem integrable_centerGauge (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) :
    Integrable (fun ω => Links.interpolatedGauge hPF hp hMoment hμ I w j ω (Links.center I w j row ω)) (I.Q F) := by
  obtain ⟨M, hM⟩ := exists_center_window_clock_bound I w j row
  exact integrable_wall_interpolatedGauge_of_clock_bound hPF I w j I.f.h
    (fun k => Gauges.gauge hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, k, 0))
    (fun k => measurable_gauge hPF hp hMoment hμ I _) (fun k => integrable_gauge hPF hp hMoment hμ I _)
    (Links.center I w j row) (measurable_center I w j row) M (fun ω => (hM ω).1)

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding
