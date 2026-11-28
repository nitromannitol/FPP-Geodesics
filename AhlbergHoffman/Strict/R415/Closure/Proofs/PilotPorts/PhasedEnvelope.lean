/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts.LinkMeasurability
import Mathlib.Tactic

/-! # The negative part of the phased slot link is dominated by its envelope

These are the bound of the center error, the lower bound of the registered cost and the envelope
bound of the negative registered value, with the phased gauge in place of a deterministic
registration. The
registration only enters through the interpolation identity of the center gauge, which holds
unchanged for the phased marked gauges with the
phased marked errors `phasedMarkedError`; the clock windows of the slot (`MeanSide`), the wall
defect bounds and the calibrated lower bound of the physical cost are the old ones.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts

open Integrator Recipes Recipes.Integrator.LinkCoding.MomentEstimates

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The phased interpolated gauge minus the wall potential, through the phased marked errors. -/
theorem phasedInterpolatedGauge_error (I : Run P p S) (w : WorldKey) (j : ℤ) (ω : I.Ω) (u : ℝ) :
    let R := Links.wall I w j ω
    let k := ⌊R.1.2 u⌋
    let θ := R.1.2 u - (k : ℝ)
    Closure.Improvement.phasedInterpolatedGauge hPF hp hMoment hμ I w j ω u -
      wallPotential hPF hp hMoment hμ I w j ω u =
        (1-θ) * Closure.phasedMarkedError hPF hp hMoment hμ I w (j,k) ω +
        θ * Closure.phasedMarkedError hPF hp hMoment hμ I w (j,k+1) ω +
        wallSignedDefect hPF hp hMoment hμ I w j ω (cutParameter R k) u -
        θ * wallSignedDefect hPF hp hMoment hμ I w j ω (cutParameter R k)
          (cutParameter R (k+1 : ℤ)) := by
  intro R k θ
  have hm (k' : ℤ) : Closure.phasedMarkedError hPF hp hMoment hμ I w (j, k') ω =
      Closure.Improvement.phasedGauge hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, k', 0) ω -
        wallPotential hPF hp hMoment hμ I w j ω (cutParameter (Links.wall I w j ω) k') := by
    unfold Closure.phasedMarkedError
    rw [marked_potential_eq_wallPotential]
    rfl
  rw [hm, hm]
  simp only [Closure.Improvement.phasedInterpolatedGauge, Closure.Improvement.phasedMarkedGauge,
    P2.interpolatedGauge, P2.gaugeInPeriod, P2.correctedPeriod, wallSignedDefect]
  dsimp only [R, k, θ]
  simp only [Int.cast_add, Int.cast_one]
  ring

theorem ae_phased_center_error_le (I : Run P p S) (H : ℕ) (hside : MeanSide I H)
    (kind : WorldKind) (o : Fin 2) (j : ℤ) (hj : j ∈ Icc 0 1) :
    let w := Gauges.worldKey kind o 0
    let row := (I.plan.g.s : ℝ)/2
    ∀ᵐ ω ∂I.Q F, |Closure.Improvement.phasedInterpolatedGauge hPF hp hMoment hμ I w j ω
        (Links.center I w j row ω) -
      wallPotential hPF hp hMoment hμ I w j ω (Links.center I w j row ω) -
      Closure.phasedMarkedError hPF hp hMoment hμ I w (0,0) ω| ≤
        anchorErrorEnvelope (fun z => Closure.phasedMarkedError hPF hp hMoment hμ I w z ω) +
          2*slotDefectEnvelope hPF hp hMoment hμ I w j ω := by
  intro w row
  filter_upwards [ae_wallSignedDefect_bound hPF hp hMoment hμ I w j (a := -2) (b := 1) (by norm_num)]
    with ω hD
  let R := Links.wall I w j ω
  let u := Links.center I w j row ω
  let k : ℤ := ⌊R.1.2 u⌋
  have hb := slot_center_clock_bounds I H hside kind o j hj ω
  have hfloor := Int.floor_le (R.1.2 u)
  have hceil := Int.lt_floor_add_one (R.1.2 u)
  change (k : ℝ) ≤ R.1.2 u at hfloor
  change R.1.2 u < (k : ℝ)+1 at hceil
  change -3/2 < R.1.2 u ∧ R.1.2 u < 1/2 at hb
  have hk : k ∈ Icc (-2) 0 := by
    have hlo : (-3 : ℝ) < (k : ℝ) := by linarith only [hb.1,hceil]
    have hhi : (k : ℝ) < 1 := by linarith only [hb.2,hfloor]
    have hlo' : (-3 : ℤ) < k := by exact_mod_cast hlo
    have hhi' : k < 1 := by exact_mod_cast hhi
    exact ⟨by omega,by omega⟩
  have hk0 : -2 ≤ k := hk.1
  have hk1 : k ≤ 0 := hk.2
  norm_num only [Int.cast_neg,Int.cast_add,Int.cast_one,Int.cast_ofNat] at hD
  change ∀ v₁ v₂ : ℝ, cutParameter R (-2) ≤ v₁ → v₁ ≤ cutParameter R 2 →
    cutParameter R (-2) ≤ v₂ → v₂ ≤ cutParameter R 2 →
    |wallSignedDefect hPF hp hMoment hμ I w j ω v₁ v₂| ≤
      slotDefectEnvelope hPF hp hMoment hμ I w j ω at hD
  have hcuts (i : ℤ) (hi : i ∈ Icc (-2) 2) :
      cutParameter R (-2) ≤ cutParameter R i ∧ cutParameter R i ≤ cutParameter R 2 :=
    ⟨Roads.monotone_cutParameter R (by exact_mod_cast hi.1),
      Roads.monotone_cutParameter R (by exact_mod_cast hi.2)⟩
  have hck := hcuts k ⟨hk.1,by omega⟩
  have hck' := hcuts (k+1) ⟨by omega,by omega⟩
  have hu := slot_window_clock_bounds I H hside kind o j hj ω u (by
    change |R.1.2 u-R.1.2 u| ≤ (I.plan.g.s : ℝ)/25
    rw [sub_self,abs_zero]
    exact div_nonneg (by exact_mod_cast I.plan.g.s_pos.le) (by norm_num))
  have hpart := hD (cutParameter R k) u hck.1 hck.2 hu.1 hu.2
  have hperiod := hD (cutParameter R k) (cutParameter R (k+1 : ℤ)) hck.1 hck.2 hck'.1 hck'.2
  have hA := anchorErrorEnvelope_bound
    (fun z => Closure.phasedMarkedError hPF hp hMoment hμ I w z ω) j k hj ⟨hk.1,by omega⟩
  have hA' := anchorErrorEnvelope_bound
    (fun z => Closure.phasedMarkedError hPF hp hMoment hμ I w z ω) j (k+1) hj ⟨by omega,by omega⟩
  rw [phasedInterpolatedGauge_error]
  exact abs_interpolation_error_le
    ⟨sub_nonneg.mpr hfloor,by linarith only [hceil]⟩ hA hA' hpart hperiod

theorem ae_phased_cost_lower (I : Run P p S) (H : ℕ) (hside : MeanSide I H)
    (kind : WorldKind) (o : Fin 2) :
    let w := Gauges.worldKey kind o 0
    let row := (I.plan.g.s : ℝ)/2
    ∀ᵐ ω ∂I.Q F, ∀ c : Links.Crossing I w 0 row ω,
      -Closure.phasedNegativeEnvelope hPF hp hMoment hμ I w ω ≤
        Closure.Improvement.phasedCost hPF hp hMoment hμ I w 0 row ω c := by
  intro w row
  filter_upwards [ae_cost_lower_calibrated hPF hp hMoment hμ I w 0 row,
    ae_phased_center_error_le hPF hp hMoment hμ I H hside kind o 0 (by norm_num),
    ae_phased_center_error_le hPF hp hMoment hμ I H hside kind o 1 (by norm_num),
    ae_wallSignedDefect_bound hPF hp hMoment hμ I w 0 (a := -2) (b := 1) (by norm_num),
    ae_wallSignedDefect_bound hPF hp hMoment hμ I w 1 (a := -2) (b := 1) (by norm_num)]
    with ω hcal he0 he1 hd0 hd1
  norm_num only [Int.cast_neg,Int.cast_add,Int.cast_one,Int.cast_ofNat] at hd0 hd1
  change ∀ u v : ℝ, cutParameter (Links.wall I w 0 ω) (-2) ≤ u →
    u ≤ cutParameter (Links.wall I w 0 ω) 2 → cutParameter (Links.wall I w 0 ω) (-2) ≤ v →
    v ≤ cutParameter (Links.wall I w 0 ω) 2 → |wallSignedDefect hPF hp hMoment hμ I w 0 ω u v| ≤
      slotDefectEnvelope hPF hp hMoment hμ I w 0 ω at hd0
  change ∀ u v : ℝ, cutParameter (Links.wall I w 1 ω) (-2) ≤ u →
    u ≤ cutParameter (Links.wall I w 1 ω) 2 → cutParameter (Links.wall I w 1 ω) (-2) ≤ v →
    v ≤ cutParameter (Links.wall I w 1 ω) 2 → |wallSignedDefect hPF hp hMoment hμ I w 1 ω u v| ≤
      slotDefectEnvelope hPF hp hMoment hμ I w 1 ω at hd1
  intro c
  have hu0 := slot_window_clock_bounds I H hside kind o 0 (by norm_num) ω
    (Links.center I w 0 row ω) (by
      rw [sub_self,abs_zero]; exact div_nonneg (by exact_mod_cast I.plan.g.s_pos.le) (by norm_num))
  have hu1 := slot_window_clock_bounds I H hside kind o 1 (by norm_num) ω
    (Links.center I w 1 row ω) (by
      rw [sub_self,abs_zero]; exact div_nonneg (by exact_mod_cast I.plan.g.s_pos.le) (by norm_num))
  have hl := slot_window_clock_bounds I H hside kind o 0 (by norm_num) ω _ c.left_window
  have hr := slot_window_clock_bounds I H hside kind o 1 (by norm_num) ω _ c.right_window
  have hdl := hd0 _ _ hu0.1 hu0.2 hl.1 hl.2
  have hdr := hd1 _ _ hr.1 hr.2 hu1.1 hu1.2
  have hlo := (abs_le.mp he0).1
  have hhi := (abs_le.mp he1).2
  have hc := hcal c
  rw [phasedCost_eq]
  dsimp only [Closure.phasedNegativeEnvelope]
  dsimp only [slotDefectEnvelope] at hdl hdr hlo hhi
  norm_num only [Int.zero_add] at hc ⊢
  dsimp only [w,row] at hc hlo hhi hdl hdr ⊢
  linarith only [hc,hlo,hhi,hdl,hdr]

/-- **The negative part of the phased slot-0 value is dominated by the envelope.** -/
theorem ae_negative_phasedValue_le (I : Run P p S) (H : ℕ) (hside : MeanSide I H)
    (kind : WorldKind) (o : Fin 2) :
    ∀ᵐ ω ∂I.Q F, max (-(Closure.Improvement.phasedInfimum hPF hp hMoment hμ I
      (Gauges.worldKey kind o 0) 0 ((I.plan.g.s : ℝ)/2) ω).toReal) 0 ≤
      Closure.phasedNegativeEnvelope hPF hp hMoment hμ I (Gauges.worldKey kind o 0) ω := by
  filter_upwards [ae_phased_cost_lower hPF hp hMoment hμ I H hside kind o,
    ae_slotDefectEnvelope_nonneg hPF hp hMoment hμ I (Gauges.worldKey kind o 0)] with ω hcost hD
  have hnonneg : 0 ≤ Closure.phasedNegativeEnvelope hPF hp hMoment hμ I
      (Gauges.worldKey kind o 0) ω := by
    unfold Closure.phasedNegativeEnvelope
    exact add_nonneg (mul_nonneg (by norm_num) (anchorErrorEnvelope_nonneg _))
      (mul_nonneg (by norm_num) (add_nonneg (hD 0) (hD 1)))
  by_cases ht : Closure.Improvement.phasedInfimum hPF hp hMoment hμ I
      (Gauges.worldKey kind o 0) 0 ((I.plan.g.s : ℝ)/2) ω = ⊤
  · rw [ht, EReal.toReal_top, neg_zero, max_self]
    exact hnonneg
  · have hlow : ((-Closure.phasedNegativeEnvelope hPF hp hMoment hμ I
        (Gauges.worldKey kind o 0) ω : ℝ) : EReal) ≤
        Closure.Improvement.phasedInfimum hPF hp hMoment hμ I
          (Gauges.worldKey kind o 0) 0 ((I.plan.g.s : ℝ)/2) ω :=
      le_iInf fun c => EReal.coe_le_coe_iff.mpr (hcost c)
    have hb := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hlow
    rw [← EReal.coe_toReal ht hb] at hlow
    have hl := EReal.coe_le_coe_iff.mp hlow
    exact max_le (by linarith only [hl]) hnonneg

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts
