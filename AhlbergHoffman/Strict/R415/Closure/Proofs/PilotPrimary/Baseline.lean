/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.Measurable
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.Tracking
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.RoadReuse
public import AhlbergHoffman.Strict.R415.Recipes.Primary.Baseline

/-! # The baseline competitor

With the primary-world gauges `hb` of the common baseline,
`B_i β = C^b(c_i, c_{i+1}) + (hb(c_{i+1}) − g_{i+1}) − (hb(c_i) − g_i)`: a corrected baseline
window plus the two label switches at the cuts. On the event that both cuts are actual meetings,
the baseline clocks of `c_i` and `c_{i+1}` lie within `8r` of `i` and `i + 1`, so the
window splits at clock `i + 1/2` into two windows of nominal length at most `1/2 + 8r`, and
the short-window estimate (a window of nominal length `ℓ ≤ 1` has absolute corrected cost at most
`ℓ` times the corrected periods it meets) bounds it by `1 + 16r` times the corrected baseline periods
`i − 1, i, i + 1`.

Those periods are the label periods of the baseline label in the primary world, because that
label road is the common baseline (`road_reuse`). The switches are bounded by the premise `hI4`.
Hence `E|B_i| ≤ 3(1 + 16r) Cg + 2 Cs ≤ 4 Cg + 2 Cs`. The period bound and the switch bound enter
only as the explicit premises `hI2`, `hI4` of `baseline_bound_of` (their exact statements, with
`labelPeriodCost` spelled out).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary

open Integrator Recipes Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- On an actual cut, the baseline clock of `c_i` is within `8r` of `i`. -/
theorem cut_baseline_clock (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) (hi : CutHit I o i ω) :
    |(baselineRoad I o ω).1.2 ((cutPair I o i ω).1 : ℝ) - i| ≤ Recipes.Primary.cutRadius I := by
  have hm := Recipes.Primary.meetPair_spec hi
  have h1 := hm.1
  have h2 := hm.2.1
  change _ ≤ (baselineRoad I o ω).1.2 ((cutPair I o i ω).1 : ℝ) at h1
  change (baselineRoad I o ω).1.2 ((cutPair I o i ω).1 : ℝ) ≤ _ at h2
  rw [abs_le]
  constructor <;> linarith

theorem cutRadius_nonneg (I : Run P p S) : 0 ≤ Recipes.Primary.cutRadius I := by
  have := Recipes.Primary.slope_nonneg I
  unfold Recipes.Primary.cutRadius
  positivity

theorem cutRadius_le (I : Run P p S) : Recipes.Primary.cutRadius I ≤ 1 / 100 := by
  have := Recipes.Primary.slope_lt_quarter I
  unfold Recipes.Primary.cutRadius
  linarith

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- `B_i β = C^b(c_i, c_{i+1}) + switch_{i+1} − switch_i` exactly. -/
theorem baseline_mul_beta (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) :
    baseline hPF hp hMoment hμ I o i ω * I.β =
      Deterministic.Slots.correctedOccurrenceCost I.f.h (primaryEnvironment I o ω)
          (baselineRoad I o ω) (baselineGauges hPF hp hMoment hμ I o ω)
          ((cutPair I o i ω).1 : ℝ) ((cutPair I o (i + 1) ω).1 : ℝ) +
        switchCost hPF hp hMoment hμ I o (i + 1) ω - switchCost hPF hp hMoment hμ I o i ω := by
  have hβ := I.β_pos.ne'
  simp only [baseline, baselineCost, switchCost, Deterministic.Slots.correctedOccurrenceCost]
  field_simp
  ring

/-- Pathwise bound of the baseline competitor on the event that both cuts are actual meetings. -/
theorem abs_baseline_le (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω)
    (hi : CutHit I o i ω) (hi' : CutHit I o (i + 1) ω) :
    |baseline hPF hp hMoment hμ I o i ω| * I.β ≤
      (1 + 2 * Recipes.Primary.cutRadius I) *
          ∑ k ∈ Recipes.Primary.baselineWindow i,
            |baselinePeriodCost hPF hp hMoment hμ I o k ω| +
        |switchCost hPF hp hMoment hμ I o i ω| +
        |switchCost hPF hp hMoment hμ I o (i + 1) ω| := by
  have hβ := I.β_pos
  have hε0 := cutRadius_nonneg I
  have hε1 := cutRadius_le I
  have hu := abs_le.mp (cut_baseline_clock I o i ω hi)
  have hu' := abs_le.mp (cut_baseline_clock I o (i + 1) ω hi')
  push_cast at hu'
  set R := baselineRoad I o ω
  set e := primaryEnvironment I o ω
  set hb := baselineGauges hPF hp hMoment hμ I o ω
  set m := cutParameter R ((i : ℝ) + 1 / 2)
  have hm : R.1.2 m = (i : ℝ) + 1 / 2 := P1.clock_cutParameter R _
  set u := ((cutPair I o i ω).1 : ℝ)
  set v := ((cutPair I o (i + 1) ω).1 : ℝ)
  have hsplit : Deterministic.Slots.correctedOccurrenceCost I.f.h e R hb u v =
      Deterministic.Slots.correctedOccurrenceCost I.f.h e R hb u m +
        Deterministic.Slots.correctedOccurrenceCost I.f.h e R hb m v :=
    (Deterministic.Slots.correctedOccurrenceCost_add I.f.h e R hb u m v).symm
  have hfl1 : ⌊R.1.2 u⌋ = i - 1 ∨ ⌊R.1.2 u⌋ = i := by
    have h1 : i - 1 ≤ ⌊R.1.2 u⌋ := Int.le_floor.mpr (by push_cast; linarith)
    have h2 : ⌊R.1.2 u⌋ ≤ i := Int.floor_le_iff.mpr (by linarith)
    omega
  have hfl2 : ⌊R.1.2 m⌋ = i := by
    rw [hm, Int.floor_eq_iff]
    constructor <;> linarith
  have hA := Recipes.Primary.abs_correctedOccurrenceCost_le I.f.h e R hb u m
    (1 / 2 + Recipes.Primary.cutRadius I)
    (∑ k ∈ Recipes.Primary.baselineWindow i, |baselinePeriodCost hPF hp hMoment hμ I o k ω|)
    (by rw [hm]; linarith) (by rw [hm]; linarith) (by linarith)
    (by
      apply Recipes.Primary.two_le_window_sum (fun k => P2.correctedPeriod I.f.h e R hb k)
        (i - 1) _ 2
      · rcases hfl1 with h | h
        · rw [h]
        · rw [h]; omega
      · rcases hfl1 with h | h
        · rw [h]; push_cast; omega
        · rw [h]; push_cast; omega)
  have hB := Recipes.Primary.abs_correctedOccurrenceCost_le I.f.h e R hb m v
    (1 / 2 + Recipes.Primary.cutRadius I)
    (∑ k ∈ Recipes.Primary.baselineWindow i, |baselinePeriodCost hPF hp hMoment hμ I o k ω|)
    (by rw [hm]; linarith) (by rw [hm]; linarith) (by linarith)
    (by
      apply Recipes.Primary.two_le_window_sum (fun k => P2.correctedPeriod I.f.h e R hb k)
        (i - 1) _ 2
      · rw [hfl2]; omega
      · rw [hfl2]; push_cast; omega)
  have hmain := baseline_mul_beta hPF hp hMoment hμ I o i ω
  rw [← abs_of_pos hβ, ← abs_mul, hmain]
  have hc : |Deterministic.Slots.correctedOccurrenceCost I.f.h e R hb u v| ≤
      (1 + 2 * Recipes.Primary.cutRadius I) *
        ∑ k ∈ Recipes.Primary.baselineWindow i, |baselinePeriodCost hPF hp hMoment hμ I o k ω| := by
    rw [hsplit]
    calc
      _ ≤ |Deterministic.Slots.correctedOccurrenceCost I.f.h e R hb u m| +
          |Deterministic.Slots.correctedOccurrenceCost I.f.h e R hb m v| := abs_add_le _ _
      _ ≤ _ := by linarith
  calc
    _ ≤ |Deterministic.Slots.correctedOccurrenceCost I.f.h e R hb u v +
          switchCost hPF hp hMoment hμ I o (i + 1) ω| +
        |switchCost hPF hp hMoment hμ I o i ω| := abs_sub _ _
    _ ≤ |Deterministic.Slots.correctedOccurrenceCost I.f.h e R hb u v| +
          |switchCost hPF hp hMoment hμ I o (i + 1) ω| +
        |switchCost hPF hp hMoment hμ I o i ω| := by gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

/-- The corrected baseline periods are I2's label periods of the baseline label in the primary
world: that label road is the common baseline (I3). -/
theorem baselinePeriodCost_eq (I : Run P p S) (hI : Closure.Improvement.Side I) (o : Fin 2)
    (k : ℤ) :
    baselinePeriodCost hPF hp hMoment hμ I o k = fun ω =>
      P2.correctedPeriod I.f.h (Gauges.environment I (primaryKey o) ω)
        (Gauges.road I (primaryKey o) (baselineCopy I o) ω)
        (fun k => phasedGauge hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, k, 0) ω) k := by
  funext ω
  unfold baselinePeriodCost
  rw [(road_reuse I hI o ω).1]
  rfl

theorem card_baselineWindow (i : ℤ) : (Recipes.Primary.baselineWindow i).card = 3 := by
  rw [Recipes.Primary.baselineWindow, Int.card_Icc]
  have h : i - 1 + ((2 : ℕ) : ℤ) + 1 - (i - 1) = 3 := by push_cast; ring
  rw [h]
  rfl

/-! ### I9 from I2 and I4 -/

/-- **I9 from I2 and I4.** `E|B_i| ≤ 4 Cg + 2 Cs`. -/
theorem baseline_bound_of
    (hI2 : ∃ Cg : StructuralConstant μ, ∀ (S : Schedule μ) (I : Run P p S),
      Closure.Improvement.Side I → ∀ (w : WorldKey) (c : RoadCopy I.periods I.plan.phaseSize)
        (k : ℤ),
        Integrable (fun ω => P2.correctedPeriod I.f.h (Gauges.environment I w ω)
          (Gauges.road I w c ω) (fun k => phasedGauge hPF hp hMoment hμ I (w, c, k, 0) ω) k)
          (I.Q F) ∧
        (∫ ω, |P2.correctedPeriod I.f.h (Gauges.environment I w ω) (Gauges.road I w c ω)
          (fun k => phasedGauge hPF hp hMoment hμ I (w, c, k, 0) ω) k| ∂I.Q F) ≤
          Cg.at I * I.β)
    (hI4 : ∃ Cs : StructuralConstant μ, ∀ (S : Schedule μ) (I : Run P p S),
      Closure.Improvement.Side I → ∀ (o : Fin 2) (i : ℤ),
        Integrable (switchCost hPF hp hMoment hμ I o i) (I.Q F) ∧
        (∫ ω, |switchCost hPF hp hMoment hμ I o i ω| ∂I.Q F) ≤ Cs.at I * I.β) :
    ∃ CB : StructuralConstant μ, ∀ (S : Schedule μ) (I : Run P p S),
      Closure.Improvement.Side I → ∀ (o : Fin 2) (i : ℤ),
        Integrable (baseline hPF hp hMoment hμ I o i) (I.Q F) ∧
        (∫ ω, |baseline hPF hp hMoment hμ I o i ω| ∂I.Q F) ≤ CB.at I := by
  obtain ⟨Cg, hCg⟩ := hI2
  obtain ⟨Cs, hCs⟩ := hI4
  refine ⟨fun f H Cnet => 4 * Cg f H Cnet + 2 * Cs f H Cnet, ?_⟩
  intro S I hI o i
  have hβ := I.β_pos
  have hε0 := cutRadius_nonneg I
  have hε1 := cutRadius_le I
  have hperiod : ∀ k, Integrable (baselinePeriodCost hPF hp hMoment hμ I o k) (I.Q F) ∧
      (∫ ω, |baselinePeriodCost hPF hp hMoment hμ I o k ω| ∂I.Q F) ≤ Cg.at I * I.β := by
    intro k
    rw [baselinePeriodCost_eq hPF hp hMoment hμ I hI o k]
    exact hCg S I hI (primaryKey o) (baselineCopy I o) k
  have hswitch := hCs S I hI o
  have hCg0 : 0 ≤ Cg.at I := by
    have h0 := (integral_nonneg (fun ω => abs_nonneg
      (baselinePeriodCost hPF hp hMoment hμ I o 0 ω)) (μ := I.Q F)).trans (hperiod 0).2
    exact nonneg_of_mul_nonneg_left h0 hβ
  set B : I.Ω → ℝ := fun ω => ((1 + 2 * Recipes.Primary.cutRadius I) *
      ∑ k ∈ Recipes.Primary.baselineWindow i, |baselinePeriodCost hPF hp hMoment hμ I o k ω| +
    |switchCost hPF hp hMoment hμ I o i ω| + |switchCost hPF hp hMoment hμ I o (i + 1) ω|) / I.β
    with hBdef
  have hsum : Integrable (fun ω => ∑ k ∈ Recipes.Primary.baselineWindow i,
      |baselinePeriodCost hPF hp hMoment hμ I o k ω|) (I.Q F) :=
    integrable_finsetSum _ fun k _ => (hperiod k).1.abs
  have hBint : Integrable B (I.Q F) :=
    (((hsum.const_mul _).add (hswitch i).1.abs).add (hswitch (i + 1)).1.abs).div_const _
  have hbound : ∀ᵐ ω ∂I.Q F, ‖baseline hPF hp hMoment hμ I o i ω‖ ≤ B ω := by
    filter_upwards [ae_cutHit I hPF hI o] with ω hω
    rw [Real.norm_eq_abs, hBdef, le_div_iff₀ hβ]
    exact abs_baseline_le hPF hp hMoment hμ I o i ω (hω i) (hω (i + 1))
  have hmeas :=
    (measurable_baseline hPF hp hMoment hμ I o i).aestronglyMeasurable (μ := I.Q F)
  have hint : Integrable (baseline hPF hp hMoment hμ I o i) (I.Q F) :=
    hBint.mono' hmeas hbound
  refine ⟨hint, ?_⟩
  have hsumint : (∫ ω, ∑ k ∈ Recipes.Primary.baselineWindow i,
      |baselinePeriodCost hPF hp hMoment hμ I o k ω| ∂I.Q F) ≤ 3 * (Cg.at I * I.β) := by
    rw [integral_finsetSum _ fun k _ => (hperiod k).1.abs]
    calc ∑ k ∈ Recipes.Primary.baselineWindow i,
          (∫ ω, |baselinePeriodCost hPF hp hMoment hμ I o k ω| ∂I.Q F)
        ≤ ∑ k ∈ Recipes.Primary.baselineWindow i, Cg.at I * I.β :=
          Finset.sum_le_sum fun k _ => (hperiod k).2
      _ = 3 * (Cg.at I * I.β) := by
          rw [Finset.sum_const, card_baselineWindow, nsmul_eq_mul]
          norm_num
  have hBle : (∫ ω, B ω ∂I.Q F) ≤ 4 * Cg.at I + 2 * Cs.at I := by
    have hi2 : Integrable (fun ω => (1 + 2 * Recipes.Primary.cutRadius I) *
        ∑ k ∈ Recipes.Primary.baselineWindow i,
          |baselinePeriodCost hPF hp hMoment hμ I o k ω|) (I.Q F) := hsum.const_mul _
    have hi1 : Integrable (fun ω => (1 + 2 * Recipes.Primary.cutRadius I) *
        ∑ k ∈ Recipes.Primary.baselineWindow i,
          |baselinePeriodCost hPF hp hMoment hμ I o k ω| +
        |switchCost hPF hp hMoment hμ I o i ω|) (I.Q F) := hi2.add (hswitch i).1.abs
    rw [hBdef, integral_div, integral_add hi1 (hswitch (i + 1)).1.abs,
      integral_add hi2 (hswitch i).1.abs, integral_const_mul, div_le_iff₀ hβ]
    have h1 := (hswitch i).2
    have h2 := (hswitch (i + 1)).2
    have h3 : (1 + 2 * Recipes.Primary.cutRadius I) *
        (∫ ω, ∑ k ∈ Recipes.Primary.baselineWindow i,
          |baselinePeriodCost hPF hp hMoment hμ I o k ω| ∂I.Q F) ≤
        (1 + 2 * Recipes.Primary.cutRadius I) * (3 * (Cg.at I * I.β)) :=
      mul_le_mul_of_nonneg_left hsumint (by linarith)
    have h4 : (1 + 2 * Recipes.Primary.cutRadius I) * (3 * (Cg.at I * I.β)) ≤
        4 * (Cg.at I * I.β) := by
      nlinarith [mul_nonneg hCg0 hβ.le]
    have e : (4 * Cg.at I + 2 * Cs.at I) * I.β = 4 * (Cg.at I * I.β) + 2 * (Cs.at I * I.β) := by
      ring
    rw [e]
    linarith
  calc (∫ ω, |baseline hPF hp hMoment hμ I o i ω| ∂I.Q F)
      ≤ ∫ ω, B ω ∂I.Q F :=
        integral_mono_ae hint.abs hBint
          (hbound.mono fun ω hω => by rwa [Real.norm_eq_abs] at hω)
    _ ≤ 4 * Cg.at I + 2 * Cs.at I := hBle
    _ = StructuralConstant.at (fun f H Cnet => 4 * Cg f H Cnet + 2 * Cs f H Cnet) I := by
        simp only [StructuralConstant.at]

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary
