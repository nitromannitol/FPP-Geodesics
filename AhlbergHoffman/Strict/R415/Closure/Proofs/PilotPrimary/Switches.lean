/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.Interpolation
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.Measurable
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.Arms

/-! # The label switches at the primary cuts

On the event that `c_i` is an actual meeting (the tracking meetings), the baseline's and wall `i`'s
interpolated gauges are read at the same vertex, so their road potentials cancel and the
interpolation error identity leaves the label errors `g − V` of the two enclosing marked cuts, two
partial defects and two fractions of corrected periods. The baseline's enclosing cut is `i − 1` or
`i` and the wall's is `0`, `−1` or `−2`; the chain `B_{i−1}, B_i, W_0, W_{−1}, W_{−2}` consists of
phased neighbours of the primary world (consecutive cuts, and `B_i ~ W_0`), so the label comparison
bounds the label-error difference by four comparisons. The partial defects are bounded by period
defects (mean `≤ β` each) and the corrected periods by the corrected period bound at the same run.
Hence `Cs = 10 + 9K`. The label comparison enters only through the explicit premise of
`switch_bound_of`. This follows `Recipes/Primary/Switches.lean`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary

open Integrator Recipes Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

theorem le_two_of_mem {f : ℤ → ℝ} {k i : ℤ} (hk : k = i - 1 ∨ k = i) (hf : ∀ k, 0 ≤ f k) :
    f k ≤ f (i - 1) + f i := by
  rcases hk with e | e <;> rw [e] <;> linarith [hf (i - 1), hf i]

theorem le_three_of_mem {f : ℤ → ℝ} {k : ℤ} (hk : k = 0 ∨ k = -1 ∨ k = -2) (hf : ∀ k, 0 ≤ f k) :
    f k ≤ f 0 + f (-1) + f (-2) := by
  rcases hk with rfl | rfl | rfl <;> linarith [hf 0, hf (-1), hf (-2)]

theorem registration_succ' (I : Run P p S) (w : WorldKey) (c : RoadCopy I.periods I.plan.phaseSize)
    (k k' : ℤ) (hk : k' = k + 1) (a : Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) :
    |(phasedRegistration I a (w, c, k, 0) ω).1 - (phasedRegistration I a (w, c, k', 0) ω).1| +
      |(phasedRegistration I a (w, c, k, 0) ω).2 -
        (phasedRegistration I a (w, c, k', 0) ω).2| ≤ 1 := by
  subst hk
  exact phasedRegistration_succ I w c k a ω

/-- The primary baseline's label at cut `i` and wall `i`'s label at cut `0` are phased
neighbours of the primary world. -/
theorem baseline_wall_neighbours (I : Run P p S) (o : Fin 2) (i : ℤ)
    (h : Recipes.Primary.PhaseExact I o) (a : Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) :
    |(phasedRegistration I a (primaryKey o, baselineCopy I o, i, 0) ω).1 -
        (phasedRegistration I a (primaryKey o, Gauges.wallCopy I (primaryKey o) i, 0, 0) ω).1| +
      |(phasedRegistration I a (primaryKey o, baselineCopy I o, i, 0) ω).2 -
        (phasedRegistration I a (primaryKey o, Gauges.wallCopy I (primaryKey o) i, 0, 0) ω).2| ≤
      1 := by
  have hw0 : Gauges.worldKey WorldKind.primary o ((0 : ℤ) • I.periods o) = primaryKey o := by
    rw [zero_smul]
    rfl
  have hn := wall_neighbours I WorldKind.primary o 0 i h (baselineCopy I o) 0
    (fun ω => meshPoint_baselineLabel I WorldKind.primary o 0 i ω) a ω
  rw [hw0, Int.floor_zero] at hn
  exact hn

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The I1 increment of a pair of labels. -/
def labelIncrement (I : Run P p S) (l l' : I.Λ) (ω : I.Ω) : ℝ :=
  phasedGauge hPF hp hMoment hμ I l' ω - phasedGauge hPF hp hMoment hμ I l ω -
    (Gauges.potential hPF hp hMoment hμ I l' ω - Gauges.potential hPF hp hMoment hμ I l ω)

/-- The corrected marked period of a label road (the I2 integrand). -/
def labelPeriod (I : Run P p S) (w : WorldKey) (c : RoadCopy I.periods I.plan.phaseSize) (k : ℤ)
    (ω : I.Ω) : ℝ :=
  P2.correctedPeriod I.f.h (Gauges.environment I w ω) (Gauges.road I w c ω)
    (fun k => phasedGauge hPF hp hMoment hμ I (w, c, k, 0) ω) k

/-- The period defect of a label road at its actual phase. -/
def labelDefect (I : Run P p S) (w : WorldKey) (c : RoadCopy I.periods I.plan.phaseSize) (k : ℤ)
    (ω : I.Ω) : ℝ :=
  Recipes.Integrator.LocalComparison.phasePeriodDefect hPF hp hMoment hμ I w c
    (Gauges.phase I c ω) k ω

theorem labelDefect_nonneg (I : Run P p S) (w : WorldKey) (c : RoadCopy I.periods I.plan.phaseSize)
    (ω : I.Ω) (hdom : ∀ (R : ParametrizedWalk) (a b : ℝ), a ≤ b →
      0 ≤ Roads.intervalDefect (Gauges.calibration hPF hp hMoment hμ I.f)
        (Gauges.environment I w ω) R a b) (k : ℤ) :
    0 ≤ labelDefect hPF hp hMoment hμ I w c k ω :=
  hdom _ _ _ (Roads.monotone_cutParameter _ (by linarith))

/-- The interpolated gauge of a label road at `u`, against the potential at `u`. -/
theorem labelInterpolated_eq (I : Run P p S) (w : WorldKey)
    (c : RoadCopy I.periods I.plan.phaseSize) (ω : I.Ω) (u : ℝ) :
    P2.interpolatedGauge I.f.h (Gauges.environment I w ω) (Gauges.road I w c ω)
        (fun k => phasedGauge hPF hp hMoment hμ I (w, c, k, 0) ω) u =
      (phasedGauge hPF hp hMoment hμ I (w, c, ⌊(Gauges.road I w c ω).1.2 u⌋, 0) ω -
          Gauges.potential hPF hp hMoment hμ I (w, c, ⌊(Gauges.road I w c ω).1.2 u⌋, 0) ω) +
        roadPotential hPF hp hMoment hμ I (Gauges.environment I w ω) (Gauges.road I w c ω) u +
        roadDefect hPF hp hMoment hμ I (Gauges.environment I w ω) (Gauges.road I w c ω)
          (cutParameter (Gauges.road I w c ω) ⌊(Gauges.road I w c ω).1.2 u⌋) u -
        ((Gauges.road I w c ω).1.2 u - ⌊(Gauges.road I w c ω).1.2 u⌋) *
          labelPeriod hPF hp hMoment hμ I w c ⌊(Gauges.road I w c ω).1.2 u⌋ ω :=
  interpolatedGauge_eq hPF hp hMoment hμ I _ _ _
    (fun k => Gauges.potential hPF hp hMoment hμ I (w, c, k, 0) ω)
    (fun k => potential_label hPF hp hMoment hμ I w c k ω) u

/-- On the domination event the partial defect is at most the defect of its period. -/
theorem partialDefect_le (I : Run P p S) (w : WorldKey) (c : RoadCopy I.periods I.plan.phaseSize)
    (ω : I.Ω) (u : ℝ) (hdom : ∀ (R : ParametrizedWalk) (a b : ℝ), a ≤ b →
      0 ≤ Roads.intervalDefect (Gauges.calibration hPF hp hMoment hμ I.f)
        (Gauges.environment I w ω) R a b) :
    |roadDefect hPF hp hMoment hμ I (Gauges.environment I w ω) (Gauges.road I w c ω)
        (cutParameter (Gauges.road I w c ω) ⌊(Gauges.road I w c ω).1.2 u⌋) u| ≤
      labelDefect hPF hp hMoment hμ I w c ⌊(Gauges.road I w c ω).1.2 u⌋ ω := by
  obtain ⟨h0, h1⟩ := roadDefect_cut_bounds hPF hp hMoment hμ I (Gauges.environment I w ω)
    (Gauges.road I w c ω) u (hdom _)
  rw [abs_of_nonneg h0]
  exact h1

/-- Pathwise envelope of the switch at `c_i` on the cut event. -/
theorem abs_switchCost_le (I : Run P p S) (hI : Closure.Improvement.Side I) (o : Fin 2) (i : ℤ)
    (ω : I.Ω) (hi : CutHit I o i ω)
    (hdom : ∀ (R : ParametrizedWalk) (a b : ℝ), a ≤ b →
      0 ≤ Roads.intervalDefect (Gauges.calibration hPF hp hMoment hμ I.f)
        (Gauges.environment I (primaryKey o) ω) R a b) :
    |switchCost hPF hp hMoment hμ I o i ω| ≤
      (|labelIncrement hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, i - 1, 0)
          (primaryKey o, baselineCopy I o, i, 0) ω| +
        |labelIncrement hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, i, 0)
          (primaryKey o, Gauges.wallCopy I (primaryKey o) i, 0, 0) ω| +
        |labelIncrement hPF hp hMoment hμ I (primaryKey o, Gauges.wallCopy I (primaryKey o) i, -1, 0)
          (primaryKey o, Gauges.wallCopy I (primaryKey o) i, 0, 0) ω| +
        |labelIncrement hPF hp hMoment hμ I (primaryKey o, Gauges.wallCopy I (primaryKey o) i, -2, 0)
          (primaryKey o, Gauges.wallCopy I (primaryKey o) i, -1, 0) ω|) +
      (labelDefect hPF hp hMoment hμ I (primaryKey o) (baselineCopy I o) (i - 1) ω +
        labelDefect hPF hp hMoment hμ I (primaryKey o) (baselineCopy I o) i ω +
        labelDefect hPF hp hMoment hμ I (primaryKey o) (Gauges.wallCopy I (primaryKey o) i) 0 ω +
        labelDefect hPF hp hMoment hμ I (primaryKey o) (Gauges.wallCopy I (primaryKey o) i) (-1) ω +
        labelDefect hPF hp hMoment hμ I (primaryKey o) (Gauges.wallCopy I (primaryKey o) i) (-2) ω) +
      (|labelPeriod hPF hp hMoment hμ I (primaryKey o) (baselineCopy I o) (i - 1) ω| +
        |labelPeriod hPF hp hMoment hμ I (primaryKey o) (baselineCopy I o) i ω| +
        |labelPeriod hPF hp hMoment hμ I (primaryKey o) (Gauges.wallCopy I (primaryKey o) i) 0 ω| +
        |labelPeriod hPF hp hMoment hμ I (primaryKey o) (Gauges.wallCopy I (primaryKey o) i) (-1) ω| +
        |labelPeriod hPF hp hMoment hμ I (primaryKey o) (Gauges.wallCopy I (primaryKey o) i) (-2)
          ω|) := by
  have h := Recipes.Primary.phaseExact_of_dvd I hI.phase_divisor o
  have hs0 := slope_pos I
  have hs1 := slope_lt I
  have hR := (road_reuse I hI o ω).1
  have hm := Recipes.Primary.meetPair_spec hi
  set RB := Gauges.road I (primaryKey o) (baselineCopy I o) ω with hRB
  set RW := Gauges.road I (primaryKey o) (Gauges.wallCopy I (primaryKey o) i) ω with hRW
  set tB : ℝ := ((cutPair I o i ω).1 : ℝ) with htB
  set tW : ℝ := ((cutPair I o i ω).2 : ℝ) with htW
  have hb1 : (i : ℝ) - Recipes.Primary.cutRadius I ≤ RB.1.2 tB := by
    rw [hR]
    exact hm.1
  have hb2 : RB.1.2 tB ≤ (i : ℝ) + Recipes.Primary.cutRadius I := by
    rw [hR]
    exact hm.2.1
  have hw1 : (i : ℝ) * Recipes.Primary.slope I - wallHeight I (primaryKey o) i ω -
      Recipes.Primary.heightRadius I ≤ RW.1.2 tW := hm.2.2.1
  have hw2 : RW.1.2 tW ≤ (i : ℝ) * Recipes.Primary.slope I - wallHeight I (primaryKey o) i ω +
      Recipes.Primary.heightRadius I := hm.2.2.2.1
  have hv : RB.1.1 (cutPair I o i ω).1 = RW.1.1 (cutPair I o i ω).2 := by
    rw [hR]
    exact hm.2.2.2.2
  rw [wallHeight_primary I o i h ω] at hw1 hw2
  have hφ := phase_div_mem I (Gauges.wallCopy I (primaryKey o) i) ω
  have hcR : Recipes.Primary.cutRadius I = 8 * ((I.plan.g.s : ℝ) / 1000) := rfl
  have hhR : Recipes.Primary.heightRadius I =
      (1 + (I.plan.g.s : ℝ)) * (8 * ((I.plan.g.s : ℝ) / 1000)) := rfl
  have hcR1 : Recipes.Primary.cutRadius I < 1 := by rw [hcR]; linarith
  have hhR1 : Recipes.Primary.heightRadius I < 1 := by rw [hhR]; nlinarith
  have hkB : ⌊RB.1.2 tB⌋ = i - 1 ∨ ⌊RB.1.2 tB⌋ = i := floor_mem_two (by linarith) (by linarith)
  have hkW : ⌊RW.1.2 tW⌋ = 0 ∨ ⌊RW.1.2 tW⌋ = -1 ∨ ⌊RW.1.2 tW⌋ = -2 :=
    floor_mem_three (by linarith [hφ.1, hφ.2]) (by linarith [hφ.1, hφ.2])
  -- the switch as the difference of two interpolated label gauges at the common vertex
  have hsw : switchCost hPF hp hMoment hμ I o i ω =
      P2.interpolatedGauge I.f.h (Gauges.environment I (primaryKey o) ω) RB
          (fun k => phasedGauge hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, k, 0) ω) tB -
        P2.interpolatedGauge I.f.h (Gauges.environment I (primaryKey o) ω) RW
          (fun k => phasedGauge hPF hp hMoment hμ I
            (primaryKey o, Gauges.wallCopy I (primaryKey o) i, k, 0) ω) tW := by
    rw [hR]
    rfl
  have hpot : roadPotential hPF hp hMoment hμ I (Gauges.environment I (primaryKey o) ω) RB tB =
      roadPotential hPF hp hMoment hμ I (Gauges.environment I (primaryKey o) ω) RW tW := by
    rw [htB, htW, roadPotential_int, roadPotential_int, hv]
  rw [hsw, labelInterpolated_eq, labelInterpolated_eq, hpot]
  -- the pieces
  have hdB := partialDefect_le hPF hp hMoment hμ I (primaryKey o) (baselineCopy I o) ω tB hdom
  have hdW := partialDefect_le hPF hp hMoment hμ I (primaryKey o)
    (Gauges.wallCopy I (primaryKey o) i) ω tW hdom
  have hDB := le_two_of_mem hkB
    (labelDefect_nonneg hPF hp hMoment hμ I (primaryKey o) (baselineCopy I o) ω hdom)
  have hDW := le_three_of_mem hkW
    (labelDefect_nonneg hPF hp hMoment hμ I (primaryKey o) (Gauges.wallCopy I (primaryKey o) i)
      ω hdom)
  have hCB := le_two_of_mem hkB (f := fun k =>
    |labelPeriod hPF hp hMoment hμ I (primaryKey o) (baselineCopy I o) k ω|)
    (fun _ => abs_nonneg _)
  have hCW := le_three_of_mem hkW (f := fun k =>
    |labelPeriod hPF hp hMoment hμ I (primaryKey o) (Gauges.wallCopy I (primaryKey o) i) k ω|)
    (fun _ => abs_nonneg _)
  have hfB := abs_fract_mul_le (RB.1.2 tB)
    (labelPeriod hPF hp hMoment hμ I (primaryKey o) (baselineCopy I o) ⌊RB.1.2 tB⌋ ω)
  have hfW := abs_fract_mul_le (RW.1.2 tW)
    (labelPeriod hPF hp hMoment hμ I (primaryKey o) (Gauges.wallCopy I (primaryKey o) i)
      ⌊RW.1.2 tW⌋ ω)
  have hchain := abs_chain_le
    (x := phasedGauge hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, ⌊RB.1.2 tB⌋, 0) ω -
      Gauges.potential hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, ⌊RB.1.2 tB⌋, 0) ω)
    (y := phasedGauge hPF hp hMoment hμ I
        (primaryKey o, Gauges.wallCopy I (primaryKey o) i, ⌊RW.1.2 tW⌋, 0) ω -
      Gauges.potential hPF hp hMoment hμ I
        (primaryKey o, Gauges.wallCopy I (primaryKey o) i, ⌊RW.1.2 tW⌋, 0) ω)
    (a0 := phasedGauge hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, i - 1, 0) ω -
      Gauges.potential hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, i - 1, 0) ω)
    (a1 := phasedGauge hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, i, 0) ω -
      Gauges.potential hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, i, 0) ω)
    (a2 := phasedGauge hPF hp hMoment hμ I (primaryKey o, Gauges.wallCopy I (primaryKey o) i, 0, 0)
        ω -
      Gauges.potential hPF hp hMoment hμ I (primaryKey o, Gauges.wallCopy I (primaryKey o) i, 0, 0)
        ω)
    (a3 := phasedGauge hPF hp hMoment hμ I
        (primaryKey o, Gauges.wallCopy I (primaryKey o) i, -1, 0) ω -
      Gauges.potential hPF hp hMoment hμ I
        (primaryKey o, Gauges.wallCopy I (primaryKey o) i, -1, 0) ω)
    (a4 := phasedGauge hPF hp hMoment hμ I
        (primaryKey o, Gauges.wallCopy I (primaryKey o) i, -2, 0) ω -
      Gauges.potential hPF hp hMoment hμ I
        (primaryKey o, Gauges.wallCopy I (primaryKey o) i, -2, 0) ω)
    (by rcases hkB with e | e <;> rw [e] <;> simp)
    (by rcases hkW with e | e | e <;> rw [e] <;> simp)
  have e1 : |labelIncrement hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, i - 1, 0)
      (primaryKey o, baselineCopy I o, i, 0) ω| =
      |(phasedGauge hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, i, 0) ω -
          Gauges.potential hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, i, 0) ω) -
        (phasedGauge hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, i - 1, 0) ω -
          Gauges.potential hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, i - 1, 0) ω)| := by
    unfold labelIncrement
    ring_nf
  have e2 : |labelIncrement hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, i, 0)
      (primaryKey o, Gauges.wallCopy I (primaryKey o) i, 0, 0) ω| =
      |(phasedGauge hPF hp hMoment hμ I (primaryKey o, Gauges.wallCopy I (primaryKey o) i, 0, 0)
          ω - Gauges.potential hPF hp hMoment hμ I
            (primaryKey o, Gauges.wallCopy I (primaryKey o) i, 0, 0) ω) -
        (phasedGauge hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, i, 0) ω -
          Gauges.potential hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, i, 0) ω)| := by
    unfold labelIncrement
    ring_nf
  have e3 : |labelIncrement hPF hp hMoment hμ I
      (primaryKey o, Gauges.wallCopy I (primaryKey o) i, -1, 0)
      (primaryKey o, Gauges.wallCopy I (primaryKey o) i, 0, 0) ω| =
      |(phasedGauge hPF hp hMoment hμ I (primaryKey o, Gauges.wallCopy I (primaryKey o) i, -1, 0)
          ω - Gauges.potential hPF hp hMoment hμ I
            (primaryKey o, Gauges.wallCopy I (primaryKey o) i, -1, 0) ω) -
        (phasedGauge hPF hp hMoment hμ I (primaryKey o, Gauges.wallCopy I (primaryKey o) i, 0, 0)
          ω - Gauges.potential hPF hp hMoment hμ I
            (primaryKey o, Gauges.wallCopy I (primaryKey o) i, 0, 0) ω)| := by
    unfold labelIncrement
    rw [abs_sub_comm]
    ring_nf
  have e4 : |labelIncrement hPF hp hMoment hμ I
      (primaryKey o, Gauges.wallCopy I (primaryKey o) i, -2, 0)
      (primaryKey o, Gauges.wallCopy I (primaryKey o) i, -1, 0) ω| =
      |(phasedGauge hPF hp hMoment hμ I (primaryKey o, Gauges.wallCopy I (primaryKey o) i, -2, 0)
          ω - Gauges.potential hPF hp hMoment hμ I
            (primaryKey o, Gauges.wallCopy I (primaryKey o) i, -2, 0) ω) -
        (phasedGauge hPF hp hMoment hμ I (primaryKey o, Gauges.wallCopy I (primaryKey o) i, -1, 0)
          ω - Gauges.potential hPF hp hMoment hμ I
            (primaryKey o, Gauges.wallCopy I (primaryKey o) i, -1, 0) ω)| := by
    unfold labelIncrement
    rw [abs_sub_comm]
    ring_nf
  rw [e1, e2, e3, e4]
  set X := (phasedGauge hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, ⌊RB.1.2 tB⌋, 0) ω -
      Gauges.potential hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, ⌊RB.1.2 tB⌋, 0) ω) -
    (phasedGauge hPF hp hMoment hμ I
        (primaryKey o, Gauges.wallCopy I (primaryKey o) i, ⌊RW.1.2 tW⌋, 0) ω -
      Gauges.potential hPF hp hMoment hμ I
        (primaryKey o, Gauges.wallCopy I (primaryKey o) i, ⌊RW.1.2 tW⌋, 0) ω) with hX
  have key : ∀ (g₁ v₁ P r₁ f₁ c₁ g₂ v₂ r₂ f₂ c₂ : ℝ),
      |((g₁ - v₁) + P + r₁ - f₁ * c₁) - ((g₂ - v₂) + P + r₂ - f₂ * c₂)| ≤
        |(g₁ - v₁) - (g₂ - v₂)| + |r₁| + |r₂| + |f₁ * c₁| + |f₂ * c₂| := by
    intro g₁ v₁ P r₁ f₁ c₁ g₂ v₂ r₂ f₂ c₂
    rw [abs_le]
    constructor
    · linarith [neg_abs_le ((g₁ - v₁) - (g₂ - v₂)), neg_abs_le r₁, le_abs_self r₂,
        le_abs_self (f₁ * c₁), neg_abs_le (f₂ * c₂)]
    · linarith [le_abs_self ((g₁ - v₁) - (g₂ - v₂)), le_abs_self r₁, neg_abs_le r₂,
        neg_abs_le (f₁ * c₁), le_abs_self (f₂ * c₂)]
  refine (key _ _ _ _ _ _ _ _ _ _ _).trans ?_
  linarith [hchain, hdB, hdW, hDB, hDW, hCB, hCW, hfB, hfW]

theorem L1_add {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {f g : Ω → ℝ} {a b : ℝ}
    (hf : Integrable f ν ∧ (∫ ω, f ω ∂ν) ≤ a) (hg : Integrable g ν ∧ (∫ ω, g ω ∂ν) ≤ b) :
    Integrable (fun ω => f ω + g ω) ν ∧ (∫ ω, (f ω + g ω) ∂ν) ≤ a + b :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1]; exact add_le_add hf.2 hg.2⟩

theorem measurable_switchCost (I : Run P p S) (o : Fin 2) (i : ℤ) :
    Measurable (switchCost hPF hp hMoment hμ I o i) :=
  (Recipes.Primary.measurable_interpolatedGauge I.f.h (measurable_env I _)
    (measurable_baselineRoad I o) (fun _ => measurable_phasedGauge hPF hp hMoment hμ I _)
    (measurable_cutPair_fst I o i)).sub (measurable_cutGauge hPF hp hMoment hμ I o i)

/-- **I4 at one run.** With I1 at this run (constant `Kc`), the switch at every primary cut has
`L¹` norm at most `(10 + 9 Kc) β`. -/
theorem switch_bound_run (I : Run P p S) (hI : Closure.Improvement.Side I) (Kc : ℝ)
    (hK : ∀ (l l' : I.Λ), labelWorld l = labelWorld l' →
      (∀ a ω, |(phasedRegistration I a l ω).1 - (phasedRegistration I a l' ω).1| +
        |(phasedRegistration I a l ω).2 - (phasedRegistration I a l' ω).2| ≤ 1) →
      Integrable (fun ω => phasedGauge hPF hp hMoment hμ I l' ω -
          phasedGauge hPF hp hMoment hμ I l ω -
        (Gauges.potential hPF hp hMoment hμ I l' ω - Gauges.potential hPF hp hMoment hμ I l ω))
          (I.Q F) ∧
      (∫ ω, |phasedGauge hPF hp hMoment hμ I l' ω - phasedGauge hPF hp hMoment hμ I l ω -
        (Gauges.potential hPF hp hMoment hμ I l' ω - Gauges.potential hPF hp hMoment hμ I l ω)|
          ∂I.Q F) ≤ Kc * I.β)
    (o : Fin 2) (i : ℤ) :
    Integrable (switchCost hPF hp hMoment hμ I o i) (I.Q F) ∧
      (∫ ω, |switchCost hPF hp hMoment hμ I o i ω| ∂I.Q F) ≤ (10 + 9 * Kc) * I.β := by
  have h := Recipes.Primary.phaseExact_of_dvd I hI.phase_divisor o
  have inc : ∀ (l l' : I.Λ), labelWorld l = labelWorld l' →
      (∀ a ω, |(phasedRegistration I a l ω).1 - (phasedRegistration I a l' ω).1| +
        |(phasedRegistration I a l ω).2 - (phasedRegistration I a l' ω).2| ≤ 1) →
      Integrable (fun ω => |labelIncrement hPF hp hMoment hμ I l l' ω|) (I.Q F) ∧
      (∫ ω, |labelIncrement hPF hp hMoment hμ I l l' ω| ∂I.Q F) ≤ Kc * I.β :=
    fun l l' hw hn => ⟨(hK l l' hw hn).1.abs, (hK l l' hw hn).2⟩
  have hE1 := inc (primaryKey o, baselineCopy I o, i - 1, 0) (primaryKey o, baselineCopy I o, i, 0)
    rfl (fun a ω => registration_succ' I _ _ (i - 1) i (by ring) a ω)
  have hE2 := inc (primaryKey o, baselineCopy I o, i, 0)
    (primaryKey o, Gauges.wallCopy I (primaryKey o) i, 0, 0) rfl
    (fun a ω => baseline_wall_neighbours I o i h a ω)
  have hE3 := inc (primaryKey o, Gauges.wallCopy I (primaryKey o) i, -1, 0)
    (primaryKey o, Gauges.wallCopy I (primaryKey o) i, 0, 0) rfl
    (fun a ω => registration_succ' I _ _ (-1) 0 (by norm_num) a ω)
  have hE4 := inc (primaryKey o, Gauges.wallCopy I (primaryKey o) i, -2, 0)
    (primaryKey o, Gauges.wallCopy I (primaryKey o) i, -1, 0) rfl
    (fun a ω => registration_succ' I _ _ (-2) (-1) (by norm_num) a ω)
  have dfe : ∀ (c : RoadCopy I.periods I.plan.phaseSize) (k : ℤ),
      Integrable (labelDefect hPF hp hMoment hμ I (primaryKey o) c k) (I.Q F) ∧
      (∫ ω, labelDefect hPF hp hMoment hμ I (primaryKey o) c k ω ∂I.Q F) ≤ I.β :=
    fun c k => ⟨(actualDefect_bound hPF hp hMoment hμ I hI (primaryKey o) c k).1,
      (actualDefect_bound hPF hp hMoment hμ I hI (primaryKey o) c k).2.1⟩
  have per : ∀ (c : RoadCopy I.periods I.plan.phaseSize) (k : ℤ),
      Integrable (fun ω => |labelPeriod hPF hp hMoment hμ I (primaryKey o) c k ω|) (I.Q F) ∧
      (∫ ω, |labelPeriod hPF hp hMoment hμ I (primaryKey o) c k ω| ∂I.Q F) ≤ (1 + Kc) * I.β :=
    fun c k => ⟨(labelPeriod_bound_run hPF hp hMoment hμ I hI Kc hK (primaryKey o) c k).1.abs,
      (labelPeriod_bound_run hPF hp hMoment hμ I hI Kc hK (primaryKey o) c k).2⟩
  have hchain := L1_add (L1_add (L1_add hE1 hE2) hE3) hE4
  have hdef := L1_add (L1_add (L1_add (L1_add (dfe (baselineCopy I o) (i - 1))
    (dfe (baselineCopy I o) i)) (dfe (Gauges.wallCopy I (primaryKey o) i) 0))
    (dfe (Gauges.wallCopy I (primaryKey o) i) (-1))) (dfe (Gauges.wallCopy I (primaryKey o) i) (-2))
  have hper := L1_add (L1_add (L1_add (L1_add (per (baselineCopy I o) (i - 1))
    (per (baselineCopy I o) i)) (per (Gauges.wallCopy I (primaryKey o) i) 0))
    (per (Gauges.wallCopy I (primaryKey o) i) (-1))) (per (Gauges.wallCopy I (primaryKey o) i) (-2))
  have htot := L1_add (L1_add hchain hdef) hper
  have hbound : ∀ᵐ ω ∂I.Q F, |switchCost hPF hp hMoment hμ I o i ω| ≤
      (|labelIncrement hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, i - 1, 0)
          (primaryKey o, baselineCopy I o, i, 0) ω| +
        |labelIncrement hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, i, 0)
          (primaryKey o, Gauges.wallCopy I (primaryKey o) i, 0, 0) ω| +
        |labelIncrement hPF hp hMoment hμ I (primaryKey o, Gauges.wallCopy I (primaryKey o) i, -1, 0)
          (primaryKey o, Gauges.wallCopy I (primaryKey o) i, 0, 0) ω| +
        |labelIncrement hPF hp hMoment hμ I (primaryKey o, Gauges.wallCopy I (primaryKey o) i, -2, 0)
          (primaryKey o, Gauges.wallCopy I (primaryKey o) i, -1, 0) ω|) +
      (labelDefect hPF hp hMoment hμ I (primaryKey o) (baselineCopy I o) (i - 1) ω +
        labelDefect hPF hp hMoment hμ I (primaryKey o) (baselineCopy I o) i ω +
        labelDefect hPF hp hMoment hμ I (primaryKey o) (Gauges.wallCopy I (primaryKey o) i) 0 ω +
        labelDefect hPF hp hMoment hμ I (primaryKey o) (Gauges.wallCopy I (primaryKey o) i) (-1) ω +
        labelDefect hPF hp hMoment hμ I (primaryKey o) (Gauges.wallCopy I (primaryKey o) i) (-2) ω) +
      (|labelPeriod hPF hp hMoment hμ I (primaryKey o) (baselineCopy I o) (i - 1) ω| +
        |labelPeriod hPF hp hMoment hμ I (primaryKey o) (baselineCopy I o) i ω| +
        |labelPeriod hPF hp hMoment hμ I (primaryKey o) (Gauges.wallCopy I (primaryKey o) i) 0 ω| +
        |labelPeriod hPF hp hMoment hμ I (primaryKey o) (Gauges.wallCopy I (primaryKey o) i) (-1) ω| +
        |labelPeriod hPF hp hMoment hμ I (primaryKey o) (Gauges.wallCopy I (primaryKey o) i) (-2)
          ω|) := by
    filter_upwards [ae_cutHit I hPF hI o, ae_defect_nonneg hPF hp hMoment hμ I (primaryKey o)]
      with ω hω hd
    exact abs_switchCost_le hPF hp hMoment hμ I hI o i ω (hω i) hd
  have hint : Integrable (switchCost hPF hp hMoment hμ I o i) (I.Q F) :=
    htot.1.mono' (measurable_switchCost hPF hp hMoment hμ I o i).aestronglyMeasurable
      (hbound.mono fun ω hω => by rwa [Real.norm_eq_abs])
  refine ⟨hint, ?_⟩
  calc (∫ ω, |switchCost hPF hp hMoment hμ I o i ω| ∂I.Q F)
      ≤ _ := integral_mono_ae hint.abs htot.1 hbound
    _ ≤ _ := htot.2
    _ = (10 + 9 * Kc) * I.β := by ring

/-- **I4 from I1.** The switch at every primary cut has `L¹` norm at most `(10 + 9K) β`, where
`K` is I1's constant. -/
theorem switch_bound_of
    (hI1 : ∃ K : StructuralConstant μ, ∀ (S : Schedule μ) (I : Run P p S),
      Closure.Improvement.Side I → ∀ (l l' : I.Λ), labelWorld l = labelWorld l' →
      (∀ a ω, |(phasedRegistration I a l ω).1 - (phasedRegistration I a l' ω).1| +
        |(phasedRegistration I a l ω).2 - (phasedRegistration I a l' ω).2| ≤ 1) →
      Integrable (fun ω => phasedGauge hPF hp hMoment hμ I l' ω -
          phasedGauge hPF hp hMoment hμ I l ω -
        (Gauges.potential hPF hp hMoment hμ I l' ω - Gauges.potential hPF hp hMoment hμ I l ω))
          (I.Q F) ∧
      (∫ ω, |phasedGauge hPF hp hMoment hμ I l' ω - phasedGauge hPF hp hMoment hμ I l ω -
        (Gauges.potential hPF hp hMoment hμ I l' ω - Gauges.potential hPF hp hMoment hμ I l ω)|
          ∂I.Q F) ≤ K.at I * I.β) :
    ∃ Cs : StructuralConstant μ, ∀ (S : Schedule μ) (I : Run P p S),
      Closure.Improvement.Side I → ∀ (o : Fin 2) (i : ℤ),
        Integrable (switchCost hPF hp hMoment hμ I o i) (I.Q F) ∧
        (∫ ω, |switchCost hPF hp hMoment hμ I o i ω| ∂I.Q F) ≤ Cs.at I * I.β := by
  obtain ⟨K, hK⟩ := hI1
  refine ⟨fun f H Cnet => 10 + 9 * K f H Cnet, fun S I hI o i => ?_⟩
  have h := switch_bound_run hPF hp hMoment hμ I hI (K.at I) (hK S I hI) o i
  exact ⟨h.1, h.2.trans_eq (by simp only [StructuralConstant.at])⟩

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary
