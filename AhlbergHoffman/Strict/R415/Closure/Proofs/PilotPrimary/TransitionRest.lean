/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.TransitionRestPieces

/-! # The transition remainder

The seams are taken at a random primary intersection, uniformly over the occurrence window, and the
remainder is a fixed sum of local variables having mean `Cβ`.

`transitionRest = C_i^± β − (62 links)` telescopes, in the transition world `w = (o, side, i)`,
into nine pieces. For the incoming transition (`side = 0`):
1. the seam `g_i − h^w_B(c_i)` (the switch bound plus two suprema of the common gauge window bound:
   `abs_baselineSeam_le`);
2. the corrected baseline window from `c_i` to the first meeting (clock `i ± 8r` to `i + 1 ± 8r`);
3. and 7. the two meeting switches (`spelledTransitionSwitch`, the transition switch bound);
4. and 6. the corrected movements on the first and last chain walls between the meetings and the
   chain's end centers;
5. the 61 corrected center-to-center movements on the intervening walls;
8. the corrected spare window from the last meeting to the spare cut `i + 64`;
9. the seam `h^w_S(i + 64) − H_s(i + 64)` (two suprema of the common gauge window bound:
   `abs_spareSeam_le`).
The outgoing transition is symmetric. The road windows are at most twice three corrected
periods of their label road in `w` and every wall movement is at most six corrected periods of
its wall (all clocks are explicit, `s < 1/4`), so the corrected period bound bounds them. Hence
`E|transitionRest| ≤ (Cs + 4 C11 + C13 + 390 Cg) β`.

The corrected period bound, the switch bound, the common gauge window bound and the transition
switch bound enter only as the explicit premises of `transitionRest_bound_of` (their exact
statements, with the definitions of `Transitions.lean` unfolded). The common-input gauge's marked
values never matter (they cancel in each seam), so they enter as a parameter `G`, instantiated
with `commonGauge` in `Transitions.lean`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary

open Integrator Recipes Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

theorem L1_const_mul {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {f : Ω → ℝ} {a c : ℝ}
    (hc : 0 ≤ c) (hf : Integrable f ν ∧ (∫ ω, f ω ∂ν) ≤ a) :
    Integrable (fun ω => c * f ω) ν ∧ (∫ ω, c * f ω ∂ν) ≤ c * a :=
  ⟨hf.1.const_mul c, by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hf.2 hc⟩

theorem L1_sum {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {ι : Type*} (s : Finset ι)
    {f : ι → Ω → ℝ} {a : ℝ} (hf : ∀ k ∈ s, Integrable (f k) ν ∧ (∫ ω, f k ω ∂ν) ≤ a) :
    Integrable (fun ω => ∑ k ∈ s, f k ω) ν ∧ (∫ ω, ∑ k ∈ s, f k ω ∂ν) ≤ s.card * a := by
  refine ⟨integrable_finsetSum _ fun k hk => (hf k hk).1, ?_⟩
  rw [integral_finsetSum _ fun k hk => (hf k hk).1]
  calc ∑ k ∈ s, ∫ ω, f k ω ∂ν ≤ ∑ k ∈ s, a := Finset.sum_le_sum fun k hk => (hf k hk).2
    _ = s.card * a := by rw [Finset.sum_const, nsmul_eq_mul]

theorem card_Icc_three (t : ℤ) : (Finset.Icc (t - 1) (t + 1)).card = 3 := by
  rw [Int.card_Icc]
  omega

theorem card_Icc_six : (Finset.Icc (-2 : ℤ) 3).card = 6 := by
  rw [Int.card_Icc]
  rfl

theorem abs_add9_le (a b c d e f g h k : ℝ) :
    |a + b + c + d + e + f + g + h + k| ≤
      |a| + |b| + |c| + |d| + |e| + |f| + |g| + |h| + |k| := by
  have h1 := abs_add_le (a + b + c + d + e + f + g + h) k
  have h2 := abs_add_le (a + b + c + d + e + f + g) h
  have h3 := abs_add_le (a + b + c + d + e + f) g
  have h4 := abs_add_le (a + b + c + d + e) f
  have h5 := abs_add_le (a + b + c + d) e
  have h6 := abs_add_le (a + b + c) d
  have h7 := abs_add_le (a + b) c
  have h8 := abs_add_le a b
  linarith

theorem fin_cast_le (t : Fin 61) : 0 ≤ ((t : ℕ) : ℝ) ∧ ((t : ℕ) : ℝ) ≤ 60 := by
  refine ⟨Nat.cast_nonneg _, ?_⟩
  have : (t : ℕ) ≤ 60 := Nat.lt_succ_iff.mp t.isLt
  exact_mod_cast this

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-! ### The incoming transition -/

/-- The envelope of the incoming remainder. -/
def incomingEnvelope (I : Run P p S)
    (G : WorldKey → RoadCopy I.periods I.plan.phaseSize → ℤ → I.Ω → ℝ) (o : Fin 2) (i : ℤ)
    (ω : I.Ω) : ℝ :=
  (|switchCost hPF hp hMoment hμ I o i ω| + seamB hPF hp hMoment hμ I G (primaryKey o) o i ω +
      seamB hPF hp hMoment hμ I G (transitionKey I o 0 i) o i ω) +
    2 * ∑ k ∈ Finset.Icc (i - 1) (i + 1),
      |labelPeriod hPF hp hMoment hμ I (transitionKey I o 0 i) (baselineCopy I o) k ω| +
    spelledTransitionSwitch hPF hp hMoment hμ I o 0 i ω +
    ∑ k ∈ Finset.Icc (-2 : ℤ) 3, |labelPeriod hPF hp hMoment hμ I (transitionKey I o 0 i)
      (Gauges.wallCopy I (transitionKey I o 0 i) (i + 1)) k ω| +
    ∑ t : Fin 61, ∑ k ∈ Finset.Icc (-2 : ℤ) 3, |labelPeriod hPF hp hMoment hμ I
      (transitionKey I o 0 i) (Gauges.wallCopy I (transitionKey I o 0 i) (i + 2 + (t : ℕ))) k ω| +
    ∑ k ∈ Finset.Icc (-2 : ℤ) 3, |labelPeriod hPF hp hMoment hμ I (transitionKey I o 0 i)
      (Gauges.wallCopy I (transitionKey I o 0 i) (i + 63)) k ω| +
    2 * ∑ k ∈ Finset.Icc (i + 63 - 1) (i + 63 + 1),
      |labelPeriod hPF hp hMoment hμ I (transitionKey I o 0 i) (spareCopy I o) k ω| +
    (seamS hPF hp hMoment hμ I G (transitionKey I o 0 i) o (i + 64) ω +
      seamS hPF hp hMoment hμ I G (spareComparisonKey o) o (i + 64) ω)

/-- Pathwise bound of the incoming remainder on the event that `c_i` and both meetings are
actual meetings. -/
theorem abs_transitionRest_incoming_le (I : Run P p S) (hI : Closure.Improvement.Side I)
    (G : WorldKey → RoadCopy I.periods I.plan.phaseSize → ℤ → I.Ω → ℝ) (o : Fin 2) (i : ℤ)
    (ω : I.Ω) (hcut : CutHit I o i ω)
    (hm1 : ∃ a b, P1.windowMeeting (((i + 1 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
      (((i + 1 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
      (((((i + 1) - i : ℤ) : ℝ) * Recipes.Primary.slope I + 0) -
        wallHeight I (transitionKey I o 0 i) (i + 1) ω - Recipes.Primary.heightRadius I)
      (((((i + 1) - i : ℤ) : ℝ) * Recipes.Primary.slope I + 0) -
        wallHeight I (transitionKey I o 0 i) (i + 1) ω + Recipes.Primary.heightRadius I)
      (baselineRoad I o ω, Links.wall I (transitionKey I o 0 i) (i + 1) ω) a b)
    (hm2 : ∃ a b, P1.windowMeeting (((i + 63 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
      (((i + 63 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
      (((((i + 63) - i : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I) -
        wallHeight I (transitionKey I o 0 i) (i + 63) ω - Recipes.Primary.heightRadius I)
      (((((i + 63) - i : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I) -
        wallHeight I (transitionKey I o 0 i) (i + 63) ω + Recipes.Primary.heightRadius I)
      (spareRoad I o ω, Links.wall I (transitionKey I o 0 i) (i + 63) ω) a b) :
    |transitionRest hPF hp hMoment hμ I o 0 i ω| ≤
      incomingEnvelope hPF hp hMoment hμ I G o i ω := by
  have hβ := I.β_pos.ne'
  have hs0 := slope_pos I
  have hs1 := slope_lt I
  have hsl : Recipes.Primary.slope I = (I.plan.g.s : ℝ) := rfl
  have hhR := heightRadius_le_slope I
  have hcR0 := cutRadius_nonneg I
  have hcR1 := cutRadius_le I
  have hk0 : transitionStart 0 i = i := by simp only [transitionStart, ↓reduceIte]
  have hroadB := ((road_reuse I hI o ω).2 0 i).1
  have hroadS := ((road_reuse I hI o ω).2 0 i).2
  have hrow : ∀ j : ℤ, transitionRow I 0 i j = ((j : ℝ) + 1 / 2) * Recipes.Primary.slope I +
      10 * Recipes.Primary.slope I * (((j : ℝ) + 1 / 2 - i) / 64) -
        (i : ℝ) * Recipes.Primary.slope I := by
    intro j
    simp only [Closure.Improvement.transitionRow, transitionRowAbs, ↓reduceIte,
      Deterministic.Slots.incomingRow]
  have c1 := transitionMeet_clocks I hI o 0 i (i + 1) 0 (baselineRoad I o ω) ω hm1
  have c2 := transitionMeet_clocks I hI o 0 i (i + 63) (10 * Recipes.Primary.slope I)
    (spareRoad I o ω) ω hm2
  have c1r := abs_le.mp c1.1
  have c1w := abs_le.mp c1.2
  have c2r := abs_le.mp c2.1
  have c2w := abs_le.mp c2.2
  push_cast at c1r c2r
  have hφ1 := wallPhase_mem I (transitionKey I o 0 i) (i + 1) ω
  have hφ63 := wallPhase_mem I (transitionKey I o 0 i) (i + 63) ω
  -- the identity
  have hid : transitionRest hPF hp hMoment hμ I o 0 i ω =
      (cutGauge hPF hp hMoment hμ I o i ω -
        labelInterp hPF hp hMoment hμ I (transitionKey I o 0 i) (baselineCopy I o) ω
          ((cutPair I o i ω).1 : ℝ)) +
      (P2.rawOccurrenceCost I.f.h (transitionEnvironment I o 0 i ω) (baselineRoad I o ω)
          ((cutPair I o i ω).1 : ℝ)
          ((transitionMeeting I o 0 i (baselineRoad I o ω) 0 (i + 1) ω).1 : ℝ) -
        labelInterp hPF hp hMoment hμ I (transitionKey I o 0 i) (baselineCopy I o) ω
          ((transitionMeeting I o 0 i (baselineRoad I o ω) 0 (i + 1) ω).1 : ℝ) +
        labelInterp hPF hp hMoment hμ I (transitionKey I o 0 i) (baselineCopy I o) ω
          ((cutPair I o i ω).1 : ℝ)) +
      (labelInterp hPF hp hMoment hμ I (transitionKey I o 0 i) (baselineCopy I o) ω
          ((transitionMeeting I o 0 i (baselineRoad I o ω) 0 (i + 1) ω).1 : ℝ) -
        phasedInterpolatedGauge hPF hp hMoment hμ I (transitionKey I o 0 i) (i + 1) ω
          ((transitionMeeting I o 0 i (baselineRoad I o ω) 0 (i + 1) ω).2 : ℝ)) +
      (P2.rawOccurrenceCost I.f.h (transitionEnvironment I o 0 i ω)
          (transitionWall I o 0 i (i + 1) ω)
          ((transitionMeeting I o 0 i (baselineRoad I o ω) 0 (i + 1) ω).2 : ℝ)
          (transitionCenter I o 0 i (i + 1) (transitionRow I 0 i (i + 1)) ω) -
        phasedInterpolatedGauge hPF hp hMoment hμ I (transitionKey I o 0 i) (i + 1) ω
          (transitionCenter I o 0 i (i + 1) (transitionRow I 0 i (i + 1)) ω) +
        phasedInterpolatedGauge hPF hp hMoment hμ I (transitionKey I o 0 i) (i + 1) ω
          ((transitionMeeting I o 0 i (baselineRoad I o ω) 0 (i + 1) ω).2 : ℝ)) +
      (chainInterior hPF hp hMoment hμ I o 0 i ω -
        ∑ t : Fin 62, transitionLink hPF hp hMoment hμ I o 0 i (i + 1 + (t : ℕ)) ω) +
      (P2.rawOccurrenceCost I.f.h (transitionEnvironment I o 0 i ω)
          (transitionWall I o 0 i (i + 63) ω)
          (transitionCenter I o 0 i (i + 63) (transitionRow I 0 i (i + 62)) ω)
          ((transitionMeeting I o 0 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i + 63)
            ω).2 : ℝ) -
        phasedInterpolatedGauge hPF hp hMoment hμ I (transitionKey I o 0 i) (i + 63) ω
          ((transitionMeeting I o 0 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i + 63)
            ω).2 : ℝ) +
        phasedInterpolatedGauge hPF hp hMoment hμ I (transitionKey I o 0 i) (i + 63) ω
          (transitionCenter I o 0 i (i + 63) (transitionRow I 0 i (i + 62)) ω)) +
      (phasedInterpolatedGauge hPF hp hMoment hμ I (transitionKey I o 0 i) (i + 63) ω
          ((transitionMeeting I o 0 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i + 63)
            ω).2 : ℝ) -
        labelInterp hPF hp hMoment hμ I (transitionKey I o 0 i) (spareCopy I o) ω
          ((transitionMeeting I o 0 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i + 63)
            ω).1 : ℝ)) +
      (P2.rawOccurrenceCost I.f.h (transitionEnvironment I o 0 i ω) (spareRoad I o ω)
          ((transitionMeeting I o 0 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i + 63)
            ω).1 : ℝ) (spareCut I o (i + 64) ω) -
        labelInterp hPF hp hMoment hμ I (transitionKey I o 0 i) (spareCopy I o) ω
          (spareCut I o (i + 64) ω) +
        labelInterp hPF hp hMoment hμ I (transitionKey I o 0 i) (spareCopy I o) ω
          ((transitionMeeting I o 0 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i + 63)
            ω).1 : ℝ)) +
      (labelInterp hPF hp hMoment hμ I (transitionKey I o 0 i) (spareCopy I o) ω
          (spareCut I o (i + 64) ω) - spareGauge hPF hp hMoment hμ I o (i + 64) ω) := by
    have ht : transition hPF hp hMoment hμ I o 0 i ω * I.β =
        incomingRaw hPF hp hMoment hμ I o i ω - spareGauge hPF hp hMoment hμ I o (i + 64) ω +
          cutGauge hPF hp hMoment hμ I o i ω := by
      simp only [transition, ↓reduceIte]
      field_simp
    unfold transitionRest
    rw [ht]
    unfold incomingRaw chainEnds transitionCenterGauge
    rw [hk0]
    ring
  -- 1. the seam at c_i
  have b1 := abs_baselineSeam_le hPF hp hMoment hμ I hI G (transitionKey I o 0 i) o i ω hroadB
    hcut
  -- 2. the baseline window
  have b2 : |P2.rawOccurrenceCost I.f.h (transitionEnvironment I o 0 i ω) (baselineRoad I o ω)
        ((cutPair I o i ω).1 : ℝ)
        ((transitionMeeting I o 0 i (baselineRoad I o ω) 0 (i + 1) ω).1 : ℝ) -
      labelInterp hPF hp hMoment hμ I (transitionKey I o 0 i) (baselineCopy I o) ω
        ((transitionMeeting I o 0 i (baselineRoad I o ω) 0 (i + 1) ω).1 : ℝ) +
      labelInterp hPF hp hMoment hμ I (transitionKey I o 0 i) (baselineCopy I o) ω
        ((cutPair I o i ω).1 : ℝ)| ≤
      2 * ∑ k ∈ Finset.Icc (i - 1) (i + 1),
        |labelPeriod hPF hp hMoment hμ I (transitionKey I o 0 i) (baselineCopy I o) k ω| := by
    have hc := cut_baseline_clock I o i ω hcut
    have h := abs_corrected_unit_le I.f.h (Gauges.environment I (transitionKey I o 0 i) ω)
      (baselineRoad I o ω)
      (fun k => phasedGauge hPF hp hMoment hμ I (transitionKey I o 0 i, baselineCopy I o, k, 0) ω)
      i hcR1 ((cutPair I o i ω).1 : ℝ)
      ((transitionMeeting I o 0 i (baselineRoad I o ω) 0 (i + 1) ω).1 : ℝ) hc
      (abs_le.mpr ⟨by linarith, by linarith⟩)
    unfold labelInterp labelPeriod
    rw [hroadB]
    exact h
  -- 3 and 7. the meeting switches
  have b37 : |labelInterp hPF hp hMoment hμ I (transitionKey I o 0 i) (baselineCopy I o) ω
        ((transitionMeeting I o 0 i (baselineRoad I o ω) 0 (i + 1) ω).1 : ℝ) -
      phasedInterpolatedGauge hPF hp hMoment hμ I (transitionKey I o 0 i) (i + 1) ω
        ((transitionMeeting I o 0 i (baselineRoad I o ω) 0 (i + 1) ω).2 : ℝ)| +
      |phasedInterpolatedGauge hPF hp hMoment hμ I (transitionKey I o 0 i) (i + 63) ω
        ((transitionMeeting I o 0 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i + 63)
          ω).2 : ℝ) -
      labelInterp hPF hp hMoment hμ I (transitionKey I o 0 i) (spareCopy I o) ω
        ((transitionMeeting I o 0 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i + 63)
          ω).1 : ℝ)| = spelledTransitionSwitch hPF hp hMoment hμ I o 0 i ω := by
    simp only [spelledTransitionSwitch, labelInterp, hk0, ↓reduceIte]
  -- 4. the first wall
  have b4 : |P2.rawOccurrenceCost I.f.h (transitionEnvironment I o 0 i ω)
        (transitionWall I o 0 i (i + 1) ω)
        ((transitionMeeting I o 0 i (baselineRoad I o ω) 0 (i + 1) ω).2 : ℝ)
        (transitionCenter I o 0 i (i + 1) (transitionRow I 0 i (i + 1)) ω) -
      phasedInterpolatedGauge hPF hp hMoment hμ I (transitionKey I o 0 i) (i + 1) ω
        (transitionCenter I o 0 i (i + 1) (transitionRow I 0 i (i + 1)) ω) +
      phasedInterpolatedGauge hPF hp hMoment hμ I (transitionKey I o 0 i) (i + 1) ω
        ((transitionMeeting I o 0 i (baselineRoad I o ω) 0 (i + 1) ω).2 : ℝ)| ≤
      ∑ k ∈ Finset.Icc (-2 : ℤ) 3, |labelPeriod hPF hp hMoment hμ I (transitionKey I o 0 i)
        (Gauges.wallCopy I (transitionKey I o 0 i) (i + 1)) k ω| := by
    have hcl : (Links.wall I (transitionKey I o 0 i) (i + 1) ω).1.2
        (transitionCenter I o 0 i (i + 1) (transitionRow I 0 i (i + 1)) ω) =
        Recipes.Primary.slope I / 2 + 15 * Recipes.Primary.slope I / 64 -
          wallPhase I (transitionKey I o 0 i) (i + 1) ω := by
      rw [transitionCenter_clock I hI o 0 i (i + 1) _ ω, hrow]
      push_cast
      ring
    exact abs_corrected_short_le I.f.h (Gauges.environment I (transitionKey I o 0 i) ω)
      (Links.wall I (transitionKey I o 0 i) (i + 1) ω)
      (phasedMarkedGauge hPF hp hMoment hμ I (transitionKey I o 0 i) (i + 1) ω) _ _
      (by rw [hcl]; linarith) (by rw [hcl]; linarith) (by linarith) (by linarith)
  -- 5. the interior walls
  have b5 : |chainInterior hPF hp hMoment hμ I o 0 i ω -
        ∑ t : Fin 62, transitionLink hPF hp hMoment hμ I o 0 i (i + 1 + (t : ℕ)) ω| ≤
      ∑ t : Fin 61, ∑ k ∈ Finset.Icc (-2 : ℤ) 3, |labelPeriod hPF hp hMoment hμ I
        (transitionKey I o 0 i) (Gauges.wallCopy I (transitionKey I o 0 i) (i + 2 + (t : ℕ)))
          k ω| := by
    have he : chainInterior hPF hp hMoment hμ I o 0 i ω -
        ∑ t : Fin 62, transitionLink hPF hp hMoment hμ I o 0 i (i + 1 + (t : ℕ)) ω =
        ∑ t : Fin 61, Deterministic.Slots.correctedOccurrenceCost I.f.h
          (transitionEnvironment I o 0 i ω)
          (transitionWall I o 0 i (i + 2 + (t : ℕ)) ω)
          (phasedMarkedGauge hPF hp hMoment hμ I (transitionKey I o 0 i) (i + 2 + (t : ℕ)) ω)
          (transitionCenter I o 0 i (i + 2 + (t : ℕ)) (transitionRow I 0 i (i + 1 + (t : ℕ))) ω)
          (transitionCenter I o 0 i (i + 2 + (t : ℕ)) (transitionRow I 0 i (i + 2 + (t : ℕ)))
            ω) := by
      unfold chainInterior
      rw [hk0]
      ring
    rw [he]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
    have ht := fin_cast_le t
    have hst : Recipes.Primary.slope I * ((t : ℕ) : ℝ) ≤ Recipes.Primary.slope I * 60 :=
      mul_le_mul_of_nonneg_left ht.2 hs0.le
    have hst0 : 0 ≤ Recipes.Primary.slope I * ((t : ℕ) : ℝ) := mul_nonneg hs0.le ht.1
    have hφ := wallPhase_mem I (transitionKey I o 0 i) (i + 2 + (t : ℕ)) ω
    have hcs : (Links.wall I (transitionKey I o 0 i) (i + 2 + (t : ℕ)) ω).1.2
        (transitionCenter I o 0 i (i + 2 + (t : ℕ)) (transitionRow I 0 i (i + 1 + (t : ℕ))) ω) =
        -(Recipes.Primary.slope I / 2) +
          10 * Recipes.Primary.slope I * (((t : ℕ) : ℝ) + 3 / 2) / 64 -
          wallPhase I (transitionKey I o 0 i) (i + 2 + (t : ℕ)) ω := by
      rw [transitionCenter_clock I hI o 0 i _ _ ω, hrow]
      push_cast
      ring
    have hce : (Links.wall I (transitionKey I o 0 i) (i + 2 + (t : ℕ)) ω).1.2
        (transitionCenter I o 0 i (i + 2 + (t : ℕ)) (transitionRow I 0 i (i + 2 + (t : ℕ))) ω) =
        Recipes.Primary.slope I / 2 +
          10 * Recipes.Primary.slope I * (((t : ℕ) : ℝ) + 5 / 2) / 64 -
          wallPhase I (transitionKey I o 0 i) (i + 2 + (t : ℕ)) ω := by
      rw [transitionCenter_clock I hI o 0 i _ _ ω, hrow]
      push_cast
      ring
    exact abs_corrected_short_le I.f.h (Gauges.environment I (transitionKey I o 0 i) ω)
      (Links.wall I (transitionKey I o 0 i) (i + 2 + (t : ℕ)) ω)
      (phasedMarkedGauge hPF hp hMoment hμ I (transitionKey I o 0 i) (i + 2 + (t : ℕ)) ω) _ _
      (by rw [hcs, hce]; linarith) (by rw [hcs, hce]; linarith) (by rw [hcs]; linarith)
      (by rw [hcs]; linarith)
  -- 6. the last wall
  have b6 : |P2.rawOccurrenceCost I.f.h (transitionEnvironment I o 0 i ω)
        (transitionWall I o 0 i (i + 63) ω)
        (transitionCenter I o 0 i (i + 63) (transitionRow I 0 i (i + 62)) ω)
        ((transitionMeeting I o 0 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i + 63)
          ω).2 : ℝ) -
      phasedInterpolatedGauge hPF hp hMoment hμ I (transitionKey I o 0 i) (i + 63) ω
        ((transitionMeeting I o 0 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i + 63)
          ω).2 : ℝ) +
      phasedInterpolatedGauge hPF hp hMoment hμ I (transitionKey I o 0 i) (i + 63) ω
        (transitionCenter I o 0 i (i + 63) (transitionRow I 0 i (i + 62)) ω)| ≤
      ∑ k ∈ Finset.Icc (-2 : ℤ) 3, |labelPeriod hPF hp hMoment hμ I (transitionKey I o 0 i)
        (Gauges.wallCopy I (transitionKey I o 0 i) (i + 63)) k ω| := by
    have hcl : (Links.wall I (transitionKey I o 0 i) (i + 63) ω).1.2
        (transitionCenter I o 0 i (i + 63) (transitionRow I 0 i (i + 62)) ω) =
        -(Recipes.Primary.slope I / 2) + 625 * Recipes.Primary.slope I / 64 -
          wallPhase I (transitionKey I o 0 i) (i + 63) ω := by
      rw [transitionCenter_clock I hI o 0 i (i + 63) _ ω, hrow]
      push_cast
      ring
    exact abs_corrected_short_le I.f.h (Gauges.environment I (transitionKey I o 0 i) ω)
      (Links.wall I (transitionKey I o 0 i) (i + 63) ω)
      (phasedMarkedGauge hPF hp hMoment hμ I (transitionKey I o 0 i) (i + 63) ω) _ _
      (by rw [hcl]; linarith) (by rw [hcl]; linarith) (by rw [hcl]; linarith)
      (by rw [hcl]; linarith)
  -- 8. the spare window
  have b8 : |P2.rawOccurrenceCost I.f.h (transitionEnvironment I o 0 i ω) (spareRoad I o ω)
        ((transitionMeeting I o 0 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i + 63)
          ω).1 : ℝ) (spareCut I o (i + 64) ω) -
      labelInterp hPF hp hMoment hμ I (transitionKey I o 0 i) (spareCopy I o) ω
        (spareCut I o (i + 64) ω) +
      labelInterp hPF hp hMoment hμ I (transitionKey I o 0 i) (spareCopy I o) ω
        ((transitionMeeting I o 0 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i + 63)
          ω).1 : ℝ)| ≤
      2 * ∑ k ∈ Finset.Icc (i + 63 - 1) (i + 63 + 1),
        |labelPeriod hPF hp hMoment hμ I (transitionKey I o 0 i) (spareCopy I o) k ω| := by
    have hsc : (spareRoad I o ω).1.2 (spareCut I o (i + 64) ω) = ((i + 64 : ℤ) : ℝ) :=
      P1.clock_cutParameter _ _
    push_cast at hsc
    have h := abs_corrected_unit_le I.f.h (Gauges.environment I (transitionKey I o 0 i) ω)
      (spareRoad I o ω)
      (fun k => phasedGauge hPF hp hMoment hμ I (transitionKey I o 0 i, spareCopy I o, k, 0) ω)
      (i + 63) hcR1
      ((transitionMeeting I o 0 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i + 63)
        ω).1 : ℝ) (spareCut I o (i + 64) ω) c2.1
      (abs_le.mpr ⟨by rw [hsc]; push_cast; linarith, by rw [hsc]; push_cast; linarith⟩)
    unfold labelInterp labelPeriod
    rw [hroadS]
    exact h
  -- 9. the seam at the spare cut
  have b9 := abs_spareSeam_le hPF hp hMoment hμ I hI G (transitionKey I o 0 i) o (i + 64) ω hroadS
  rw [hid]
  unfold incomingEnvelope
  refine (abs_add9_le _ _ _ _ _ _ _ _ _).trans ?_
  linarith [b1, b2, b37, b4, b5, b6, b8, b9]

/-! ### The outgoing transition -/

/-- The envelope of the outgoing remainder. -/
def outgoingEnvelope (I : Run P p S)
    (G : WorldKey → RoadCopy I.periods I.plan.phaseSize → ℤ → I.Ω → ℝ) (o : Fin 2) (i : ℤ)
    (ω : I.Ω) : ℝ :=
  (seamS hPF hp hMoment hμ I G (transitionKey I o 1 i) o (i - 63) ω +
      seamS hPF hp hMoment hμ I G (spareComparisonKey o) o (i - 63) ω) +
    2 * ∑ k ∈ Finset.Icc (i - 63 - 1) (i - 63 + 1),
      |labelPeriod hPF hp hMoment hμ I (transitionKey I o 1 i) (spareCopy I o) k ω| +
    spelledTransitionSwitch hPF hp hMoment hμ I o 1 i ω +
    ∑ k ∈ Finset.Icc (-2 : ℤ) 3, |labelPeriod hPF hp hMoment hμ I (transitionKey I o 1 i)
      (Gauges.wallCopy I (transitionKey I o 1 i) (i - 62)) k ω| +
    ∑ t : Fin 61, ∑ k ∈ Finset.Icc (-2 : ℤ) 3, |labelPeriod hPF hp hMoment hμ I
      (transitionKey I o 1 i) (Gauges.wallCopy I (transitionKey I o 1 i) (i - 63 + 2 + (t : ℕ)))
        k ω| +
    ∑ k ∈ Finset.Icc (-2 : ℤ) 3, |labelPeriod hPF hp hMoment hμ I (transitionKey I o 1 i)
      (Gauges.wallCopy I (transitionKey I o 1 i) i) k ω| +
    2 * ∑ k ∈ Finset.Icc (i - 1) (i + 1),
      |labelPeriod hPF hp hMoment hμ I (transitionKey I o 1 i) (baselineCopy I o) k ω| +
    (|switchCost hPF hp hMoment hμ I o (i + 1) ω| +
      seamB hPF hp hMoment hμ I G (primaryKey o) o (i + 1) ω +
      seamB hPF hp hMoment hμ I G (transitionKey I o 1 i) o (i + 1) ω)

/-- Pathwise bound of the outgoing remainder on the event that `c_{i+1}` and both meetings are
actual meetings. -/
theorem abs_transitionRest_outgoing_le (I : Run P p S) (hI : Closure.Improvement.Side I)
    (G : WorldKey → RoadCopy I.periods I.plan.phaseSize → ℤ → I.Ω → ℝ) (o : Fin 2) (i : ℤ)
    (ω : I.Ω) (hcut : CutHit I o (i + 1) ω)
    (hm1 : ∃ a b, P1.windowMeeting (((i - 62 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
      (((i - 62 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
      (((((i - 62) - i : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I) -
        wallHeight I (transitionKey I o 1 i) (i - 62) ω - Recipes.Primary.heightRadius I)
      (((((i - 62) - i : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I) -
        wallHeight I (transitionKey I o 1 i) (i - 62) ω + Recipes.Primary.heightRadius I)
      (spareRoad I o ω, Links.wall I (transitionKey I o 1 i) (i - 62) ω) a b)
    (hm2 : ∃ a b, P1.windowMeeting (((i : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
      (((i : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
      ((((i - i : ℤ) : ℝ) * Recipes.Primary.slope I + 0) -
        wallHeight I (transitionKey I o 1 i) i ω - Recipes.Primary.heightRadius I)
      ((((i - i : ℤ) : ℝ) * Recipes.Primary.slope I + 0) -
        wallHeight I (transitionKey I o 1 i) i ω + Recipes.Primary.heightRadius I)
      (baselineRoad I o ω, Links.wall I (transitionKey I o 1 i) i ω) a b) :
    |transitionRest hPF hp hMoment hμ I o 1 i ω| ≤
      outgoingEnvelope hPF hp hMoment hμ I G o i ω := by
  have hβ := I.β_pos.ne'
  have hs0 := slope_pos I
  have hs1 := slope_lt I
  have hsl : Recipes.Primary.slope I = (I.plan.g.s : ℝ) := rfl
  have hhR := heightRadius_le_slope I
  have hcR0 := cutRadius_nonneg I
  have hcR1 := cutRadius_le I
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hk1 : transitionStart 1 i = i - 63 := by
    simp only [transitionStart, h10, ↓reduceIte]
  have hroadB := ((road_reuse I hI o ω).2 1 i).1
  have hroadS := ((road_reuse I hI o ω).2 1 i).2
  have hrow : ∀ j : ℤ, transitionRow I 1 i j = ((j : ℝ) + 1 / 2) * Recipes.Primary.slope I +
      10 * Recipes.Primary.slope I * (1 - ((j : ℝ) + 1 / 2 - ((i - 63 : ℤ) : ℝ)) / 64) -
        (i : ℝ) * Recipes.Primary.slope I := by
    intro j
    simp only [Closure.Improvement.transitionRow, transitionRowAbs, h10, ↓reduceIte,
      Deterministic.Slots.outgoingRow]
  have c1 := transitionMeet_clocks I hI o 1 i (i - 62) (10 * Recipes.Primary.slope I)
    (spareRoad I o ω) ω hm1
  have c2 := transitionMeet_clocks I hI o 1 i i 0 (baselineRoad I o ω) ω hm2
  have c1r := abs_le.mp c1.1
  have c1w := abs_le.mp c1.2
  have c2r := abs_le.mp c2.1
  have c2w := abs_le.mp c2.2
  push_cast at c1r c2r
  have hφ1 := wallPhase_mem I (transitionKey I o 1 i) (i - 62) ω
  have hφ63 := wallPhase_mem I (transitionKey I o 1 i) i ω
  -- the identity
  have hid : transitionRest hPF hp hMoment hμ I o 1 i ω =
      (spareGauge hPF hp hMoment hμ I o (i - 63) ω -
        labelInterp hPF hp hMoment hμ I (transitionKey I o 1 i) (spareCopy I o) ω
          (spareCut I o (i - 63) ω)) +
      (P2.rawOccurrenceCost I.f.h (transitionEnvironment I o 1 i ω) (spareRoad I o ω)
          (spareCut I o (i - 63) ω)
          ((transitionMeeting I o 1 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i - 62)
            ω).1 : ℝ) -
        labelInterp hPF hp hMoment hμ I (transitionKey I o 1 i) (spareCopy I o) ω
          ((transitionMeeting I o 1 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i - 62)
            ω).1 : ℝ) +
        labelInterp hPF hp hMoment hμ I (transitionKey I o 1 i) (spareCopy I o) ω
          (spareCut I o (i - 63) ω)) +
      (labelInterp hPF hp hMoment hμ I (transitionKey I o 1 i) (spareCopy I o) ω
          ((transitionMeeting I o 1 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i - 62)
            ω).1 : ℝ) -
        phasedInterpolatedGauge hPF hp hMoment hμ I (transitionKey I o 1 i) (i - 62) ω
          ((transitionMeeting I o 1 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i - 62)
            ω).2 : ℝ)) +
      (P2.rawOccurrenceCost I.f.h (transitionEnvironment I o 1 i ω)
          (transitionWall I o 1 i (i - 62) ω)
          ((transitionMeeting I o 1 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i - 62)
            ω).2 : ℝ)
          (transitionCenter I o 1 i (i - 62) (transitionRow I 1 i (i - 62)) ω) -
        phasedInterpolatedGauge hPF hp hMoment hμ I (transitionKey I o 1 i) (i - 62) ω
          (transitionCenter I o 1 i (i - 62) (transitionRow I 1 i (i - 62)) ω) +
        phasedInterpolatedGauge hPF hp hMoment hμ I (transitionKey I o 1 i) (i - 62) ω
          ((transitionMeeting I o 1 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i - 62)
            ω).2 : ℝ)) +
      (chainInterior hPF hp hMoment hμ I o 1 i ω -
        ∑ t : Fin 62, transitionLink hPF hp hMoment hμ I o 1 i (i - 62 + (t : ℕ)) ω) +
      (P2.rawOccurrenceCost I.f.h (transitionEnvironment I o 1 i ω) (transitionWall I o 1 i i ω)
          (transitionCenter I o 1 i i (transitionRow I 1 i (i - 1)) ω)
          ((transitionMeeting I o 1 i (baselineRoad I o ω) 0 i ω).2 : ℝ) -
        phasedInterpolatedGauge hPF hp hMoment hμ I (transitionKey I o 1 i) i ω
          ((transitionMeeting I o 1 i (baselineRoad I o ω) 0 i ω).2 : ℝ) +
        phasedInterpolatedGauge hPF hp hMoment hμ I (transitionKey I o 1 i) i ω
          (transitionCenter I o 1 i i (transitionRow I 1 i (i - 1)) ω)) +
      (phasedInterpolatedGauge hPF hp hMoment hμ I (transitionKey I o 1 i) i ω
          ((transitionMeeting I o 1 i (baselineRoad I o ω) 0 i ω).2 : ℝ) -
        labelInterp hPF hp hMoment hμ I (transitionKey I o 1 i) (baselineCopy I o) ω
          ((transitionMeeting I o 1 i (baselineRoad I o ω) 0 i ω).1 : ℝ)) +
      (P2.rawOccurrenceCost I.f.h (transitionEnvironment I o 1 i ω) (baselineRoad I o ω)
          ((transitionMeeting I o 1 i (baselineRoad I o ω) 0 i ω).1 : ℝ)
          ((cutPair I o (i + 1) ω).1 : ℝ) -
        labelInterp hPF hp hMoment hμ I (transitionKey I o 1 i) (baselineCopy I o) ω
          ((cutPair I o (i + 1) ω).1 : ℝ) +
        labelInterp hPF hp hMoment hμ I (transitionKey I o 1 i) (baselineCopy I o) ω
          ((transitionMeeting I o 1 i (baselineRoad I o ω) 0 i ω).1 : ℝ)) +
      (labelInterp hPF hp hMoment hμ I (transitionKey I o 1 i) (baselineCopy I o) ω
          ((cutPair I o (i + 1) ω).1 : ℝ) - cutGauge hPF hp hMoment hμ I o (i + 1) ω) := by
    have ht : transition hPF hp hMoment hμ I o 1 i ω * I.β =
        outgoingRaw hPF hp hMoment hμ I o i ω - cutGauge hPF hp hMoment hμ I o (i + 1) ω +
          spareGauge hPF hp hMoment hμ I o (i - 63) ω := by
      simp only [transition, h10, ↓reduceIte]
      field_simp
    unfold transitionRest
    rw [ht]
    unfold outgoingRaw chainEnds transitionCenterGauge
    rw [hk1, show i - 63 + 1 = i - 62 by ring, show i - 63 + 63 = i by ring,
      show i - 63 + 62 = i - 1 by ring]
    ring
  -- 9. the seam at the spare cut
  have b9 : |spareGauge hPF hp hMoment hμ I o (i - 63) ω -
      labelInterp hPF hp hMoment hμ I (transitionKey I o 1 i) (spareCopy I o) ω
        (spareCut I o (i - 63) ω)| ≤
      seamS hPF hp hMoment hμ I G (transitionKey I o 1 i) o (i - 63) ω +
        seamS hPF hp hMoment hμ I G (spareComparisonKey o) o (i - 63) ω := by
    rw [abs_sub_comm]
    exact abs_spareSeam_le hPF hp hMoment hμ I hI G (transitionKey I o 1 i) o (i - 63) ω hroadS
  -- 8. the spare window
  have b8 : |P2.rawOccurrenceCost I.f.h (transitionEnvironment I o 1 i ω) (spareRoad I o ω)
        (spareCut I o (i - 63) ω)
        ((transitionMeeting I o 1 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i - 62)
          ω).1 : ℝ) -
      labelInterp hPF hp hMoment hμ I (transitionKey I o 1 i) (spareCopy I o) ω
        ((transitionMeeting I o 1 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i - 62)
          ω).1 : ℝ) +
      labelInterp hPF hp hMoment hμ I (transitionKey I o 1 i) (spareCopy I o) ω
        (spareCut I o (i - 63) ω)| ≤
      2 * ∑ k ∈ Finset.Icc (i - 63 - 1) (i - 63 + 1),
        |labelPeriod hPF hp hMoment hμ I (transitionKey I o 1 i) (spareCopy I o) k ω| := by
    have hsc : (spareRoad I o ω).1.2 (spareCut I o (i - 63) ω) = ((i - 63 : ℤ) : ℝ) :=
      P1.clock_cutParameter _ _
    have h := abs_corrected_unit_le I.f.h (Gauges.environment I (transitionKey I o 1 i) ω)
      (spareRoad I o ω)
      (fun k => phasedGauge hPF hp hMoment hμ I (transitionKey I o 1 i, spareCopy I o, k, 0) ω)
      (i - 63) hcR1 (spareCut I o (i - 63) ω)
      ((transitionMeeting I o 1 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i - 62)
        ω).1 : ℝ)
      (by rw [hsc, sub_self, abs_zero]; exact hcR0)
      (abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩)
    unfold labelInterp labelPeriod
    rw [hroadS]
    exact h
  -- 3 and 7. the meeting switches
  have b37 : |labelInterp hPF hp hMoment hμ I (transitionKey I o 1 i) (spareCopy I o) ω
        ((transitionMeeting I o 1 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i - 62)
          ω).1 : ℝ) -
      phasedInterpolatedGauge hPF hp hMoment hμ I (transitionKey I o 1 i) (i - 62) ω
        ((transitionMeeting I o 1 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i - 62)
          ω).2 : ℝ)| +
      |phasedInterpolatedGauge hPF hp hMoment hμ I (transitionKey I o 1 i) i ω
        ((transitionMeeting I o 1 i (baselineRoad I o ω) 0 i ω).2 : ℝ) -
      labelInterp hPF hp hMoment hμ I (transitionKey I o 1 i) (baselineCopy I o) ω
        ((transitionMeeting I o 1 i (baselineRoad I o ω) 0 i ω).1 : ℝ)| =
      spelledTransitionSwitch hPF hp hMoment hμ I o 1 i ω := by
    simp only [spelledTransitionSwitch, labelInterp, hk1, h10, ↓reduceIte,
      show i - 63 + 1 = i - 62 by ring, show i - 63 + 63 = i by ring]
  -- 4. the first wall
  have b4 : |P2.rawOccurrenceCost I.f.h (transitionEnvironment I o 1 i ω)
        (transitionWall I o 1 i (i - 62) ω)
        ((transitionMeeting I o 1 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i - 62)
          ω).2 : ℝ)
        (transitionCenter I o 1 i (i - 62) (transitionRow I 1 i (i - 62)) ω) -
      phasedInterpolatedGauge hPF hp hMoment hμ I (transitionKey I o 1 i) (i - 62) ω
        (transitionCenter I o 1 i (i - 62) (transitionRow I 1 i (i - 62)) ω) +
      phasedInterpolatedGauge hPF hp hMoment hμ I (transitionKey I o 1 i) (i - 62) ω
        ((transitionMeeting I o 1 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i - 62)
          ω).2 : ℝ)| ≤
      ∑ k ∈ Finset.Icc (-2 : ℤ) 3, |labelPeriod hPF hp hMoment hμ I (transitionKey I o 1 i)
        (Gauges.wallCopy I (transitionKey I o 1 i) (i - 62)) k ω| := by
    have hcl : (Links.wall I (transitionKey I o 1 i) (i - 62) ω).1.2
        (transitionCenter I o 1 i (i - 62) (transitionRow I 1 i (i - 62)) ω) =
        Recipes.Primary.slope I / 2 + 625 * Recipes.Primary.slope I / 64 -
          wallPhase I (transitionKey I o 1 i) (i - 62) ω := by
      rw [transitionCenter_clock I hI o 1 i (i - 62) _ ω, hrow]
      push_cast
      ring
    exact abs_corrected_short_le I.f.h (Gauges.environment I (transitionKey I o 1 i) ω)
      (Links.wall I (transitionKey I o 1 i) (i - 62) ω)
      (phasedMarkedGauge hPF hp hMoment hμ I (transitionKey I o 1 i) (i - 62) ω) _ _
      (by rw [hcl]; linarith) (by rw [hcl]; linarith) (by linarith) (by linarith)
  -- 5. the interior walls
  have b5 : |chainInterior hPF hp hMoment hμ I o 1 i ω -
        ∑ t : Fin 62, transitionLink hPF hp hMoment hμ I o 1 i (i - 62 + (t : ℕ)) ω| ≤
      ∑ t : Fin 61, ∑ k ∈ Finset.Icc (-2 : ℤ) 3, |labelPeriod hPF hp hMoment hμ I
        (transitionKey I o 1 i) (Gauges.wallCopy I (transitionKey I o 1 i) (i - 63 + 2 + (t : ℕ)))
          k ω| := by
    have he : chainInterior hPF hp hMoment hμ I o 1 i ω -
        ∑ t : Fin 62, transitionLink hPF hp hMoment hμ I o 1 i (i - 62 + (t : ℕ)) ω =
        ∑ t : Fin 61, Deterministic.Slots.correctedOccurrenceCost I.f.h
          (transitionEnvironment I o 1 i ω)
          (transitionWall I o 1 i (i - 63 + 2 + (t : ℕ)) ω)
          (phasedMarkedGauge hPF hp hMoment hμ I (transitionKey I o 1 i) (i - 63 + 2 + (t : ℕ)) ω)
          (transitionCenter I o 1 i (i - 63 + 2 + (t : ℕ)) (transitionRow I 1 i (i - 62 + (t : ℕ)))
            ω)
          (transitionCenter I o 1 i (i - 63 + 2 + (t : ℕ))
            (transitionRow I 1 i (i - 63 + 2 + (t : ℕ))) ω) := by
      unfold chainInterior
      rw [hk1, show i - 63 + 1 = i - 62 by ring]
      ring
    rw [he]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
    have ht := fin_cast_le t
    have hst : Recipes.Primary.slope I * ((t : ℕ) : ℝ) ≤ Recipes.Primary.slope I * 60 :=
      mul_le_mul_of_nonneg_left ht.2 hs0.le
    have hst0 : 0 ≤ Recipes.Primary.slope I * ((t : ℕ) : ℝ) := mul_nonneg hs0.le ht.1
    have hφ := wallPhase_mem I (transitionKey I o 1 i) (i - 63 + 2 + (t : ℕ)) ω
    have hcs : (Links.wall I (transitionKey I o 1 i) (i - 63 + 2 + (t : ℕ)) ω).1.2
        (transitionCenter I o 1 i (i - 63 + 2 + (t : ℕ)) (transitionRow I 1 i (i - 62 + (t : ℕ)))
          ω) =
        -(Recipes.Primary.slope I / 2) +
          10 * Recipes.Primary.slope I * (1 - (((t : ℕ) : ℝ) + 3 / 2) / 64) -
          wallPhase I (transitionKey I o 1 i) (i - 63 + 2 + (t : ℕ)) ω := by
      rw [transitionCenter_clock I hI o 1 i _ _ ω, hrow]
      push_cast
      ring
    have hce : (Links.wall I (transitionKey I o 1 i) (i - 63 + 2 + (t : ℕ)) ω).1.2
        (transitionCenter I o 1 i (i - 63 + 2 + (t : ℕ))
          (transitionRow I 1 i (i - 63 + 2 + (t : ℕ))) ω) =
        Recipes.Primary.slope I / 2 +
          10 * Recipes.Primary.slope I * (1 - (((t : ℕ) : ℝ) + 5 / 2) / 64) -
          wallPhase I (transitionKey I o 1 i) (i - 63 + 2 + (t : ℕ)) ω := by
      rw [transitionCenter_clock I hI o 1 i _ _ ω, hrow]
      push_cast
      ring
    exact abs_corrected_short_le I.f.h (Gauges.environment I (transitionKey I o 1 i) ω)
      (Links.wall I (transitionKey I o 1 i) (i - 63 + 2 + (t : ℕ)) ω)
      (phasedMarkedGauge hPF hp hMoment hμ I (transitionKey I o 1 i) (i - 63 + 2 + (t : ℕ)) ω)
      _ _ (by rw [hcs, hce]; linarith) (by rw [hcs, hce]; linarith) (by rw [hcs]; linarith)
      (by rw [hcs]; linarith)
  -- 6. the last wall
  have b6 : |P2.rawOccurrenceCost I.f.h (transitionEnvironment I o 1 i ω)
        (transitionWall I o 1 i i ω)
        (transitionCenter I o 1 i i (transitionRow I 1 i (i - 1)) ω)
        ((transitionMeeting I o 1 i (baselineRoad I o ω) 0 i ω).2 : ℝ) -
      phasedInterpolatedGauge hPF hp hMoment hμ I (transitionKey I o 1 i) i ω
        ((transitionMeeting I o 1 i (baselineRoad I o ω) 0 i ω).2 : ℝ) +
      phasedInterpolatedGauge hPF hp hMoment hμ I (transitionKey I o 1 i) i ω
        (transitionCenter I o 1 i i (transitionRow I 1 i (i - 1)) ω)| ≤
      ∑ k ∈ Finset.Icc (-2 : ℤ) 3, |labelPeriod hPF hp hMoment hμ I (transitionKey I o 1 i)
        (Gauges.wallCopy I (transitionKey I o 1 i) i) k ω| := by
    have hcl : (Links.wall I (transitionKey I o 1 i) i ω).1.2
        (transitionCenter I o 1 i i (transitionRow I 1 i (i - 1)) ω) =
        -(Recipes.Primary.slope I / 2) + 15 * Recipes.Primary.slope I / 64 -
          wallPhase I (transitionKey I o 1 i) i ω := by
      rw [transitionCenter_clock I hI o 1 i i _ ω, hrow]
      push_cast
      ring
    exact abs_corrected_short_le I.f.h (Gauges.environment I (transitionKey I o 1 i) ω)
      (Links.wall I (transitionKey I o 1 i) i ω)
      (phasedMarkedGauge hPF hp hMoment hμ I (transitionKey I o 1 i) i ω) _ _
      (by rw [hcl]; linarith) (by rw [hcl]; linarith) (by rw [hcl]; linarith)
      (by rw [hcl]; linarith)
  -- 2. the baseline window
  have b2 : |P2.rawOccurrenceCost I.f.h (transitionEnvironment I o 1 i ω) (baselineRoad I o ω)
        ((transitionMeeting I o 1 i (baselineRoad I o ω) 0 i ω).1 : ℝ)
        ((cutPair I o (i + 1) ω).1 : ℝ) -
      labelInterp hPF hp hMoment hμ I (transitionKey I o 1 i) (baselineCopy I o) ω
        ((cutPair I o (i + 1) ω).1 : ℝ) +
      labelInterp hPF hp hMoment hμ I (transitionKey I o 1 i) (baselineCopy I o) ω
        ((transitionMeeting I o 1 i (baselineRoad I o ω) 0 i ω).1 : ℝ)| ≤
      2 * ∑ k ∈ Finset.Icc (i - 1) (i + 1),
        |labelPeriod hPF hp hMoment hμ I (transitionKey I o 1 i) (baselineCopy I o) k ω| := by
    have hc := abs_le.mp (cut_baseline_clock I o (i + 1) ω hcut)
    push_cast at hc
    have h := abs_corrected_unit_le I.f.h (Gauges.environment I (transitionKey I o 1 i) ω)
      (baselineRoad I o ω)
      (fun k => phasedGauge hPF hp hMoment hμ I (transitionKey I o 1 i, baselineCopy I o, k, 0) ω)
      i hcR1 ((transitionMeeting I o 1 i (baselineRoad I o ω) 0 i ω).1 : ℝ)
      ((cutPair I o (i + 1) ω).1 : ℝ) c2.1 (abs_le.mpr ⟨by linarith, by linarith⟩)
    unfold labelInterp labelPeriod
    rw [hroadB]
    exact h
  -- 1. the seam at c_{i+1}
  have b1 : |labelInterp hPF hp hMoment hμ I (transitionKey I o 1 i) (baselineCopy I o) ω
        ((cutPair I o (i + 1) ω).1 : ℝ) - cutGauge hPF hp hMoment hμ I o (i + 1) ω| ≤
      |switchCost hPF hp hMoment hμ I o (i + 1) ω| +
        seamB hPF hp hMoment hμ I G (primaryKey o) o (i + 1) ω +
        seamB hPF hp hMoment hμ I G (transitionKey I o 1 i) o (i + 1) ω := by
    rw [abs_sub_comm]
    exact abs_baselineSeam_le hPF hp hMoment hμ I hI G (transitionKey I o 1 i) o (i + 1) ω
      hroadB hcut
  rw [hid]
  unfold outgoingEnvelope
  refine (abs_add9_le _ _ _ _ _ _ _ _ _).trans ?_
  linarith [b1, b2, b37, b4, b5, b6, b8, b9]

/-! ### Integration -/

theorem incomingEnvelope_bound (I : Run P p S)
    (G : WorldKey → RoadCopy I.periods I.plan.phaseSize → ℤ → I.Ω → ℝ) (o : Fin 2) (i : ℤ)
    {Cg Cs C11 C13 : ℝ}
    (hper : ∀ (w : WorldKey) (c : RoadCopy I.periods I.plan.phaseSize) (k : ℤ),
      Integrable (fun ω => |labelPeriod hPF hp hMoment hμ I w c k ω|) (I.Q F) ∧
      (∫ ω, |labelPeriod hPF hp hMoment hμ I w c k ω| ∂I.Q F) ≤ Cg * I.β)
    (hsw : ∀ j, Integrable (fun ω => |switchCost hPF hp hMoment hμ I o j ω|) (I.Q F) ∧
      (∫ ω, |switchCost hPF hp hMoment hμ I o j ω| ∂I.Q F) ≤ Cs * I.β)
    (hB : ∀ w : WorldKey, (w = primaryKey o ∨ ∃ side i, w = transitionKey I o side i) →
      ∀ k : ℤ, Integrable (seamB hPF hp hMoment hμ I G w o k) (I.Q F) ∧
        (∫ ω, seamB hPF hp hMoment hμ I G w o k ω ∂I.Q F) ≤ C11 * I.β)
    (hS : ∀ w : WorldKey, (w = spareComparisonKey o ∨ ∃ side i, w = transitionKey I o side i) →
      ∀ k : ℤ, Integrable (seamS hPF hp hMoment hμ I G w o k) (I.Q F) ∧
        (∫ ω, seamS hPF hp hMoment hμ I G w o k ω ∂I.Q F) ≤ C11 * I.β)
    (hT : ∀ side, Integrable (spelledTransitionSwitch hPF hp hMoment hμ I o side i) (I.Q F) ∧
      (∫ ω, spelledTransitionSwitch hPF hp hMoment hμ I o side i ω ∂I.Q F) ≤ C13 * I.β) :
    Integrable (incomingEnvelope hPF hp hMoment hμ I G o i) (I.Q F) ∧
      (∫ ω, incomingEnvelope hPF hp hMoment hμ I G o i ω ∂I.Q F) ≤
        (Cs + 4 * C11 + C13 + 390 * Cg) * I.β := by
  have p1 := L1_add (L1_add (hsw i) (hB (primaryKey o) (Or.inl rfl) i))
    (hB (transitionKey I o 0 i) (Or.inr ⟨0, i, rfl⟩) i)
  have p2 := L1_const_mul (by norm_num : (0 : ℝ) ≤ 2) (L1_sum (Finset.Icc (i - 1) (i + 1))
    (f := fun k ω => |labelPeriod hPF hp hMoment hμ I (transitionKey I o 0 i) (baselineCopy I o)
      k ω|) (fun k _ => hper (transitionKey I o 0 i) (baselineCopy I o) k))
  have p3 := hT 0
  have p4 := L1_sum (Finset.Icc (-2 : ℤ) 3)
    (f := fun k ω => |labelPeriod hPF hp hMoment hμ I (transitionKey I o 0 i)
      (Gauges.wallCopy I (transitionKey I o 0 i) (i + 1)) k ω|)
    (fun k _ => hper (transitionKey I o 0 i) (Gauges.wallCopy I (transitionKey I o 0 i) (i + 1)) k)
  have p5 := L1_sum (Finset.univ : Finset (Fin 61))
    (f := fun t ω => ∑ k ∈ Finset.Icc (-2 : ℤ) 3, |labelPeriod hPF hp hMoment hμ I
      (transitionKey I o 0 i) (Gauges.wallCopy I (transitionKey I o 0 i) (i + 2 + (t : ℕ))) k ω|)
    (fun t _ => L1_sum (Finset.Icc (-2 : ℤ) 3)
      (f := fun k ω => |labelPeriod hPF hp hMoment hμ I (transitionKey I o 0 i)
        (Gauges.wallCopy I (transitionKey I o 0 i) (i + 2 + (t : ℕ))) k ω|)
      (fun k _ => hper (transitionKey I o 0 i)
        (Gauges.wallCopy I (transitionKey I o 0 i) (i + 2 + (t : ℕ))) k))
  have p6 := L1_sum (Finset.Icc (-2 : ℤ) 3)
    (f := fun k ω => |labelPeriod hPF hp hMoment hμ I (transitionKey I o 0 i)
      (Gauges.wallCopy I (transitionKey I o 0 i) (i + 63)) k ω|)
    (fun k _ => hper (transitionKey I o 0 i)
      (Gauges.wallCopy I (transitionKey I o 0 i) (i + 63)) k)
  have p7 := L1_const_mul (by norm_num : (0 : ℝ) ≤ 2)
    (L1_sum (Finset.Icc (i + 63 - 1) (i + 63 + 1))
      (f := fun k ω => |labelPeriod hPF hp hMoment hμ I (transitionKey I o 0 i) (spareCopy I o)
        k ω|) (fun k _ => hper (transitionKey I o 0 i) (spareCopy I o) k))
  have p8 := L1_add (hS (transitionKey I o 0 i) (Or.inr ⟨0, i, rfl⟩) (i + 64))
    (hS (spareComparisonKey o) (Or.inl rfl) (i + 64))
  have htot := L1_add (L1_add (L1_add (L1_add (L1_add (L1_add (L1_add p1 p2) p3) p4) p5) p6)
    p7) p8
  simp only [card_Icc_three, card_Icc_six, Finset.card_univ, Fintype.card_fin] at htot
  refine ⟨htot.1, htot.2.trans (le_of_eq ?_)⟩
  push_cast
  ring

theorem outgoingEnvelope_bound (I : Run P p S)
    (G : WorldKey → RoadCopy I.periods I.plan.phaseSize → ℤ → I.Ω → ℝ) (o : Fin 2) (i : ℤ)
    {Cg Cs C11 C13 : ℝ}
    (hper : ∀ (w : WorldKey) (c : RoadCopy I.periods I.plan.phaseSize) (k : ℤ),
      Integrable (fun ω => |labelPeriod hPF hp hMoment hμ I w c k ω|) (I.Q F) ∧
      (∫ ω, |labelPeriod hPF hp hMoment hμ I w c k ω| ∂I.Q F) ≤ Cg * I.β)
    (hsw : ∀ j, Integrable (fun ω => |switchCost hPF hp hMoment hμ I o j ω|) (I.Q F) ∧
      (∫ ω, |switchCost hPF hp hMoment hμ I o j ω| ∂I.Q F) ≤ Cs * I.β)
    (hB : ∀ w : WorldKey, (w = primaryKey o ∨ ∃ side i, w = transitionKey I o side i) →
      ∀ k : ℤ, Integrable (seamB hPF hp hMoment hμ I G w o k) (I.Q F) ∧
        (∫ ω, seamB hPF hp hMoment hμ I G w o k ω ∂I.Q F) ≤ C11 * I.β)
    (hS : ∀ w : WorldKey, (w = spareComparisonKey o ∨ ∃ side i, w = transitionKey I o side i) →
      ∀ k : ℤ, Integrable (seamS hPF hp hMoment hμ I G w o k) (I.Q F) ∧
        (∫ ω, seamS hPF hp hMoment hμ I G w o k ω ∂I.Q F) ≤ C11 * I.β)
    (hT : ∀ side, Integrable (spelledTransitionSwitch hPF hp hMoment hμ I o side i) (I.Q F) ∧
      (∫ ω, spelledTransitionSwitch hPF hp hMoment hμ I o side i ω ∂I.Q F) ≤ C13 * I.β) :
    Integrable (outgoingEnvelope hPF hp hMoment hμ I G o i) (I.Q F) ∧
      (∫ ω, outgoingEnvelope hPF hp hMoment hμ I G o i ω ∂I.Q F) ≤
        (Cs + 4 * C11 + C13 + 390 * Cg) * I.β := by
  have p1 := L1_add (hS (transitionKey I o 1 i) (Or.inr ⟨1, i, rfl⟩) (i - 63))
    (hS (spareComparisonKey o) (Or.inl rfl) (i - 63))
  have p2 := L1_const_mul (by norm_num : (0 : ℝ) ≤ 2)
    (L1_sum (Finset.Icc (i - 63 - 1) (i - 63 + 1))
      (f := fun k ω => |labelPeriod hPF hp hMoment hμ I (transitionKey I o 1 i) (spareCopy I o)
        k ω|) (fun k _ => hper (transitionKey I o 1 i) (spareCopy I o) k))
  have p3 := hT 1
  have p4 := L1_sum (Finset.Icc (-2 : ℤ) 3)
    (f := fun k ω => |labelPeriod hPF hp hMoment hμ I (transitionKey I o 1 i)
      (Gauges.wallCopy I (transitionKey I o 1 i) (i - 62)) k ω|)
    (fun k _ => hper (transitionKey I o 1 i)
      (Gauges.wallCopy I (transitionKey I o 1 i) (i - 62)) k)
  have p5 := L1_sum (Finset.univ : Finset (Fin 61))
    (f := fun t ω => ∑ k ∈ Finset.Icc (-2 : ℤ) 3, |labelPeriod hPF hp hMoment hμ I
      (transitionKey I o 1 i) (Gauges.wallCopy I (transitionKey I o 1 i) (i - 63 + 2 + (t : ℕ)))
        k ω|)
    (fun t _ => L1_sum (Finset.Icc (-2 : ℤ) 3)
      (f := fun k ω => |labelPeriod hPF hp hMoment hμ I (transitionKey I o 1 i)
        (Gauges.wallCopy I (transitionKey I o 1 i) (i - 63 + 2 + (t : ℕ))) k ω|)
      (fun k _ => hper (transitionKey I o 1 i)
        (Gauges.wallCopy I (transitionKey I o 1 i) (i - 63 + 2 + (t : ℕ))) k))
  have p6 := L1_sum (Finset.Icc (-2 : ℤ) 3)
    (f := fun k ω => |labelPeriod hPF hp hMoment hμ I (transitionKey I o 1 i)
      (Gauges.wallCopy I (transitionKey I o 1 i) i) k ω|)
    (fun k _ => hper (transitionKey I o 1 i) (Gauges.wallCopy I (transitionKey I o 1 i) i) k)
  have p7 := L1_const_mul (by norm_num : (0 : ℝ) ≤ 2) (L1_sum (Finset.Icc (i - 1) (i + 1))
    (f := fun k ω => |labelPeriod hPF hp hMoment hμ I (transitionKey I o 1 i) (baselineCopy I o)
      k ω|) (fun k _ => hper (transitionKey I o 1 i) (baselineCopy I o) k))
  have p8 := L1_add (L1_add (hsw (i + 1)) (hB (primaryKey o) (Or.inl rfl) (i + 1)))
    (hB (transitionKey I o 1 i) (Or.inr ⟨1, i, rfl⟩) (i + 1))
  have htot := L1_add (L1_add (L1_add (L1_add (L1_add (L1_add (L1_add p1 p2) p3) p4) p5) p6)
    p7) p8
  simp only [card_Icc_three, card_Icc_six, Finset.card_univ, Fintype.card_fin] at htot
  refine ⟨htot.1, htot.2.trans (le_of_eq ?_)⟩
  push_cast
  ring

/-- **The transition remainder at one run**, from the `L¹` inputs at this run. -/
theorem transitionRest_bound_run (I : Run P p S) (hI : Closure.Improvement.Side I)
    (G : WorldKey → RoadCopy I.periods I.plan.phaseSize → ℤ → I.Ω → ℝ) (o side : Fin 2) (i : ℤ)
    {Cg Cs C11 C13 : ℝ}
    (hper : ∀ (w : WorldKey) (c : RoadCopy I.periods I.plan.phaseSize) (k : ℤ),
      Integrable (fun ω => |labelPeriod hPF hp hMoment hμ I w c k ω|) (I.Q F) ∧
      (∫ ω, |labelPeriod hPF hp hMoment hμ I w c k ω| ∂I.Q F) ≤ Cg * I.β)
    (hsw : ∀ j, Integrable (fun ω => |switchCost hPF hp hMoment hμ I o j ω|) (I.Q F) ∧
      (∫ ω, |switchCost hPF hp hMoment hμ I o j ω| ∂I.Q F) ≤ Cs * I.β)
    (hB : ∀ w : WorldKey, (w = primaryKey o ∨ ∃ side i, w = transitionKey I o side i) →
      ∀ k : ℤ, Integrable (seamB hPF hp hMoment hμ I G w o k) (I.Q F) ∧
        (∫ ω, seamB hPF hp hMoment hμ I G w o k ω ∂I.Q F) ≤ C11 * I.β)
    (hS : ∀ w : WorldKey, (w = spareComparisonKey o ∨ ∃ side i, w = transitionKey I o side i) →
      ∀ k : ℤ, Integrable (seamS hPF hp hMoment hμ I G w o k) (I.Q F) ∧
        (∫ ω, seamS hPF hp hMoment hμ I G w o k ω ∂I.Q F) ≤ C11 * I.β)
    (hT : ∀ side, Integrable (spelledTransitionSwitch hPF hp hMoment hμ I o side i) (I.Q F) ∧
      (∫ ω, spelledTransitionSwitch hPF hp hMoment hμ I o side i ω ∂I.Q F) ≤ C13 * I.β) :
    Integrable (transitionRest hPF hp hMoment hμ I o side i) (I.Q F) ∧
      (∫ ω, |transitionRest hPF hp hMoment hμ I o side i ω| ∂I.Q F) ≤
        (Cs + 4 * C11 + C13 + 390 * Cg) * I.β := by
  have hmeas : Measurable (transitionRest hPF hp hMoment hμ I o side i) :=
    ((measurable_transition hPF hp hMoment hμ I o side i).mul_const _).sub
      (Finset.measurable_sum _ fun _ _ => measurable_transitionLink hPF hp hMoment hμ I o side i _)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have key : ∀ side : Fin 2, ∃ E : I.Ω → ℝ, (Integrable E (I.Q F) ∧
      (∫ ω, E ω ∂I.Q F) ≤ (Cs + 4 * C11 + C13 + 390 * Cg) * I.β) ∧
      ∀ᵐ ω ∂I.Q F, |transitionRest hPF hp hMoment hμ I o side i ω| ≤ E ω := by
    rw [Fin.forall_fin_two]
    constructor
    · refine ⟨incomingEnvelope hPF hp hMoment hμ I G o i,
        incomingEnvelope_bound hPF hp hMoment hμ I G o i hper hsw hB hS hT, ?_⟩
      have hk0 : transitionStart 0 i = i := by simp only [transitionStart, ↓reduceIte]
      filter_upwards [ae_cutHit I hPF hI o, ae_transitionHit I hPF hI o] with ω hc ht
      have h1 := (ht 0 i).1
      have h2 := (ht 0 i).2
      simp only [hk0, ↓reduceIte] at h1 h2
      exact abs_transitionRest_incoming_le hPF hp hMoment hμ I hI G o i ω (hc i) h1 h2
    · refine ⟨outgoingEnvelope hPF hp hMoment hμ I G o i,
        outgoingEnvelope_bound hPF hp hMoment hμ I G o i hper hsw hB hS hT, ?_⟩
      have hk1 : transitionStart 1 i = i - 63 := by
        simp only [transitionStart, h10, ↓reduceIte]
      filter_upwards [ae_cutHit I hPF hI o, ae_transitionHit I hPF hI o] with ω hc ht
      have h1 := (ht 1 i).1
      have h2 := (ht 1 i).2
      simp only [hk1, h10, ↓reduceIte, show i - 63 + 1 = i - 62 by ring,
        show i - 63 + 63 = i by ring] at h1 h2
      exact abs_transitionRest_outgoing_le hPF hp hMoment hμ I hI G o i ω (hc (i + 1)) h1 h2
  obtain ⟨E, hE, hbound⟩ := key side
  have hint : Integrable (transitionRest hPF hp hMoment hμ I o side i) (I.Q F) :=
    hE.1.mono' hmeas.aestronglyMeasurable (hbound.mono fun ω h => by rwa [Real.norm_eq_abs])
  refine ⟨hint, ?_⟩
  calc (∫ ω, |transitionRest hPF hp hMoment hμ I o side i ω| ∂I.Q F)
      ≤ ∫ ω, E ω ∂I.Q F := integral_mono_ae hint.abs hE.1 hbound
    _ ≤ _ := hE.2

/-- **The transition remainder bound.** The transition remainder has `L¹` norm at most
`(Cs + 4 C11 + C13 + 390 Cg) β`. The common-input gauge's marked values enter only through the
common gauge window bound (as `G`). -/
theorem transitionRest_bound_of
    (G : ∀ {S : Schedule μ} (I : Run P p S), WorldKey → RoadCopy I.periods I.plan.phaseSize →
      ℤ → I.Ω → ℝ)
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
        (∫ ω, |switchCost hPF hp hMoment hμ I o i ω| ∂I.Q F) ≤ Cs.at I * I.β)
    (hI11 : ∃ C : StructuralConstant μ, ∀ (S : Schedule μ) (I : Run P p S),
      Closure.Improvement.Side I → ∀ (o : Fin 2) (k : ℤ),
        (∀ w : WorldKey, (w = primaryKey o ∨ ∃ side i, w = transitionKey I o side i) →
          Integrable (fun ω => occSup (baselineRoad I o ω)
            (fun u => labelInterp hPF hp hMoment hμ I w (baselineCopy I o) ω u -
              commonInterp I (G I) (baselineKey o) (baselineCopy I o) ω u)
            (k : ℝ) 2) (I.Q F) ∧
          (∫ ω, occSup (baselineRoad I o ω)
            (fun u => labelInterp hPF hp hMoment hμ I w (baselineCopy I o) ω u -
              commonInterp I (G I) (baselineKey o) (baselineCopy I o) ω u)
            (k : ℝ) 2 ∂I.Q F) ≤ C.at I * I.β) ∧
        (∀ w : WorldKey, (w = spareComparisonKey o ∨ ∃ side i, w = transitionKey I o side i) →
          Integrable (fun ω => occSup (spareRoad I o ω)
            (fun u => labelInterp hPF hp hMoment hμ I w (spareCopy I o) ω u -
              commonInterp I (G I) (spareKey o) (spareCopy I o) ω u)
            (k : ℝ) 2) (I.Q F) ∧
          (∫ ω, occSup (spareRoad I o ω)
            (fun u => labelInterp hPF hp hMoment hμ I w (spareCopy I o) ω u -
              commonInterp I (G I) (spareKey o) (spareCopy I o) ω u)
            (k : ℝ) 2 ∂I.Q F) ≤ C.at I * I.β))
    (hI13 : ∃ C : StructuralConstant μ, ∀ (S : Schedule μ) (I : Run P p S),
      Closure.Improvement.Side I → ∀ (o side : Fin 2) (i : ℤ),
        Integrable (spelledTransitionSwitch hPF hp hMoment hμ I o side i) (I.Q F) ∧
        (∫ ω, spelledTransitionSwitch hPF hp hMoment hμ I o side i ω ∂I.Q F) ≤ C.at I * I.β) :
    ∃ CR : StructuralConstant μ, ∀ (S : Schedule μ) (I : Run P p S),
      Closure.Improvement.Side I → ∀ (o side : Fin 2) (i : ℤ),
        Integrable (transitionRest hPF hp hMoment hμ I o side i) (I.Q F) ∧
        (∫ ω, |transitionRest hPF hp hMoment hμ I o side i ω| ∂I.Q F) ≤ CR.at I * I.β := by
  obtain ⟨Cg, hCg⟩ := hI2
  obtain ⟨Cs, hCs⟩ := hI4
  obtain ⟨C11, hC11⟩ := hI11
  obtain ⟨C13, hC13⟩ := hI13
  refine ⟨fun f H Cnet => Cs f H Cnet + 4 * C11 f H Cnet + C13 f H Cnet + 390 * Cg f H Cnet,
    fun S I hI o side i => ?_⟩
  have h := transitionRest_bound_run hPF hp hMoment hμ I hI (G I) o side i
    (fun w c k => ⟨(hCg S I hI w c k).1.abs, (hCg S I hI w c k).2⟩)
    (fun j => ⟨(hCs S I hI o j).1.abs, (hCs S I hI o j).2⟩)
    (fun w hw k => (hC11 S I hI o k).1 w hw)
    (fun w hw k => (hC11 S I hI o k).2 w hw)
    (fun side' => hC13 S I hI o side' i)
  exact ⟨h.1, h.2.trans_eq (by simp only [StructuralConstant.at])⟩

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary
