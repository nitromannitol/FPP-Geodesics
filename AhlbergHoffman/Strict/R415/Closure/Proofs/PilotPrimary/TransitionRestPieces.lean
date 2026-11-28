/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.TransitionSwitches
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.Baseline
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.Objective

/-! # The transition remainder, pieces: seams, corrected road windows and clocks in the transition worlds

The seam estimate is taken at a random primary intersection, uniformly over the occurrence window.

* `occSup`, `labelInterp`, `commonInterp` are `occurrenceSup`, `labelInterpolated` and
  `commonInterpolated` of `Closure/Improvement/Transitions.lean`, the common-input interpolation
  taken with arbitrary marked values `G` (`commonGauge` there). The seam variables `seamB`, `seamS`
  are the suprema of the common gauge window bound.
* An interpolated gauge is bounded on every clock window (`interpolatedGauge_bounded`), so the
  supremum of the common gauge window bound dominates the value at every occurrence of its window
  (`le_occSup`).
* The baseline seam at an actual cut (`abs_baselineSeam_le`) is the switch `switchCost` plus two
  such suprema; the spare seam at a marked spare cut (`abs_spareSeam_le`) is two such suprema.
* A corrected road window from clock `t ± 8r` to `t + 1 ± 8r` is at most twice its corrected
  periods `t − 1, t, t + 1` (`abs_corrected_unit_le`); a forward wall movement of clock length
  at most `1` starting in `[−2, 3)` is at most the corrected periods `−2, …, 3`
  (`abs_corrected_short_le`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary

open Integrator Recipes Closure.Improvement Deterministic.Slots

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Suprema over clock windows -/

/-- `occurrenceSup` of `Closure/Improvement/Transitions.lean`: the supremum of `|f|` over the
occurrences of `R` whose clock is within `L` of `t₀`. -/
def occSup (R : ParametrizedWalk) (f : ℝ → ℝ) (t₀ L : ℝ) : ℝ :=
  sSup ((fun u => |f u|) '' {u | |R.1.2 u - t₀| ≤ L})

theorem le_occSup {R : ParametrizedWalk} {f : ℝ → ℝ} {t₀ L M : ℝ}
    (hM : ∀ u, |R.1.2 u - t₀| ≤ L → |f u| ≤ M) {u₀ : ℝ} (hu₀ : |R.1.2 u₀ - t₀| ≤ L) :
    |f u₀| ≤ occSup R f t₀ L := by
  unfold occSup
  apply le_csSup
  · refine ⟨M, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hM u hu
  · exact ⟨u₀, hu₀, rfl⟩

/-- An interpolated gauge is bounded on every clock window. -/
theorem interpolatedGauge_bounded (h : Plane →L[ℝ] ℝ) (e : Config) (R : ParametrizedWalk)
    (g : ℤ → ℝ) (t₀ L : ℝ) :
    ∃ M, ∀ u, |R.1.2 u - t₀| ≤ L → |P2.interpolatedGauge h e R g u| ≤ M := by
  obtain ⟨u₁, hu₁⟩ := P1.upperLevel_bddBelow R (t₀ - L)
  obtain ⟨u₂, hu₂⟩ := P1.lowerLevel_bddAbove R (t₀ + L)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := u₁) (b := u₂)).exists_bound_of_continuousOn
    (Recipes.Integrator.LinkCoding.continuous_signedOccurrencePrimitive h e R).continuousOn
  set K := Finset.Icc ⌊t₀ - L⌋ ⌊t₀ + L⌋ with hK
  refine ⟨∑ k ∈ K, |g k| + B +
    ∑ k ∈ K, |P2.signedOccurrencePrimitive h e R (cutParameter R k)| +
    ∑ k ∈ K, |P2.correctedPeriod h e R g k|, ?_⟩
  intro u hu
  have hu' := abs_le.mp hu
  have hk : ⌊R.1.2 u⌋ ∈ K := Finset.mem_Icc.mpr
    ⟨Int.floor_mono (by linarith), Int.floor_mono (by linarith)⟩
  have hBu : ‖P2.signedOccurrencePrimitive h e R u‖ ≤ B :=
    hB u ⟨hu₁ (show t₀ - L ≤ R.1.2 u by linarith), hu₂ (show R.1.2 u ≤ t₀ + L by linarith)⟩
  rw [Real.norm_eq_abs] at hBu
  have h1 : |g ⌊R.1.2 u⌋| ≤ ∑ k ∈ K, |g k| :=
    Finset.single_le_sum (f := fun k => |g k|) (fun _ _ => abs_nonneg _) hk
  have h2 : |P2.signedOccurrencePrimitive h e R (cutParameter R ⌊R.1.2 u⌋)| ≤
      ∑ k ∈ K, |P2.signedOccurrencePrimitive h e R (cutParameter R k)| :=
    Finset.single_le_sum
      (f := fun k : ℤ => |P2.signedOccurrencePrimitive h e R (cutParameter R (k : ℝ))|)
      (fun _ _ => abs_nonneg _) hk
  have h3 : |P2.correctedPeriod h e R g ⌊R.1.2 u⌋| ≤ ∑ k ∈ K, |P2.correctedPeriod h e R g k| :=
    Finset.single_le_sum (f := fun k => |P2.correctedPeriod h e R g k|)
      (fun _ _ => abs_nonneg _) hk
  have h4 := abs_fract_mul_le (R.1.2 u) (P2.correctedPeriod h e R g ⌊R.1.2 u⌋)
  unfold P2.interpolatedGauge P2.gaugeInPeriod P2.rawOccurrenceCost
  have key : ∀ a b c d : ℝ, |a + (b - c) - d| ≤ |a| + |b| + |c| + |d| := by
    intro a b c d
    rw [abs_le]
    constructor <;> linarith [le_abs_self a, neg_abs_le a, le_abs_self b, neg_abs_le b,
      le_abs_self c, neg_abs_le c, le_abs_self d, neg_abs_le d]
  refine (key _ _ _ _).trans ?_
  linarith

/-- The interpolated gauge at a marked cut is the marked value. -/
theorem interpolatedGauge_cutParameter (h : Plane →L[ℝ] ℝ) (e : Config) (R : ParametrizedWalk)
    (g : ℤ → ℝ) (k : ℤ) : P2.interpolatedGauge h e R g (cutParameter R (k : ℝ)) = g k := by
  unfold P2.interpolatedGauge P2.gaugeInPeriod P2.rawOccurrenceCost
  rw [P1.clock_cutParameter, Int.floor_intCast]
  ring

/-! ### Corrected road windows -/

theorem pair_le_window (C : ℤ → ℝ) {a b k : ℤ} (hk : a ≤ k) (hk' : k + 1 ≤ b) :
    |C k| + |C (k + 1)| ≤ ∑ j ∈ Finset.Icc a b, |C j| := by
  have hpair : ({k, k + 1} : Finset ℤ) ⊆ Finset.Icc a b := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_Icc]
    rcases hx with rfl | rfl <;> constructor <;> omega
  have hne : k ≠ k + 1 := by omega
  calc
    _ = ∑ x ∈ ({k, k + 1} : Finset ℤ), |C x| := by rw [Finset.sum_pair hne]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hpair (fun _ _ _ => abs_nonneg _)

/-- A forward road window from clock `t ± ε` to clock `t + 1 ± ε` is at most twice its three
corrected periods `t − 1, t, t + 1` (found:eq-short, split at clock `t + 1/2`). -/
theorem abs_corrected_unit_le (h : Plane →L[ℝ] ℝ) (e : Config) (R : ParametrizedWalk)
    (g : ℤ → ℝ) (t : ℤ) {ε : ℝ} (hε1 : ε ≤ 1 / 100) (u v : ℝ)
    (hu : |R.1.2 u - t| ≤ ε) (hv : |R.1.2 v - (t + 1)| ≤ ε) :
    |correctedOccurrenceCost h e R g u v| ≤
      2 * ∑ k ∈ Finset.Icc (t - 1) (t + 1), |P2.correctedPeriod h e R g k| := by
  have hu' := abs_le.mp hu
  have hv' := abs_le.mp hv
  set m := cutParameter R ((t : ℝ) + 1 / 2)
  have hm : R.1.2 m = (t : ℝ) + 1 / 2 := P1.clock_cutParameter R _
  have hsplit := (correctedOccurrenceCost_add h e R g u m v).symm
  have hfl1 : ⌊R.1.2 u⌋ = t - 1 ∨ ⌊R.1.2 u⌋ = t := floor_mem_two (by linarith) (by linarith)
  have hfl2 : ⌊R.1.2 m⌋ = t := by
    rw [hm, Int.floor_eq_iff]
    constructor <;> linarith
  have hS0 : 0 ≤ ∑ k ∈ Finset.Icc (t - 1) (t + 1), |P2.correctedPeriod h e R g k| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hA := Recipes.Primary.abs_correctedOccurrenceCost_le h e R g u m (1 / 2 + ε)
    (∑ k ∈ Finset.Icc (t - 1) (t + 1), |P2.correctedPeriod h e R g k|)
    (by rw [hm]; linarith) (by rw [hm]; linarith) (by linarith)
    (pair_le_window (fun k => P2.correctedPeriod h e R g k)
      (by rcases hfl1 with h | h <;> omega)
      (by rcases hfl1 with h | h <;> omega))
  have hB := Recipes.Primary.abs_correctedOccurrenceCost_le h e R g m v (1 / 2 + ε)
    (∑ k ∈ Finset.Icc (t - 1) (t + 1), |P2.correctedPeriod h e R g k|)
    (by rw [hm]; linarith) (by rw [hm]; linarith) (by linarith)
    (pair_le_window (fun k => P2.correctedPeriod h e R g k) (by omega) (by omega))
  rw [hsplit]
  calc
    _ ≤ |correctedOccurrenceCost h e R g u m| + |correctedOccurrenceCost h e R g m v| :=
      abs_add_le _ _
    _ ≤ _ := by nlinarith

/-- A forward window of clock length at most `1` starting in `[−2, 3)` is at most the corrected
periods `−2, …, 3`. -/
theorem abs_corrected_short_le (h : Plane →L[ℝ] ℝ) (e : Config) (R : ParametrizedWalk)
    (g : ℤ → ℝ) (u v : ℝ) (huv : R.1.2 u ≤ R.1.2 v) (hlen : R.1.2 v - R.1.2 u ≤ 1)
    (h1 : -2 ≤ R.1.2 u) (h2 : R.1.2 u < 3) :
    |correctedOccurrenceCost h e R g u v| ≤
      ∑ k ∈ Finset.Icc (-2 : ℤ) 3, |P2.correctedPeriod h e R g k| := by
  have hk1 : -2 ≤ ⌊R.1.2 u⌋ := Int.le_floor.mpr (by push_cast; linarith)
  have hk2 : ⌊R.1.2 u⌋ < 3 := Int.floor_lt.mpr (by push_cast; linarith)
  have hA := Recipes.Primary.abs_correctedOccurrenceCost_le h e R g u v 1
    (∑ k ∈ Finset.Icc (-2 : ℤ) 3, |P2.correctedPeriod h e R g k|) huv hlen le_rfl
    (pair_le_window (fun k => P2.correctedPeriod h e R g k) (by omega) (by omega))
  linarith

/-! ### Clocks of the transition meetings and centers -/

/-- The phase fraction `φ_j/m` of wall `j` of world `w`. -/
def wallPhase (I : Run P p S) (w : WorldKey) (j : ℤ) (ω : I.Ω) : ℝ :=
  ((Gauges.phase I (Gauges.wallCopy I w j) ω : ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ)

theorem wallPhase_mem (I : Run P p S) (w : WorldKey) (j : ℤ) (ω : I.Ω) :
    0 ≤ wallPhase I w j ω ∧ wallPhase I w j ω < 1 :=
  phase_div_mem I (Gauges.wallCopy I w j) ω

theorem transitionWallHeight (I : Run P p S) (hI : Closure.Improvement.Side I) (o side : Fin 2)
    (i j : ℤ) (ω : I.Ω) :
    wallHeight I (transitionKey I o side i) j ω =
      (j : ℝ) * Recipes.Primary.slope I + wallPhase I (transitionKey I o side i) j ω -
        (i : ℝ) * Recipes.Primary.slope I :=
  wallHeight_eq I (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o i j
    (Recipes.Primary.phaseExact_of_dvd I hI.phase_divisor o) ω

/-- The clocks of a transition meeting: road clock within `8r` of `j`, wall clock within
`(1+s)8r` of `lift − φ_j/m`; and the meeting is a common vertex. -/
theorem transitionMeet_clocks (I : Run P p S) (hI : Closure.Improvement.Side I) (o side : Fin 2)
    (i j : ℤ) (lift : ℝ) (R : ParametrizedWalk) (ω : I.Ω)
    (hmeet : ∃ a b, P1.windowMeeting ((j : ℝ) - Recipes.Primary.cutRadius I)
      ((j : ℝ) + Recipes.Primary.cutRadius I)
      ((((j - i : ℤ) : ℝ) * Recipes.Primary.slope I + lift) -
        wallHeight I (transitionKey I o side i) j ω - Recipes.Primary.heightRadius I)
      ((((j - i : ℤ) : ℝ) * Recipes.Primary.slope I + lift) -
        wallHeight I (transitionKey I o side i) j ω + Recipes.Primary.heightRadius I)
      (R, Links.wall I (transitionKey I o side i) j ω) a b) :
    |R.1.2 ((transitionMeeting I o side i R lift j ω).1 : ℝ) - j| ≤
        Recipes.Primary.cutRadius I ∧
      |(Links.wall I (transitionKey I o side i) j ω).1.2
          ((transitionMeeting I o side i R lift j ω).2 : ℝ) -
        (lift - wallPhase I (transitionKey I o side i) j ω)| ≤
        Recipes.Primary.heightRadius I := by
  have hm := Recipes.Primary.meetPair_spec hmeet
  have hr1 : (j : ℝ) - Recipes.Primary.cutRadius I ≤
      R.1.2 ((transitionMeeting I o side i R lift j ω).1 : ℝ) := hm.1
  have hr2 : R.1.2 ((transitionMeeting I o side i R lift j ω).1 : ℝ) ≤
      (j : ℝ) + Recipes.Primary.cutRadius I := hm.2.1
  have hw1 : (((j - i : ℤ) : ℝ) * Recipes.Primary.slope I + lift) -
      wallHeight I (transitionKey I o side i) j ω - Recipes.Primary.heightRadius I ≤
      (Links.wall I (transitionKey I o side i) j ω).1.2
        ((transitionMeeting I o side i R lift j ω).2 : ℝ) := hm.2.2.1
  have hw2 : (Links.wall I (transitionKey I o side i) j ω).1.2
      ((transitionMeeting I o side i R lift j ω).2 : ℝ) ≤
      (((j - i : ℤ) : ℝ) * Recipes.Primary.slope I + lift) -
        wallHeight I (transitionKey I o side i) j ω + Recipes.Primary.heightRadius I :=
    hm.2.2.2.1
  rw [transitionWallHeight I hI o side i j ω] at hw1 hw2
  push_cast at hw1 hw2
  constructor
  · rw [abs_le]
    constructor <;> linarith
  · rw [abs_le]
    constructor <;> linarith

/-- The clock of a transition center: the row minus the wall's height. -/
theorem transitionCenter_clock (I : Run P p S) (hI : Closure.Improvement.Side I) (o side : Fin 2)
    (i j : ℤ) (y : ℝ) (ω : I.Ω) :
    (Links.wall I (transitionKey I o side i) j ω).1.2 (transitionCenter I o side i j y ω) =
      y - ((j : ℝ) * Recipes.Primary.slope I + wallPhase I (transitionKey I o side i) j ω -
        (i : ℝ) * Recipes.Primary.slope I) := by
  rw [← transitionWallHeight I hI o side i j ω]
  exact P1.clock_cutParameter _ _

theorem heightRadius_le_slope (I : Run P p S) :
    0 ≤ Recipes.Primary.heightRadius I ∧
      Recipes.Primary.heightRadius I ≤ Recipes.Primary.slope I / 100 := by
  have hs0 := slope_pos I
  have hs1 := slope_lt I
  have hsl : Recipes.Primary.slope I = (I.plan.g.s : ℝ) := rfl
  have hhR : Recipes.Primary.heightRadius I =
      (1 + (I.plan.g.s : ℝ)) * (8 * ((I.plan.g.s : ℝ) / 1000)) := rfl
  rw [hhR, hsl]
  constructor
  · positivity
  · nlinarith

/-! ### Seams -/

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- `labelInterpolated` of `Closure/Improvement/Transitions.lean`: the interpolated label gauge
of copy `c` in the comparison world `w`. -/
def labelInterp (I : Run P p S) (w : WorldKey) (c : RoadCopy I.periods I.plan.phaseSize)
    (ω : I.Ω) (u : ℝ) : ℝ :=
  P2.interpolatedGauge I.f.h (Gauges.environment I w ω) (Gauges.road I w c ω)
    (fun k => phasedGauge hPF hp hMoment hμ I (w, c, k, 0) ω) u

/-- `commonInterpolated` of `Closure/Improvement/Transitions.lean`, with marked values `G`
(`commonGauge` there). -/
def commonInterp (I : Run P p S) (G : WorldKey → RoadCopy I.periods I.plan.phaseSize → ℤ →
    I.Ω → ℝ) (w₀ : WorldKey) (c : RoadCopy I.periods I.plan.phaseSize) (ω : I.Ω) (u : ℝ) : ℝ :=
  P2.interpolatedGauge I.f.h (Gauges.environment I w₀ ω) (Gauges.road I w₀ c ω)
    (fun n => G w₀ c n ω) u

/-- The supremum of the common gauge window bound for the primary baseline in world `w` at marked cut `k`. -/
def seamB (I : Run P p S) (G : WorldKey → RoadCopy I.periods I.plan.phaseSize → ℤ → I.Ω → ℝ)
    (w : WorldKey) (o : Fin 2) (k : ℤ) (ω : I.Ω) : ℝ :=
  occSup (baselineRoad I o ω)
    (fun u => labelInterp hPF hp hMoment hμ I w (baselineCopy I o) ω u -
      commonInterp I G (baselineKey o) (baselineCopy I o) ω u) (k : ℝ) 2

/-- The supremum of the common gauge window bound for the spare baseline in world `w` at marked cut `k`. -/
def seamS (I : Run P p S) (G : WorldKey → RoadCopy I.periods I.plan.phaseSize → ℤ → I.Ω → ℝ)
    (w : WorldKey) (o : Fin 2) (k : ℤ) (ω : I.Ω) : ℝ :=
  occSup (spareRoad I o ω)
    (fun u => labelInterp hPF hp hMoment hμ I w (spareCopy I o) ω u -
      commonInterp I G (spareKey o) (spareCopy I o) ω u) (k : ℝ) 2

/-- The value of the seam difference at an occurrence of the window is at most the supremum. -/
theorem le_seamB (I : Run P p S)
    (G : WorldKey → RoadCopy I.periods I.plan.phaseSize → ℤ → I.Ω → ℝ) (w : WorldKey)
    (o : Fin 2) (k : ℤ) (ω : I.Ω)
    (hroad : Gauges.road I w (baselineCopy I o) ω = baselineRoad I o ω) (u₀ : ℝ)
    (hu₀ : |(baselineRoad I o ω).1.2 u₀ - (k : ℝ)| ≤ 2) :
    |labelInterp hPF hp hMoment hμ I w (baselineCopy I o) ω u₀ -
        commonInterp I G (baselineKey o) (baselineCopy I o) ω u₀| ≤
      seamB hPF hp hMoment hμ I G w o k ω := by
  obtain ⟨M₁, hM₁⟩ := interpolatedGauge_bounded I.f.h (Gauges.environment I w ω)
    (baselineRoad I o ω) (fun n => phasedGauge hPF hp hMoment hμ I (w, baselineCopy I o, n, 0) ω)
    (k : ℝ) 2
  obtain ⟨M₂, hM₂⟩ := interpolatedGauge_bounded I.f.h (Gauges.environment I (baselineKey o) ω)
    (baselineRoad I o ω) (fun n => G (baselineKey o) (baselineCopy I o) n ω) (k : ℝ) 2
  have hM : ∀ u, |(baselineRoad I o ω).1.2 u - (k : ℝ)| ≤ 2 →
      |labelInterp hPF hp hMoment hμ I w (baselineCopy I o) ω u -
        commonInterp I G (baselineKey o) (baselineCopy I o) ω u| ≤ M₁ + M₂ := by
    intro u hu
    have h1 := hM₁ u hu
    have h2 := hM₂ u hu
    unfold labelInterp
    rw [hroad]
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  exact le_occSup hM hu₀

theorem le_seamS (I : Run P p S)
    (G : WorldKey → RoadCopy I.periods I.plan.phaseSize → ℤ → I.Ω → ℝ) (w : WorldKey)
    (o : Fin 2) (k : ℤ) (ω : I.Ω)
    (hroad : Gauges.road I w (spareCopy I o) ω = spareRoad I o ω) (u₀ : ℝ)
    (hu₀ : |(spareRoad I o ω).1.2 u₀ - (k : ℝ)| ≤ 2) :
    |labelInterp hPF hp hMoment hμ I w (spareCopy I o) ω u₀ -
        commonInterp I G (spareKey o) (spareCopy I o) ω u₀| ≤
      seamS hPF hp hMoment hμ I G w o k ω := by
  obtain ⟨M₁, hM₁⟩ := interpolatedGauge_bounded I.f.h (Gauges.environment I w ω)
    (spareRoad I o ω) (fun n => phasedGauge hPF hp hMoment hμ I (w, spareCopy I o, n, 0) ω)
    (k : ℝ) 2
  obtain ⟨M₂, hM₂⟩ := interpolatedGauge_bounded I.f.h (Gauges.environment I (spareKey o) ω)
    (spareRoad I o ω) (fun n => G (spareKey o) (spareCopy I o) n ω) (k : ℝ) 2
  have hM : ∀ u, |(spareRoad I o ω).1.2 u - (k : ℝ)| ≤ 2 →
      |labelInterp hPF hp hMoment hμ I w (spareCopy I o) ω u -
        commonInterp I G (spareKey o) (spareCopy I o) ω u| ≤ M₁ + M₂ := by
    intro u hu
    have h1 := hM₁ u hu
    have h2 := hM₂ u hu
    unfold labelInterp
    rw [hroad]
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  exact le_occSup hM hu₀

/-- The baseline seam at an actual cut `c_j`: `g_j` against the baseline's label gauge in a world
`w` where the baseline is its own label road, through the common-input gauge. -/
theorem abs_baselineSeam_le (I : Run P p S) (hI : Closure.Improvement.Side I)
    (G : WorldKey → RoadCopy I.periods I.plan.phaseSize → ℤ → I.Ω → ℝ) (w : WorldKey)
    (o : Fin 2) (j : ℤ) (ω : I.Ω)
    (hroad : Gauges.road I w (baselineCopy I o) ω = baselineRoad I o ω) (hcut : CutHit I o j ω) :
    |cutGauge hPF hp hMoment hμ I o j ω -
        labelInterp hPF hp hMoment hμ I w (baselineCopy I o) ω ((cutPair I o j ω).1 : ℝ)| ≤
      |switchCost hPF hp hMoment hμ I o j ω| + seamB hPF hp hMoment hμ I G (primaryKey o) o j ω +
        seamB hPF hp hMoment hμ I G w o j ω := by
  have hroadp := (road_reuse I hI o ω).1
  have hc : |(baselineRoad I o ω).1.2 ((cutPair I o j ω).1 : ℝ) - (j : ℝ)| ≤ 2 :=
    (cut_baseline_clock I o j ω hcut).trans (by linarith [cutRadius_le I])
  have hp' := le_seamB hPF hp hMoment hμ I G (primaryKey o) o j ω hroadp _ hc
  have hw' := le_seamB hPF hp hMoment hμ I G w o j ω hroad _ hc
  have hsw : switchCost hPF hp hMoment hμ I o j ω =
      labelInterp hPF hp hMoment hμ I (primaryKey o) (baselineCopy I o) ω
        ((cutPair I o j ω).1 : ℝ) - cutGauge hPF hp hMoment hμ I o j ω := by
    unfold switchCost labelInterp
    rw [hroadp]
    rfl
  rw [hsw] at ⊢
  set a := labelInterp hPF hp hMoment hμ I (primaryKey o) (baselineCopy I o) ω
    ((cutPair I o j ω).1 : ℝ)
  set b := labelInterp hPF hp hMoment hμ I w (baselineCopy I o) ω ((cutPair I o j ω).1 : ℝ)
  set c := commonInterp I G (baselineKey o) (baselineCopy I o) ω ((cutPair I o j ω).1 : ℝ)
  set g := cutGauge hPF hp hMoment hμ I o j ω
  rw [abs_le] at ⊢
  constructor <;> linarith [le_abs_self (a - g), neg_abs_le (a - g), le_abs_self (a - c),
    neg_abs_le (a - c), le_abs_self (b - c), neg_abs_le (b - c)]

/-- The spare seam at the marked spare cut `k`: the spare's label gauge in a world `w` where it is
its own label road, against its own-completion gauge `H_s`, through the common-input gauge. -/
theorem abs_spareSeam_le (I : Run P p S) (hI : Side I)
    (G : WorldKey → RoadCopy I.periods I.plan.phaseSize → ℤ → I.Ω → ℝ) (w : WorldKey)
    (o : Fin 2) (k : ℤ) (ω : I.Ω)
    (hroad : Gauges.road I w (spareCopy I o) ω = spareRoad I o ω) :
    |labelInterp hPF hp hMoment hμ I w (spareCopy I o) ω (spareCut I o k ω) -
        spareGauge hPF hp hMoment hμ I o k ω| ≤
      seamS hPF hp hMoment hμ I G w o k ω + seamS hPF hp hMoment hμ I G (spareComparisonKey o) o k ω := by
  have hc : |(spareRoad I o ω).1.2 (spareCut I o k ω) - (k : ℝ)| ≤ 2 := by
    rw [show spareCut I o k ω = cutParameter (spareRoad I o ω) (k : ℝ) from rfl,
      P1.clock_cutParameter, sub_self, abs_zero]
    norm_num
  have hw' := le_seamS hPF hp hMoment hμ I G w o k ω hroad _ hc
  have hs' := le_seamS hPF hp hMoment hμ I G (spareComparisonKey o) o k ω (spare_comparison_reuse I hI o ω) _ hc
  have hH : spareGauge hPF hp hMoment hμ I o k ω =
      labelInterp hPF hp hMoment hμ I (spareComparisonKey o) (spareCopy I o) ω (spareCut I o k ω) := by
    unfold labelInterp
    rw [spare_comparison_reuse I hI o ω]
    exact (interpolatedGauge_cutParameter I.f.h _ (spareRoad I o ω)
      (fun n => phasedGauge hPF hp hMoment hμ I (spareComparisonKey o, spareCopy I o, n, 0) ω) k).symm
  rw [hH]
  set a := labelInterp hPF hp hMoment hμ I w (spareCopy I o) ω (spareCut I o k ω)
  set b := labelInterp hPF hp hMoment hμ I (spareComparisonKey o) (spareCopy I o) ω (spareCut I o k ω)
  set c := commonInterp I G (spareKey o) (spareCopy I o) ω (spareCut I o k ω)
  rw [abs_le] at ⊢
  constructor <;> linarith [le_abs_self (a - c), neg_abs_le (a - c), le_abs_self (b - c),
    neg_abs_le (b - c)]

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary
