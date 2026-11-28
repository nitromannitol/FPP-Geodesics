/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.TransitionRest
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.CrossingLower

/-! # The negative part of a transition cost

Every crossing of a nonempty class is bounded below by the calibrated center difference, so is the
infimum.

`C_i^± β = transitionRest + (62 links)` by the definition of `transitionRest`, so
`(−C_i^±)⁺ β ≤ |transitionRest| + Σ (−X_t)⁺`. The remainder is bounded by the transition remainder
bound. For a link between walls `j` and `j + 1` of a world with start `i'·period`, every crossing
costs at least the calibrated center difference minus the two signed wall defects
(`ae_cost_lower_calibrated`, `phasedCost_eq`). Each center's phased interpolated gauge is its label
error up to a partial defect and a corrected period (the interpolation error identity). The two
walls' labels are not phased neighbours, so the label errors are compared along
`W_j(k) → W_j(0) ~ B_j → B_{j+1} ~ W_{j+1}(0) → W_{j+1}(k′)`
(at most eleven label comparisons, `k, k′ ∈ [−2, 2]`). Hence `X ≥ −U`, `E U ≤ (40 + 31K) β`, for every
transition link (their centers have clocks in `[−1.2, 2.6]`, from the row profiles and `s < 1/4`),
and `E (−C_i^±)⁺ ≤ CR + 62 (40 + 31K)`. The label comparison and the remainder bound enter only as
the explicit premises of `transitionLower_bound_of`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary

open Integrator Recipes Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- The values of `f` in the window `[−2, 2]` differ from `f 0` by at most the sum of the four
consecutive increments. -/
theorem abs_sub_le_window_sum (f : ℤ → ℝ) {k : ℤ} (hk1 : -2 ≤ k) (hk2 : k ≤ 2) :
    |f k - f 0| ≤ ∑ n ∈ Finset.Icc (-2 : ℤ) 1, |f (n + 1) - f n| := by
  rw [show Finset.Icc (-2 : ℤ) 1 = {-2, -1, 0, 1} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num
  have a1 := abs_nonneg (f (-1) - f (-2))
  have a2 := abs_nonneg (f 0 - f (-1))
  have a3 := abs_nonneg (f 1 - f 0)
  have a4 := abs_nonneg (f 2 - f 1)
  interval_cases k
  · calc |f (-2) - f 0| = |(f 0 - f (-1)) + (f (-1) - f (-2))| := by
          rw [abs_sub_comm]; ring_nf
      _ ≤ |f 0 - f (-1)| + |f (-1) - f (-2)| := abs_add_le _ _
      _ ≤ _ := by linarith
  · calc |f (-1) - f 0| = |f 0 - f (-1)| := abs_sub_comm _ _
      _ ≤ _ := by linarith
  · simp only [sub_self, abs_zero]
    linarith
  · linarith
  · calc |f 2 - f 0| = |(f 2 - f 1) + (f 1 - f 0)| := by ring_nf
      _ ≤ |f 2 - f 1| + |f 1 - f 0| := abs_add_le _ _
      _ ≤ _ := by linarith

theorem fin62_cast_le (t : Fin 62) : 0 ≤ ((t : ℕ) : ℝ) ∧ ((t : ℕ) : ℝ) ≤ 61 := by
  refine ⟨Nat.cast_nonneg _, ?_⟩
  have : (t : ℕ) ≤ 61 := Nat.lt_succ_iff.mp t.isLt
  exact_mod_cast this

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The four consecutive I1 increments of wall `m` in the window `[−2, 2]`. -/
def wallChain (I : Run P p S) (w : WorldKey) (m : ℤ) (ω : I.Ω) : ℝ :=
  ∑ n ∈ Finset.Icc (-2 : ℤ) 1, |labelIncrement hPF hp hMoment hμ I
    (w, Gauges.wallCopy I w m, n, 0) (w, Gauges.wallCopy I w m, n + 1, 0) ω|

/-- The period defects and corrected periods of wall `m` in the window `[−2, 2]`. -/
def wallCorr (I : Run P p S) (w : WorldKey) (m : ℤ) (ω : I.Ω) : ℝ :=
  ∑ k ∈ Finset.Icc (-2 : ℤ) 2,
    (|labelDefect hPF hp hMoment hμ I w (Gauges.wallCopy I w m) k ω| +
      |labelPeriod hPF hp hMoment hμ I w (Gauges.wallCopy I w m) k ω|)

/-- The lower envelope of a link between walls `j` and `j + 1` of world `w`. -/
def linkLowerEnvelope (I : Run P p S) (o : Fin 2) (w : WorldKey) (j : ℤ) (ω : I.Ω) : ℝ :=
  wallChain hPF hp hMoment hμ I w j ω +
    |labelIncrement hPF hp hMoment hμ I (w, baselineCopy I o, j, 0)
      (w, Gauges.wallCopy I w j, 0, 0) ω| +
    |labelIncrement hPF hp hMoment hμ I (w, baselineCopy I o, j, 0)
      (w, baselineCopy I o, j + 1, 0) ω| +
    |labelIncrement hPF hp hMoment hμ I (w, baselineCopy I o, j + 1, 0)
      (w, Gauges.wallCopy I w (j + 1), 0, 0) ω| +
    wallChain hPF hp hMoment hμ I w (j + 1) ω + 2 * wallCorr hPF hp hMoment hμ I w j ω +
    2 * wallCorr hPF hp hMoment hμ I w (j + 1) ω

theorem wallChain_nonneg (I : Run P p S) (w : WorldKey) (m : ℤ) (ω : I.Ω) :
    0 ≤ wallChain hPF hp hMoment hμ I w m ω :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem wallCorr_nonneg (I : Run P p S) (w : WorldKey) (m : ℤ) (ω : I.Ω) :
    0 ≤ wallCorr hPF hp hMoment hμ I w m ω :=
  Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem linkLowerEnvelope_nonneg (I : Run P p S) (o : Fin 2) (w : WorldKey) (j : ℤ) (ω : I.Ω) :
    0 ≤ linkLowerEnvelope hPF hp hMoment hμ I o w j ω := by
  have h1 := wallChain_nonneg hPF hp hMoment hμ I w j ω
  have h2 := wallChain_nonneg hPF hp hMoment hμ I w (j + 1) ω
  have h3 := wallCorr_nonneg hPF hp hMoment hμ I w j ω
  have h4 := wallCorr_nonneg hPF hp hMoment hμ I w (j + 1) ω
  unfold linkLowerEnvelope
  positivity

/-- The label error of wall `m` at a window cut differs from the one at cut `0` by at most the
wall chain. -/
theorem labelError_le_wallChain (I : Run P p S) (w : WorldKey) (m k : ℤ) (ω : I.Ω)
    (hk1 : -2 ≤ k) (hk2 : k ≤ 2) :
    |(phasedGauge hPF hp hMoment hμ I (w, Gauges.wallCopy I w m, k, 0) ω -
        Gauges.potential hPF hp hMoment hμ I (w, Gauges.wallCopy I w m, k, 0) ω) -
      (phasedGauge hPF hp hMoment hμ I (w, Gauges.wallCopy I w m, 0, 0) ω -
        Gauges.potential hPF hp hMoment hμ I (w, Gauges.wallCopy I w m, 0, 0) ω)| ≤
      wallChain hPF hp hMoment hμ I w m ω := by
  have h := abs_sub_le_window_sum (fun n => phasedGauge hPF hp hMoment hμ I
    (w, Gauges.wallCopy I w m, n, 0) ω -
      Gauges.potential hPF hp hMoment hμ I (w, Gauges.wallCopy I w m, n, 0) ω) hk1 hk2
  refine h.trans (le_of_eq ?_)
  unfold wallChain
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold labelIncrement
  ring_nf

/-- The wall's signed defect envelope on `[−2, 2]` is at most the wall's corrections. -/
theorem wallDefectEnvelope_le_wallCorr (I : Run P p S) (w : WorldKey) (m : ℤ) (ω : I.Ω) :
    Recipes.Integrator.LinkCoding.MomentEstimates.wallDefectEnvelope hPF hp hMoment hμ I w m
        (-2) 2 ω ≤ wallCorr hPF hp hMoment hμ I w m ω := by
  unfold Recipes.Integrator.LinkCoding.MomentEstimates.wallDefectEnvelope wallCorr
  refine Finset.sum_le_sum fun k _ => ?_
  have h : Recipes.Integrator.LinkCoding.MomentEstimates.wallPeriodDefect hPF hp hMoment hμ I w m
      k ω = labelDefect hPF hp hMoment hμ I w (Gauges.wallCopy I w m) k ω := rfl
  rw [h]
  linarith [le_abs_self (labelDefect hPF hp hMoment hμ I w (Gauges.wallCopy I w m) k ω),
    abs_nonneg (labelPeriod hPF hp hMoment hμ I w (Gauges.wallCopy I w m) k ω)]

/-- A window term is at most the wall's corrections. -/
theorem window_le_wallCorr (I : Run P p S) (w : WorldKey) (m k : ℤ) (ω : I.Ω)
    (hk1 : -2 ≤ k) (hk2 : k ≤ 2) :
    labelDefect hPF hp hMoment hμ I w (Gauges.wallCopy I w m) k ω +
        |labelPeriod hPF hp hMoment hμ I w (Gauges.wallCopy I w m) k ω| ≤
      wallCorr hPF hp hMoment hμ I w m ω := by
  have hk : k ∈ Finset.Icc (-2 : ℤ) 2 := Finset.mem_Icc.mpr ⟨hk1, hk2⟩
  have h : |labelDefect hPF hp hMoment hμ I w (Gauges.wallCopy I w m) k ω| +
      |labelPeriod hPF hp hMoment hμ I w (Gauges.wallCopy I w m) k ω| ≤
      wallCorr hPF hp hMoment hμ I w m ω := by
    unfold wallCorr
    exact Finset.single_le_sum (f := fun k =>
      |labelDefect hPF hp hMoment hμ I w (Gauges.wallCopy I w m) k ω| +
        |labelPeriod hPF hp hMoment hμ I w (Gauges.wallCopy I w m) k ω|)
      (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) hk
  linarith [le_abs_self (labelDefect hPF hp hMoment hμ I w (Gauges.wallCopy I w m) k ω)]

/-- The interpolated wall gauge at `u` against the wall potential at `u`, in any world. -/
theorem centerError_bound_world (I : Run P p S) (w : WorldKey) (j : ℤ) (ω : I.Ω) (u : ℝ)
    (hdom : ∀ (R : ParametrizedWalk) (a b : ℝ), a ≤ b →
      0 ≤ Roads.intervalDefect (Gauges.calibration hPF hp hMoment hμ I.f)
        (Gauges.environment I w ω) R a b) :
    |(phasedInterpolatedGauge hPF hp hMoment hμ I w j ω u -
        Recipes.Integrator.LinkCoding.MomentEstimates.wallPotential hPF hp hMoment hμ I w j ω u) -
      (phasedGauge hPF hp hMoment hμ I (w, Gauges.wallCopy I w j,
          ⌊(Links.wall I w j ω).1.2 u⌋, 0) ω -
        Gauges.potential hPF hp hMoment hμ I (w, Gauges.wallCopy I w j,
          ⌊(Links.wall I w j ω).1.2 u⌋, 0) ω)| ≤
      labelDefect hPF hp hMoment hμ I w (Gauges.wallCopy I w j) ⌊(Links.wall I w j ω).1.2 u⌋ ω +
        |labelPeriod hPF hp hMoment hμ I w (Gauges.wallCopy I w j)
          ⌊(Links.wall I w j ω).1.2 u⌋ ω| := by
  have he := labelInterpolated_eq hPF hp hMoment hμ I w (Gauges.wallCopy I w j) ω u
  have hd := partialDefect_le hPF hp hMoment hμ I w (Gauges.wallCopy I w j) ω u hdom
  have hf := abs_fract_mul_le ((Links.wall I w j ω).1.2 u)
    (labelPeriod hPF hp hMoment hμ I w (Gauges.wallCopy I w j) ⌊(Links.wall I w j ω).1.2 u⌋ ω)
  have e1 : phasedInterpolatedGauge hPF hp hMoment hμ I w j ω u =
      P2.interpolatedGauge I.f.h (Gauges.environment I w ω)
        (Gauges.road I w (Gauges.wallCopy I w j) ω)
        (fun k => phasedGauge hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, k, 0) ω) u := rfl
  have e2 : Recipes.Integrator.LinkCoding.MomentEstimates.wallPotential hPF hp hMoment hμ I
      w j ω u = roadPotential hPF hp hMoment hμ I (Gauges.environment I w ω)
        (Gauges.road I w (Gauges.wallCopy I w j) ω) u := rfl
  simp only [Links.wall] at hf ⊢
  rw [e1, e2, he]
  have hre : ∀ (A V D c x : ℝ), (A + V + D - x * c) - V - A = D - x * c := by intros; ring
  rw [hre]
  exact (abs_sub _ _).trans (add_le_add hd hf)

/-- **The lower envelope of one link.** On the calibration events, a link between walls `j` and
`j + 1` of the world with start `i'·period`, whose two centers have clocks in `[−2 + s/25, 3 − s/25)`,
is at least `−linkLowerEnvelope`. -/
theorem neg_le_link (I : Run P p S) (kind : WorldKind)
    (o : Fin 2) (i' j : ℤ) (y : ℝ) (ω : I.Ω)
    (hcal : ∀ c : Links.Crossing I (Gauges.worldKey kind o (i' • I.periods o)) j y ω,
      Recipes.Integrator.LinkCoding.MomentEstimates.wallPotential hPF hp hMoment hμ I
          (Gauges.worldKey kind o (i' • I.periods o)) (j + 1) ω
          (Links.center I (Gauges.worldKey kind o (i' • I.periods o)) (j + 1) y ω) -
        Recipes.Integrator.LinkCoding.MomentEstimates.wallPotential hPF hp hMoment hμ I
          (Gauges.worldKey kind o (i' • I.periods o)) j ω
          (Links.center I (Gauges.worldKey kind o (i' • I.periods o)) j y ω) +
        Links.interpolatedGauge hPF hp hMoment hμ I (Gauges.worldKey kind o (i' • I.periods o)) j
          ω (Links.center I (Gauges.worldKey kind o (i' • I.periods o)) j y ω) -
        Links.interpolatedGauge hPF hp hMoment hμ I (Gauges.worldKey kind o (i' • I.periods o))
          (j + 1) ω (Links.center I (Gauges.worldKey kind o (i' • I.periods o)) (j + 1) y ω) -
        |Recipes.Integrator.LinkCoding.MomentEstimates.wallSignedDefect hPF hp hMoment hμ I
          (Gauges.worldKey kind o (i' • I.periods o)) j ω
          (Links.center I (Gauges.worldKey kind o (i' • I.periods o)) j y ω) c.leftOccurrence| -
        |Recipes.Integrator.LinkCoding.MomentEstimates.wallSignedDefect hPF hp hMoment hμ I
          (Gauges.worldKey kind o (i' • I.periods o)) (j + 1) ω c.rightOccurrence
          (Links.center I (Gauges.worldKey kind o (i' • I.periods o)) (j + 1) y ω)| ≤
        Links.cost hPF hp hMoment hμ I (Gauges.worldKey kind o (i' • I.periods o)) j y ω c)
    (hw0 : ∀ u v : ℝ,
      cutParameter (Links.wall I (Gauges.worldKey kind o (i' • I.periods o)) j ω)
          ((-2 : ℤ) : ℝ) ≤ u →
      u ≤ cutParameter (Links.wall I (Gauges.worldKey kind o (i' • I.periods o)) j ω)
          ((2 + 1 : ℤ) : ℝ) →
      cutParameter (Links.wall I (Gauges.worldKey kind o (i' • I.periods o)) j ω)
          ((-2 : ℤ) : ℝ) ≤ v →
      v ≤ cutParameter (Links.wall I (Gauges.worldKey kind o (i' • I.periods o)) j ω)
          ((2 + 1 : ℤ) : ℝ) →
      |Recipes.Integrator.LinkCoding.MomentEstimates.wallSignedDefect hPF hp hMoment hμ I
          (Gauges.worldKey kind o (i' • I.periods o)) j ω u v| ≤
        Recipes.Integrator.LinkCoding.MomentEstimates.wallDefectEnvelope hPF hp hMoment hμ I
          (Gauges.worldKey kind o (i' • I.periods o)) j (-2) 2 ω)
    (hw1 : ∀ u v : ℝ,
      cutParameter (Links.wall I (Gauges.worldKey kind o (i' • I.periods o)) (j + 1) ω)
          ((-2 : ℤ) : ℝ) ≤ u →
      u ≤ cutParameter (Links.wall I (Gauges.worldKey kind o (i' • I.periods o)) (j + 1) ω)
          ((2 + 1 : ℤ) : ℝ) →
      cutParameter (Links.wall I (Gauges.worldKey kind o (i' • I.periods o)) (j + 1) ω)
          ((-2 : ℤ) : ℝ) ≤ v →
      v ≤ cutParameter (Links.wall I (Gauges.worldKey kind o (i' • I.periods o)) (j + 1) ω)
          ((2 + 1 : ℤ) : ℝ) →
      |Recipes.Integrator.LinkCoding.MomentEstimates.wallSignedDefect hPF hp hMoment hμ I
          (Gauges.worldKey kind o (i' • I.periods o)) (j + 1) ω u v| ≤
        Recipes.Integrator.LinkCoding.MomentEstimates.wallDefectEnvelope hPF hp hMoment hμ I
          (Gauges.worldKey kind o (i' • I.periods o)) (j + 1) (-2) 2 ω)
    (hdom : ∀ (R : ParametrizedWalk) (a b : ℝ), a ≤ b →
      0 ≤ Roads.intervalDefect (Gauges.calibration hPF hp hMoment hμ I.f)
        (Gauges.environment I (Gauges.worldKey kind o (i' • I.periods o)) ω) R a b)
    (hL : -2 + (I.plan.g.s : ℝ) / 25 ≤
        (Links.wall I (Gauges.worldKey kind o (i' • I.periods o)) j ω).1.2
          (Links.center I (Gauges.worldKey kind o (i' • I.periods o)) j y ω) ∧
      (Links.wall I (Gauges.worldKey kind o (i' • I.periods o)) j ω).1.2
          (Links.center I (Gauges.worldKey kind o (i' • I.periods o)) j y ω) +
        (I.plan.g.s : ℝ) / 25 < 3)
    (hR : -2 + (I.plan.g.s : ℝ) / 25 ≤
        (Links.wall I (Gauges.worldKey kind o (i' • I.periods o)) (j + 1) ω).1.2
          (Links.center I (Gauges.worldKey kind o (i' • I.periods o)) (j + 1) y ω) ∧
      (Links.wall I (Gauges.worldKey kind o (i' • I.periods o)) (j + 1) ω).1.2
          (Links.center I (Gauges.worldKey kind o (i' • I.periods o)) (j + 1) y ω) +
        (I.plan.g.s : ℝ) / 25 < 3) :
    -linkLowerEnvelope hPF hp hMoment hμ I o (Gauges.worldKey kind o (i' • I.periods o)) j ω ≤
      (phasedInfimum hPF hp hMoment hμ I (Gauges.worldKey kind o (i' • I.periods o)) j y
        ω).toReal := by
  set w := Gauges.worldKey kind o (i' • I.periods o) with hw
  have hs0 := slope_pos I
  -- the window: occurrences with clock in [−2, 3)
  have hcut_le : ∀ (m : ℤ) (u : ℝ), -2 ≤ (Links.wall I w m ω).1.2 u →
      (Links.wall I w m ω).1.2 u < 3 →
      cutParameter (Links.wall I w m ω) ((-2 : ℤ) : ℝ) ≤ u ∧
        u ≤ cutParameter (Links.wall I w m ω) ((2 + 1 : ℤ) : ℝ) := by
    intro m u h1 h2
    refine ⟨(P1.cutParameter_le_iff _ _ _).mpr (by push_cast; exact h1),
      le_of_lt ((P1.lt_cutParameter_iff _ _ _).mpr (by push_cast; linarith))⟩
  -- the label errors of the two centers
  have hkL1 : -2 ≤ ⌊(Links.wall I w j ω).1.2 (Links.center I w j y ω)⌋ :=
    Int.le_floor.mpr (by push_cast; linarith [hL.1])
  have hkL2 : ⌊(Links.wall I w j ω).1.2 (Links.center I w j y ω)⌋ ≤ 2 :=
    Int.lt_add_one_iff.mp (Int.floor_lt.mpr (by push_cast; linarith [hL.2]))
  have hkR1 : -2 ≤ ⌊(Links.wall I w (j + 1) ω).1.2 (Links.center I w (j + 1) y ω)⌋ :=
    Int.le_floor.mpr (by push_cast; linarith [hR.1])
  have hkR2 : ⌊(Links.wall I w (j + 1) ω).1.2 (Links.center I w (j + 1) y ω)⌋ ≤ 2 :=
    Int.lt_add_one_iff.mp (Int.floor_lt.mpr (by push_cast; linarith [hR.2]))
  have hceL := centerError_bound_world hPF hp hMoment hμ I w j ω (Links.center I w j y ω) hdom
  have hceR := centerError_bound_world hPF hp hMoment hμ I w (j + 1) ω
    (Links.center I w (j + 1) y ω) hdom
  have hwL := window_le_wallCorr hPF hp hMoment hμ I w j _ ω hkL1 hkL2
  have hwR := window_le_wallCorr hPF hp hMoment hμ I w (j + 1) _ ω hkR1 hkR2
  have hchL := labelError_le_wallChain hPF hp hMoment hμ I w j _ ω hkL1 hkL2
  have hchR := labelError_le_wallChain hPF hp hMoment hμ I w (j + 1) _ ω hkR1 hkR2
  have hdL := wallDefectEnvelope_le_wallCorr hPF hp hMoment hμ I w j ω
  have hdR := wallDefectEnvelope_le_wallCorr hPF hp hMoment hμ I w (j + 1) ω
  -- the three middle comparisons
  have m1 : |labelIncrement hPF hp hMoment hμ I (w, baselineCopy I o, j, 0)
      (w, Gauges.wallCopy I w j, 0, 0) ω| =
      |(phasedGauge hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, 0, 0) ω -
          Gauges.potential hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, 0, 0) ω) -
        (phasedGauge hPF hp hMoment hμ I (w, baselineCopy I o, j, 0) ω -
          Gauges.potential hPF hp hMoment hμ I (w, baselineCopy I o, j, 0) ω)| := by
    unfold labelIncrement
    ring_nf
  have m2 : |labelIncrement hPF hp hMoment hμ I (w, baselineCopy I o, j, 0)
      (w, baselineCopy I o, j + 1, 0) ω| =
      |(phasedGauge hPF hp hMoment hμ I (w, baselineCopy I o, j + 1, 0) ω -
          Gauges.potential hPF hp hMoment hμ I (w, baselineCopy I o, j + 1, 0) ω) -
        (phasedGauge hPF hp hMoment hμ I (w, baselineCopy I o, j, 0) ω -
          Gauges.potential hPF hp hMoment hμ I (w, baselineCopy I o, j, 0) ω)| := by
    unfold labelIncrement
    ring_nf
  have m3 : |labelIncrement hPF hp hMoment hμ I (w, baselineCopy I o, j + 1, 0)
      (w, Gauges.wallCopy I w (j + 1), 0, 0) ω| =
      |(phasedGauge hPF hp hMoment hμ I (w, Gauges.wallCopy I w (j + 1), 0, 0) ω -
          Gauges.potential hPF hp hMoment hμ I (w, Gauges.wallCopy I w (j + 1), 0, 0) ω) -
        (phasedGauge hPF hp hMoment hμ I (w, baselineCopy I o, j + 1, 0) ω -
          Gauges.potential hPF hp hMoment hμ I (w, baselineCopy I o, j + 1, 0) ω)| := by
    unfold labelIncrement
    ring_nf
  apply neg_le_phasedInfimum_toReal hPF hp hMoment hμ I w j y ω
    (linkLowerEnvelope_nonneg hPF hp hMoment hμ I o w j ω)
  intro c
  have hcal' := hcal c
  have hpc := phasedCost_eq hPF hp hMoment hμ I w j y ω c
  have hlw := abs_le.mp c.left_window
  have hrw := abs_le.mp c.right_window
  have hcL := hcut_le j (Links.center I w j y ω) (by linarith [hL.1]) (by linarith [hL.2])
  have hcl := hcut_le j c.leftOccurrence (by linarith [hL.1]) (by linarith [hL.2])
  have hcr := hcut_le (j + 1) c.rightOccurrence (by linarith [hR.1]) (by linarith [hR.2])
  have hcR := hcut_le (j + 1) (Links.center I w (j + 1) y ω) (by linarith [hR.1])
    (by linarith [hR.2])
  have hsd0 := hw0 (Links.center I w j y ω) c.leftOccurrence hcL.1 hcL.2 hcl.1 hcl.2
  have hsd1 := hw1 c.rightOccurrence (Links.center I w (j + 1) y ω) hcr.1 hcr.2 hcR.1 hcR.2
  have hceL' := abs_le.mp hceL
  have hceR' := abs_le.mp hceR
  have hchL' := abs_le.mp hchL
  have hchR' := abs_le.mp hchR
  unfold linkLowerEnvelope
  rw [m1, m2, m3]
  linarith [hcal', hpc, hsd0, hsd1, hceL'.1, hceL'.2, hceR'.1, hceR'.2, hchL'.1, hchL'.2,
    hchR'.1, hchR'.2, hwL, hwR, hdL, hdR,
    neg_abs_le ((phasedGauge hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, 0, 0) ω -
          Gauges.potential hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, 0, 0) ω) -
        (phasedGauge hPF hp hMoment hμ I (w, baselineCopy I o, j, 0) ω -
          Gauges.potential hPF hp hMoment hμ I (w, baselineCopy I o, j, 0) ω)),
    neg_abs_le ((phasedGauge hPF hp hMoment hμ I (w, baselineCopy I o, j + 1, 0) ω -
          Gauges.potential hPF hp hMoment hμ I (w, baselineCopy I o, j + 1, 0) ω) -
        (phasedGauge hPF hp hMoment hμ I (w, baselineCopy I o, j, 0) ω -
          Gauges.potential hPF hp hMoment hμ I (w, baselineCopy I o, j, 0) ω)),
    neg_abs_le ((phasedGauge hPF hp hMoment hμ I (w, Gauges.wallCopy I w (j + 1), 0, 0) ω -
          Gauges.potential hPF hp hMoment hμ I (w, Gauges.wallCopy I w (j + 1), 0, 0) ω) -
        (phasedGauge hPF hp hMoment hμ I (w, baselineCopy I o, j + 1, 0) ω -
          Gauges.potential hPF hp hMoment hμ I (w, baselineCopy I o, j + 1, 0) ω)),
    le_abs_self ((phasedGauge hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, 0, 0) ω -
          Gauges.potential hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, 0, 0) ω) -
        (phasedGauge hPF hp hMoment hμ I (w, baselineCopy I o, j, 0) ω -
          Gauges.potential hPF hp hMoment hμ I (w, baselineCopy I o, j, 0) ω)),
    le_abs_self ((phasedGauge hPF hp hMoment hμ I (w, baselineCopy I o, j + 1, 0) ω -
          Gauges.potential hPF hp hMoment hμ I (w, baselineCopy I o, j + 1, 0) ω) -
        (phasedGauge hPF hp hMoment hμ I (w, baselineCopy I o, j, 0) ω -
          Gauges.potential hPF hp hMoment hμ I (w, baselineCopy I o, j, 0) ω)),
    le_abs_self ((phasedGauge hPF hp hMoment hμ I (w, Gauges.wallCopy I w (j + 1), 0, 0) ω -
          Gauges.potential hPF hp hMoment hμ I (w, Gauges.wallCopy I w (j + 1), 0, 0) ω) -
        (phasedGauge hPF hp hMoment hμ I (w, baselineCopy I o, j + 1, 0) ω -
          Gauges.potential hPF hp hMoment hμ I (w, baselineCopy I o, j + 1, 0) ω)),
    wallCorr_nonneg hPF hp hMoment hμ I w j ω, wallCorr_nonneg hPF hp hMoment hμ I w (j + 1) ω]

/-! ### The envelope's mean -/

/-- The link envelope has mean at most `(40 + 31 Kc) β`, with I1 at this run (constant `Kc`). -/
theorem linkLowerEnvelope_bound (I : Run P p S) (hI : Closure.Improvement.Side I) (Kc : ℝ)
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
    (kind : WorldKind) (o : Fin 2) (i' j : ℤ) :
    Integrable (linkLowerEnvelope hPF hp hMoment hμ I o (Gauges.worldKey kind o (i' • I.periods o))
      j) (I.Q F) ∧
      (∫ ω, linkLowerEnvelope hPF hp hMoment hμ I o (Gauges.worldKey kind o (i' • I.periods o)) j
        ω ∂I.Q F) ≤ (40 + 31 * Kc) * I.β := by
  have h := Recipes.Primary.phaseExact_of_dvd I hI.phase_divisor o
  set w := Gauges.worldKey kind o (i' • I.periods o) with hw
  have inc : ∀ (l l' : I.Λ), labelWorld l = labelWorld l' →
      (∀ a ω, |(phasedRegistration I a l ω).1 - (phasedRegistration I a l' ω).1| +
        |(phasedRegistration I a l ω).2 - (phasedRegistration I a l' ω).2| ≤ 1) →
      Integrable (fun ω => |labelIncrement hPF hp hMoment hμ I l l' ω|) (I.Q F) ∧
      (∫ ω, |labelIncrement hPF hp hMoment hμ I l l' ω| ∂I.Q F) ≤ Kc * I.β :=
    fun l l' hw hn => ⟨(hK l l' hw hn).1.abs, (hK l l' hw hn).2⟩
  have bw : ∀ m : ℤ, ∀ a ω,
      |(phasedRegistration I a (w, baselineCopy I o, m, 0) ω).1 -
          (phasedRegistration I a (w, Gauges.wallCopy I w m, 0, 0) ω).1| +
        |(phasedRegistration I a (w, baselineCopy I o, m, 0) ω).2 -
          (phasedRegistration I a (w, Gauges.wallCopy I w m, 0, 0) ω).2| ≤ 1 := by
    intro m a ω
    have hn := wall_neighbours I kind o i' m h (baselineCopy I o) 0
      (fun ω => meshPoint_baselineLabel I kind o i' m ω) a ω
    rw [Int.floor_zero] at hn
    exact hn
  have chain : ∀ m : ℤ, Integrable (wallChain hPF hp hMoment hμ I w m) (I.Q F) ∧
      (∫ ω, wallChain hPF hp hMoment hμ I w m ω ∂I.Q F) ≤ 4 * (Kc * I.β) := by
    intro m
    have hs := L1_sum (Finset.Icc (-2 : ℤ) 1)
      (f := fun n ω => |labelIncrement hPF hp hMoment hμ I (w, Gauges.wallCopy I w m, n, 0)
        (w, Gauges.wallCopy I w m, n + 1, 0) ω|)
      (fun n _ => inc (w, Gauges.wallCopy I w m, n, 0) (w, Gauges.wallCopy I w m, n + 1, 0) rfl
        (fun a ω => registration_succ' I w (Gauges.wallCopy I w m) n (n + 1) rfl a ω))
    have hc : ((Finset.Icc (-2 : ℤ) 1).card : ℝ) = 4 := by
      rw [Int.card_Icc]
      norm_num
    rw [hc] at hs
    exact hs
  have dfe : ∀ (m k : ℤ),
      Integrable (fun ω => |labelDefect hPF hp hMoment hμ I w (Gauges.wallCopy I w m) k ω|)
        (I.Q F) ∧
      (∫ ω, |labelDefect hPF hp hMoment hμ I w (Gauges.wallCopy I w m) k ω| ∂I.Q F) ≤ I.β := by
    intro m k
    obtain ⟨hi, hle, hnn⟩ := actualDefect_bound hPF hp hMoment hμ I hI w (Gauges.wallCopy I w m) k
    have hnn' : ∀ᵐ ω ∂I.Q F, 0 ≤ labelDefect hPF hp hMoment hμ I w (Gauges.wallCopy I w m) k ω :=
      hnn
    refine ⟨hi.abs, ?_⟩
    rw [integral_congr_ae (hnn'.mono fun ω hω => abs_of_nonneg hω)]
    exact hle
  have per : ∀ (m k : ℤ),
      Integrable (fun ω => |labelPeriod hPF hp hMoment hμ I w (Gauges.wallCopy I w m) k ω|)
        (I.Q F) ∧
      (∫ ω, |labelPeriod hPF hp hMoment hμ I w (Gauges.wallCopy I w m) k ω| ∂I.Q F) ≤
        (1 + Kc) * I.β :=
    fun m k => ⟨(labelPeriod_bound_run hPF hp hMoment hμ I hI Kc hK w _ k).1.abs,
      (labelPeriod_bound_run hPF hp hMoment hμ I hI Kc hK w _ k).2⟩
  have corr : ∀ m : ℤ, Integrable (wallCorr hPF hp hMoment hμ I w m) (I.Q F) ∧
      (∫ ω, wallCorr hPF hp hMoment hμ I w m ω ∂I.Q F) ≤ 5 * (I.β + (1 + Kc) * I.β) := by
    intro m
    have hs := L1_sum (Finset.Icc (-2 : ℤ) 2)
      (f := fun k ω => |labelDefect hPF hp hMoment hμ I w (Gauges.wallCopy I w m) k ω| +
        |labelPeriod hPF hp hMoment hμ I w (Gauges.wallCopy I w m) k ω|)
      (fun k _ => L1_add (dfe m k) (per m k))
    have hc : ((Finset.Icc (-2 : ℤ) 2).card : ℝ) = 5 := by
      rw [Int.card_Icc]
      norm_num
    rw [hc] at hs
    exact hs
  have two : ∀ m : ℤ, Integrable (fun ω => 2 * wallCorr hPF hp hMoment hμ I w m ω) (I.Q F) ∧
      (∫ ω, 2 * wallCorr hPF hp hMoment hμ I w m ω ∂I.Q F) ≤
        2 * (5 * (I.β + (1 + Kc) * I.β)) :=
    fun m => L1_const_mul (by norm_num) (corr m)
  have i1 := inc (w, baselineCopy I o, j, 0) (w, Gauges.wallCopy I w j, 0, 0) rfl (bw j)
  have i2 := inc (w, baselineCopy I o, j, 0) (w, baselineCopy I o, j + 1, 0) rfl
    (fun a ω => registration_succ' I w (baselineCopy I o) j (j + 1) rfl a ω)
  have i3 := inc (w, baselineCopy I o, j + 1, 0) (w, Gauges.wallCopy I w (j + 1), 0, 0) rfl
    (bw (j + 1))
  have htot := L1_add (L1_add (L1_add (L1_add (L1_add (L1_add (chain j) i1) i2) i3)
    (chain (j + 1))) (two j)) (two (j + 1))
  have hle : 4 * (Kc * I.β) + Kc * I.β + Kc * I.β + Kc * I.β + 4 * (Kc * I.β) +
      2 * (5 * (I.β + (1 + Kc) * I.β)) + 2 * (5 * (I.β + (1 + Kc) * I.β)) =
      (40 + 31 * Kc) * I.β := by ring
  unfold linkLowerEnvelope
  exact ⟨htot.1, htot.2.trans (le_of_eq hle)⟩

/-! ### The transitions -/

/-- `(−C_i^±)⁺ β ≤ |transitionRest| + Σ U_t` when every link is at least `−U_t`. -/
theorem neg_transition_le (I : Run P p S) (o side : Fin 2) (i : ℤ) (ω : I.Ω) (U : Fin 62 → ℝ)
    (hU : ∀ t, 0 ≤ U t)
    (hX : ∀ t, -U t ≤ transitionLink hPF hp hMoment hμ I o side i
      (transitionStart side i + 1 + (t : ℕ)) ω) :
    max (-transition hPF hp hMoment hμ I o side i ω) 0 ≤
      (|transitionRest hPF hp hMoment hμ I o side i ω| + ∑ t, U t) / I.β := by
  have hβ := I.β_pos
  have hsum : -∑ t : Fin 62, transitionLink hPF hp hMoment hμ I o side i
      (transitionStart side i + 1 + (t : ℕ)) ω ≤ ∑ t, U t := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun t _ => by linarith [hX t]
  have hrest : transitionRest hPF hp hMoment hμ I o side i ω =
      transition hPF hp hMoment hμ I o side i ω * I.β -
        ∑ t : Fin 62, transitionLink hPF hp hMoment hμ I o side i
          (transitionStart side i + 1 + (t : ℕ)) ω := rfl
  have hnn : 0 ≤ (|transitionRest hPF hp hMoment hμ I o side i ω| + ∑ t, U t) / I.β :=
    div_nonneg (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun t _ => hU t)) hβ.le
  refine max_le ?_ hnn
  rw [le_div_iff₀ hβ]
  have h1 := neg_le_abs (transitionRest hPF hp hMoment hμ I o side i ω)
  linarith [hrest, hsum, h1]

/-- The center clocks of the incoming links lie in the envelope's window. -/
theorem incomingLink_clocks (I : Run P p S) (hI : Closure.Improvement.Side I) (o : Fin 2) (i : ℤ)
    (t : Fin 62) (ω : I.Ω) :
    (-2 + (I.plan.g.s : ℝ) / 25 ≤ (Links.wall I (transitionKey I o 0 i) (transitionStart 0 i + 1 + (t : ℕ)) ω).1.2
          (Links.center I (transitionKey I o 0 i) (transitionStart 0 i + 1 + (t : ℕ))
            (transitionRow I 0 i (transitionStart 0 i + 1 + (t : ℕ))) ω) ∧
      (Links.wall I (transitionKey I o 0 i) (transitionStart 0 i + 1 + (t : ℕ)) ω).1.2
          (Links.center I (transitionKey I o 0 i) (transitionStart 0 i + 1 + (t : ℕ))
            (transitionRow I 0 i (transitionStart 0 i + 1 + (t : ℕ))) ω) + (I.plan.g.s : ℝ) / 25 < 3) ∧
    (-2 + (I.plan.g.s : ℝ) / 25 ≤ (Links.wall I (transitionKey I o 0 i) (transitionStart 0 i + 1 + (t : ℕ) + 1) ω).1.2
          (Links.center I (transitionKey I o 0 i) (transitionStart 0 i + 1 + (t : ℕ) + 1)
            (transitionRow I 0 i (transitionStart 0 i + 1 + (t : ℕ))) ω) ∧
      (Links.wall I (transitionKey I o 0 i) (transitionStart 0 i + 1 + (t : ℕ) + 1) ω).1.2
          (Links.center I (transitionKey I o 0 i) (transitionStart 0 i + 1 + (t : ℕ) + 1)
            (transitionRow I 0 i (transitionStart 0 i + 1 + (t : ℕ))) ω) + (I.plan.g.s : ℝ) / 25 < 3) := by
  have hk0 : transitionStart 0 i = i := by simp only [transitionStart, ↓reduceIte]
  have hrow : ∀ j : ℤ, transitionRow I 0 i j = ((j : ℝ) + 1 / 2) * Recipes.Primary.slope I +
      10 * Recipes.Primary.slope I * (((j : ℝ) + 1 / 2 - i) / 64) -
        (i : ℝ) * Recipes.Primary.slope I := by
    intro j
    simp only [Closure.Improvement.transitionRow, transitionRowAbs, ↓reduceIte,
      Deterministic.Slots.incomingRow]
  have hs0 := slope_pos I
  have hs1 := slope_lt I
  have hsl : Recipes.Primary.slope I = (I.plan.g.s : ℝ) := rfl
  have ht := fin62_cast_le t
  have hst : Recipes.Primary.slope I * ((t : ℕ) : ℝ) ≤ Recipes.Primary.slope I * 61 :=
    mul_le_mul_of_nonneg_left ht.2 (by linarith)
  have hst0 : 0 ≤ Recipes.Primary.slope I * ((t : ℕ) : ℝ) := mul_nonneg (by linarith) ht.1
  have hφL := wallPhase_mem I (transitionKey I o 0 i) (transitionStart 0 i + 1 + (t : ℕ)) ω
  have hφR := wallPhase_mem I (transitionKey I o 0 i) (transitionStart 0 i + 1 + (t : ℕ) + 1) ω
  have eL : (Links.wall I (transitionKey I o 0 i) (transitionStart 0 i + 1 + (t : ℕ)) ω).1.2
          (Links.center I (transitionKey I o 0 i) (transitionStart 0 i + 1 + (t : ℕ))
            (transitionRow I 0 i (transitionStart 0 i + 1 + (t : ℕ))) ω) =
      transitionRow I 0 i (transitionStart 0 i + 1 + (t : ℕ)) -
        (((transitionStart 0 i + 1 + (t : ℕ) : ℤ) : ℝ) * Recipes.Primary.slope I +
          wallPhase I (transitionKey I o 0 i) (transitionStart 0 i + 1 + (t : ℕ)) ω -
          (i : ℝ) * Recipes.Primary.slope I) :=
    transitionCenter_clock I hI o 0 i _ _ ω
  have eR : (Links.wall I (transitionKey I o 0 i) (transitionStart 0 i + 1 + (t : ℕ) + 1) ω).1.2
          (Links.center I (transitionKey I o 0 i) (transitionStart 0 i + 1 + (t : ℕ) + 1)
            (transitionRow I 0 i (transitionStart 0 i + 1 + (t : ℕ))) ω) =
      transitionRow I 0 i (transitionStart 0 i + 1 + (t : ℕ)) -
        (((transitionStart 0 i + 1 + (t : ℕ) + 1 : ℤ) : ℝ) * Recipes.Primary.slope I +
          wallPhase I (transitionKey I o 0 i) (transitionStart 0 i + 1 + (t : ℕ) + 1) ω -
          (i : ℝ) * Recipes.Primary.slope I) :=
    transitionCenter_clock I hI o 0 i _ _ ω
  rw [eL, eR, hrow]
  rw [hk0] at hφL hφR ⊢
  push_cast
  refine ⟨⟨by nlinarith [hφL.1, hφL.2], by nlinarith [hφL.1, hφL.2]⟩,
    ⟨by nlinarith [hφR.1, hφR.2], by nlinarith [hφR.1, hφR.2]⟩⟩

/-- The center clocks of the outgoing links lie in the envelope's window. -/
theorem outgoingLink_clocks (I : Run P p S) (hI : Closure.Improvement.Side I) (o : Fin 2) (i : ℤ)
    (t : Fin 62) (ω : I.Ω) :
    (-2 + (I.plan.g.s : ℝ) / 25 ≤ (Links.wall I (transitionKey I o 1 i) (transitionStart 1 i + 1 + (t : ℕ)) ω).1.2
          (Links.center I (transitionKey I o 1 i) (transitionStart 1 i + 1 + (t : ℕ))
            (transitionRow I 1 i (transitionStart 1 i + 1 + (t : ℕ))) ω) ∧
      (Links.wall I (transitionKey I o 1 i) (transitionStart 1 i + 1 + (t : ℕ)) ω).1.2
          (Links.center I (transitionKey I o 1 i) (transitionStart 1 i + 1 + (t : ℕ))
            (transitionRow I 1 i (transitionStart 1 i + 1 + (t : ℕ))) ω) + (I.plan.g.s : ℝ) / 25 < 3) ∧
    (-2 + (I.plan.g.s : ℝ) / 25 ≤ (Links.wall I (transitionKey I o 1 i) (transitionStart 1 i + 1 + (t : ℕ) + 1) ω).1.2
          (Links.center I (transitionKey I o 1 i) (transitionStart 1 i + 1 + (t : ℕ) + 1)
            (transitionRow I 1 i (transitionStart 1 i + 1 + (t : ℕ))) ω) ∧
      (Links.wall I (transitionKey I o 1 i) (transitionStart 1 i + 1 + (t : ℕ) + 1) ω).1.2
          (Links.center I (transitionKey I o 1 i) (transitionStart 1 i + 1 + (t : ℕ) + 1)
            (transitionRow I 1 i (transitionStart 1 i + 1 + (t : ℕ))) ω) + (I.plan.g.s : ℝ) / 25 < 3) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hk1 : transitionStart 1 i = i - 63 := by simp only [transitionStart, h10, ↓reduceIte]
  have hrow : ∀ j : ℤ, transitionRow I 1 i j = ((j : ℝ) + 1 / 2) * Recipes.Primary.slope I +
      10 * Recipes.Primary.slope I * (1 - ((j : ℝ) + 1 / 2 - ((i - 63 : ℤ) : ℝ)) / 64) -
        (i : ℝ) * Recipes.Primary.slope I := by
    intro j
    simp only [Closure.Improvement.transitionRow, transitionRowAbs, h10, ↓reduceIte,
      Deterministic.Slots.outgoingRow]
  have hs0 := slope_pos I
  have hs1 := slope_lt I
  have hsl : Recipes.Primary.slope I = (I.plan.g.s : ℝ) := rfl
  have ht := fin62_cast_le t
  have hst : Recipes.Primary.slope I * ((t : ℕ) : ℝ) ≤ Recipes.Primary.slope I * 61 :=
    mul_le_mul_of_nonneg_left ht.2 (by linarith)
  have hst0 : 0 ≤ Recipes.Primary.slope I * ((t : ℕ) : ℝ) := mul_nonneg (by linarith) ht.1
  have hφL := wallPhase_mem I (transitionKey I o 1 i) (transitionStart 1 i + 1 + (t : ℕ)) ω
  have hφR := wallPhase_mem I (transitionKey I o 1 i) (transitionStart 1 i + 1 + (t : ℕ) + 1) ω
  have eL : (Links.wall I (transitionKey I o 1 i) (transitionStart 1 i + 1 + (t : ℕ)) ω).1.2
          (Links.center I (transitionKey I o 1 i) (transitionStart 1 i + 1 + (t : ℕ))
            (transitionRow I 1 i (transitionStart 1 i + 1 + (t : ℕ))) ω) =
      transitionRow I 1 i (transitionStart 1 i + 1 + (t : ℕ)) -
        (((transitionStart 1 i + 1 + (t : ℕ) : ℤ) : ℝ) * Recipes.Primary.slope I +
          wallPhase I (transitionKey I o 1 i) (transitionStart 1 i + 1 + (t : ℕ)) ω -
          (i : ℝ) * Recipes.Primary.slope I) :=
    transitionCenter_clock I hI o 1 i _ _ ω
  have eR : (Links.wall I (transitionKey I o 1 i) (transitionStart 1 i + 1 + (t : ℕ) + 1) ω).1.2
          (Links.center I (transitionKey I o 1 i) (transitionStart 1 i + 1 + (t : ℕ) + 1)
            (transitionRow I 1 i (transitionStart 1 i + 1 + (t : ℕ))) ω) =
      transitionRow I 1 i (transitionStart 1 i + 1 + (t : ℕ)) -
        (((transitionStart 1 i + 1 + (t : ℕ) + 1 : ℤ) : ℝ) * Recipes.Primary.slope I +
          wallPhase I (transitionKey I o 1 i) (transitionStart 1 i + 1 + (t : ℕ) + 1) ω -
          (i : ℝ) * Recipes.Primary.slope I) :=
    transitionCenter_clock I hI o 1 i _ _ ω
  rw [eL, eR, hrow]
  rw [hk1] at hφL hφR ⊢
  push_cast
  refine ⟨⟨by nlinarith [hφL.1, hφL.2], by nlinarith [hφL.1, hφL.2]⟩,
    ⟨by nlinarith [hφR.1, hφR.2], by nlinarith [hφR.1, hφR.2]⟩⟩

/-- Almost surely every link of the transition is at least minus its envelope, so
`(−C_i^±)⁺ β ≤ |transitionRest| + Σ_t U_t`. -/
theorem ae_neg_transition_le (I : Run P p S) (o side : Fin 2) (i : ℤ)
    (hclk : ∀ (t : Fin 62) (ω : I.Ω), (-2 + (I.plan.g.s : ℝ) / 25 ≤ (Links.wall I (transitionKey I o side i) (transitionStart side i + 1 + (t : ℕ)) ω).1.2
          (Links.center I (transitionKey I o side i) (transitionStart side i + 1 + (t : ℕ))
            (transitionRow I side i (transitionStart side i + 1 + (t : ℕ))) ω) ∧
      (Links.wall I (transitionKey I o side i) (transitionStart side i + 1 + (t : ℕ)) ω).1.2
          (Links.center I (transitionKey I o side i) (transitionStart side i + 1 + (t : ℕ))
            (transitionRow I side i (transitionStart side i + 1 + (t : ℕ))) ω) + (I.plan.g.s : ℝ) / 25 < 3) ∧
    (-2 + (I.plan.g.s : ℝ) / 25 ≤ (Links.wall I (transitionKey I o side i) (transitionStart side i + 1 + (t : ℕ) + 1) ω).1.2
          (Links.center I (transitionKey I o side i) (transitionStart side i + 1 + (t : ℕ) + 1)
            (transitionRow I side i (transitionStart side i + 1 + (t : ℕ))) ω) ∧
      (Links.wall I (transitionKey I o side i) (transitionStart side i + 1 + (t : ℕ) + 1) ω).1.2
          (Links.center I (transitionKey I o side i) (transitionStart side i + 1 + (t : ℕ) + 1)
            (transitionRow I side i (transitionStart side i + 1 + (t : ℕ))) ω) + (I.plan.g.s : ℝ) / 25 < 3)) :
    ∀ᵐ ω ∂I.Q F, max (-transition hPF hp hMoment hμ I o side i ω) 0 ≤
      (|transitionRest hPF hp hMoment hμ I o side i ω| +
        ∑ t : Fin 62, linkLowerEnvelope hPF hp hMoment hμ I o (transitionKey I o side i)
          (transitionStart side i + 1 + (t : ℕ)) ω) / I.β := by
  have hcal := ae_all_iff.mpr fun t : Fin 62 =>
    Recipes.Integrator.LinkCoding.MomentEstimates.ae_cost_lower_calibrated hPF hp hMoment hμ I
      (transitionKey I o side i) (transitionStart side i + 1 + (t : ℕ))
      (transitionRow I side i (transitionStart side i + 1 + (t : ℕ)))
  have hw0 := ae_all_iff.mpr fun t : Fin 62 =>
    Recipes.Integrator.LinkCoding.MomentEstimates.ae_wallSignedDefect_bound hPF hp hMoment hμ I
      (transitionKey I o side i) (transitionStart side i + 1 + (t : ℕ))
      (show (-2 : ℤ) ≤ 2 by norm_num)
  have hw1 := ae_all_iff.mpr fun t : Fin 62 =>
    Recipes.Integrator.LinkCoding.MomentEstimates.ae_wallSignedDefect_bound hPF hp hMoment hμ I
      (transitionKey I o side i) (transitionStart side i + 1 + (t : ℕ) + 1)
      (show (-2 : ℤ) ≤ 2 by norm_num)
  filter_upwards [hcal, hw0, hw1, ae_defect_nonneg hPF hp hMoment hμ I (transitionKey I o side i)]
    with ω h1 h2 h3 hd
  exact neg_transition_le hPF hp hMoment hμ I o side i ω _
    (fun t => linkLowerEnvelope_nonneg hPF hp hMoment hμ I o _ _ ω)
    (fun t => neg_le_link hPF hp hMoment hμ I
      (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o i
      (transitionStart side i + 1 + (t : ℕ))
      (transitionRow I side i (transitionStart side i + 1 + (t : ℕ))) ω (h1 t) (h2 t) (h3 t) hd
      (hclk t ω).1 (hclk t ω).2)

/-- **The negative part of a transition cost at one run**, from the label comparison at this run
(constant `Kc`) and the remainder bound. -/
theorem transitionLower_bound_run (I : Run P p S) (hI : Closure.Improvement.Side I) (Kc : ℝ)
    (hK : ∀ (l l' : I.Λ), labelWorld l = labelWorld l' →
      (∀ a ω, |(phasedRegistration I a l ω).1 - (phasedRegistration I a l' ω).1| +
        |(phasedRegistration I a l ω).2 - (phasedRegistration I a l' ω).2| ≤ 1) →
      Integrable (fun ω => phasedGauge hPF hp hMoment hμ I l' ω -
          phasedGauge hPF hp hMoment hμ I l ω -
        (Gauges.potential hPF hp hMoment hμ I l' ω - Gauges.potential hPF hp hMoment hμ I l ω))
          (I.Q F) ∧
      (∫ ω, |phasedGauge hPF hp hMoment hμ I l' ω - phasedGauge hPF hp hMoment hμ I l ω -
        (Gauges.potential hPF hp hMoment hμ I l' ω - Gauges.potential hPF hp hMoment hμ I l ω)|
          ∂I.Q F) ≤ Kc * I.β) {CR : ℝ} (o side : Fin 2) (i : ℤ)
    (hR : Integrable (transitionRest hPF hp hMoment hμ I o side i) (I.Q F) ∧
      (∫ ω, |transitionRest hPF hp hMoment hμ I o side i ω| ∂I.Q F) ≤ CR * I.β) :
    Integrable (fun ω => max (-transition hPF hp hMoment hμ I o side i ω) 0) (I.Q F) ∧
      (∫ ω, max (-transition hPF hp hMoment hμ I o side i ω) 0 ∂I.Q F) ≤
        CR + 62 * (40 + 31 * Kc) := by
  have hβ := I.β_pos
  have hclk : ∀ side' : Fin 2, ∀ (t : Fin 62) (ω : I.Ω),
      (-2 + (I.plan.g.s : ℝ) / 25 ≤ (Links.wall I (transitionKey I o side' i) (transitionStart side' i + 1 + (t : ℕ)) ω).1.2
          (Links.center I (transitionKey I o side' i) (transitionStart side' i + 1 + (t : ℕ))
            (transitionRow I side' i (transitionStart side' i + 1 + (t : ℕ))) ω) ∧
      (Links.wall I (transitionKey I o side' i) (transitionStart side' i + 1 + (t : ℕ)) ω).1.2
          (Links.center I (transitionKey I o side' i) (transitionStart side' i + 1 + (t : ℕ))
            (transitionRow I side' i (transitionStart side' i + 1 + (t : ℕ))) ω) + (I.plan.g.s : ℝ) / 25 < 3) ∧
    (-2 + (I.plan.g.s : ℝ) / 25 ≤ (Links.wall I (transitionKey I o side' i) (transitionStart side' i + 1 + (t : ℕ) + 1) ω).1.2
          (Links.center I (transitionKey I o side' i) (transitionStart side' i + 1 + (t : ℕ) + 1)
            (transitionRow I side' i (transitionStart side' i + 1 + (t : ℕ))) ω) ∧
      (Links.wall I (transitionKey I o side' i) (transitionStart side' i + 1 + (t : ℕ) + 1) ω).1.2
          (Links.center I (transitionKey I o side' i) (transitionStart side' i + 1 + (t : ℕ) + 1)
            (transitionRow I side' i (transitionStart side' i + 1 + (t : ℕ))) ω) + (I.plan.g.s : ℝ) / 25 < 3) := by
    rw [Fin.forall_fin_two]
    exact ⟨incomingLink_clocks I hI o i, outgoingLink_clocks I hI o i⟩
  have hbound := ae_neg_transition_le hPF hp hMoment hμ I o side i (hclk side)
  have henv := L1_sum (Finset.univ : Finset (Fin 62))
    (f := fun t ω => linkLowerEnvelope hPF hp hMoment hμ I o (transitionKey I o side i)
      (transitionStart side i + 1 + (t : ℕ)) ω)
    (fun t _ => linkLowerEnvelope_bound hPF hp hMoment hμ I hI Kc hK
      (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o i _)
  simp only [Finset.card_univ, Fintype.card_fin] at henv
  have hsum := L1_add ⟨hR.1.abs, hR.2⟩ henv
  have hB : Integrable (fun ω => (|transitionRest hPF hp hMoment hμ I o side i ω| +
      ∑ t : Fin 62, linkLowerEnvelope hPF hp hMoment hμ I o (transitionKey I o side i)
        (transitionStart side i + 1 + (t : ℕ)) ω) / I.β) (I.Q F) := hsum.1.div_const _
  have hmeas : Measurable (fun ω => max (-transition hPF hp hMoment hμ I o side i ω) 0) :=
    (measurable_transition hPF hp hMoment hμ I o side i).neg.max measurable_const
  have hint : Integrable (fun ω => max (-transition hPF hp hMoment hμ I o side i ω) 0) (I.Q F) :=
    hB.mono' hmeas.aestronglyMeasurable (hbound.mono fun ω h => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact h)
  refine ⟨hint, ?_⟩
  calc (∫ ω, max (-transition hPF hp hMoment hμ I o side i ω) 0 ∂I.Q F)
      ≤ ∫ ω, (|transitionRest hPF hp hMoment hμ I o side i ω| +
          ∑ t : Fin 62, linkLowerEnvelope hPF hp hMoment hμ I o (transitionKey I o side i)
            (transitionStart side i + 1 + (t : ℕ)) ω) / I.β ∂I.Q F :=
        integral_mono_ae hint hB hbound
    _ = (∫ ω, (|transitionRest hPF hp hMoment hμ I o side i ω| +
          ∑ t : Fin 62, linkLowerEnvelope hPF hp hMoment hμ I o (transitionKey I o side i)
            (transitionStart side i + 1 + (t : ℕ)) ω) ∂I.Q F) / I.β := integral_div _ _
    _ ≤ (CR * I.β + (62 : ℕ) * ((40 + 31 * Kc) * I.β)) / I.β :=
        div_le_div_of_nonneg_right hsum.2 hβ.le
    _ = CR + 62 * (40 + 31 * Kc) := by
        field_simp
        push_cast
        ring

/-- **The negative part of a transition cost.** `E (−C_i^±)⁺ ≤ CR + 62 (40 + 31K)`, where `K` is the
constant of the label comparison and `CR` that of the transition remainder bound. -/
theorem transitionLower_bound_of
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
          ∂I.Q F) ≤ K.at I * I.β)
    (hI14 : ∃ CR : StructuralConstant μ, ∀ (S : Schedule μ) (I : Run P p S),
      Closure.Improvement.Side I → ∀ (o side : Fin 2) (i : ℤ),
        Integrable (transitionRest hPF hp hMoment hμ I o side i) (I.Q F) ∧
        (∫ ω, |transitionRest hPF hp hMoment hμ I o side i ω| ∂I.Q F) ≤ CR.at I * I.β) :
    ∃ CL : StructuralConstant μ, ∀ (S : Schedule μ) (I : Run P p S),
      Closure.Improvement.Side I → ∀ (o side : Fin 2) (i : ℤ),
        Integrable (fun ω => max (-transition hPF hp hMoment hμ I o side i ω) 0) (I.Q F) ∧
        (∫ ω, max (-transition hPF hp hMoment hμ I o side i ω) 0 ∂I.Q F) ≤ CL.at I := by
  obtain ⟨K, hK⟩ := hI1
  obtain ⟨CR, hCR⟩ := hI14
  refine ⟨fun f H Cnet => CR f H Cnet + 62 * (40 + 31 * K f H Cnet),
    fun S I hI o side i => ?_⟩
  have h := transitionLower_bound_run hPF hp hMoment hμ I hI (K.at I) (hK S I hI) o side i
    (hCR S I hI o side i)
  exact ⟨h.1, h.2.trans_eq (by simp only [StructuralConstant.at])⟩

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary
