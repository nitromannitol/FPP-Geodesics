/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.Switches
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.CalibratedCrossings
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.Assembly

/-! # The lower envelope of the physical crossing

Every crossing of the class of slot `i` costs at least the calibrated center difference minus
the two signed wall defects (`MomentEstimates.ae_cost_lower_calibrated`, transferred
to the phased gauge through `phasedCost_eq`). Against the potential, each center's interpolated
gauge is its label error plus a partial defect and a fraction of a corrected period
(the interpolation error identity). The two centers lie on walls `i` and `i + 1`, whose labels are not
phased neighbours of each other (their phases are independent), so their label errors are compared
along `W_i(k) → W_i(0) ~ B_i → B_{i+1} ~ W_{i+1}(0) → W_{i+1}(k')` (six label comparisons). Hence the
link is at least `−U_X`, and with the residual arms (`abs_residualArms_le`) the corrected crossing
`L_i β` is at least `−U`, `E U ≤ (18 + 12 K) β`. The label comparisons enter only through the explicit premise of
`crossing_lower_of`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary

open Integrator Recipes Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

theorem abs_chain6_le {a0 a1 a2 a3 a4 a5 a6 x y : ℝ} (hx : x = a0 ∨ x = a1)
    (hy : y = a5 ∨ y = a6) :
    |x - y| ≤ |a1 - a0| + |a2 - a1| + |a3 - a2| + |a4 - a3| + |a5 - a4| + |a6 - a5| := by
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy, abs_le] <;> constructor <;>
    linarith [le_abs_self (a1 - a0), neg_abs_le (a1 - a0), le_abs_self (a2 - a1),
      neg_abs_le (a2 - a1), le_abs_self (a3 - a2), neg_abs_le (a3 - a2), le_abs_self (a4 - a3),
      neg_abs_le (a4 - a3), le_abs_self (a5 - a4), neg_abs_le (a5 - a4), le_abs_self (a6 - a5),
      neg_abs_le (a6 - a5)]

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The absolute period defects `−2, −1, 0` of primary wall `j`. -/
def wallWindow (I : Run P p S) (o : Fin 2) (j : ℤ) (ω : I.Ω) : ℝ :=
  |labelDefect hPF hp hMoment hμ I (primaryKey o) (Gauges.wallCopy I (primaryKey o) j) (-2) ω| +
    |labelDefect hPF hp hMoment hμ I (primaryKey o) (Gauges.wallCopy I (primaryKey o) j) (-1) ω| +
    |labelDefect hPF hp hMoment hμ I (primaryKey o) (Gauges.wallCopy I (primaryKey o) j) 0 ω|

/-- The lower envelope of the link of slot `i`. -/
def linkEnvelope (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) : ℝ :=
  (2 * wallWindow hPF hp hMoment hμ I o i ω + 2 * wallWindow hPF hp hMoment hμ I o (i + 1) ω) +
  (|labelIncrement hPF hp hMoment hμ I (primaryKey o, Gauges.wallCopy I (primaryKey o) i, -1, 0)
      (primaryKey o, Gauges.wallCopy I (primaryKey o) i, 0, 0) ω| +
    |labelIncrement hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, i, 0)
      (primaryKey o, Gauges.wallCopy I (primaryKey o) i, 0, 0) ω| +
    |labelIncrement hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, i, 0)
      (primaryKey o, baselineCopy I o, i + 1, 0) ω| +
    |labelIncrement hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, i + 1, 0)
      (primaryKey o, Gauges.wallCopy I (primaryKey o) (i + 1), 0, 0) ω| +
    |labelIncrement hPF hp hMoment hμ I
      (primaryKey o, Gauges.wallCopy I (primaryKey o) (i + 1), -1, 0)
      (primaryKey o, Gauges.wallCopy I (primaryKey o) (i + 1), 0, 0) ω| +
    |labelIncrement hPF hp hMoment hμ I
      (primaryKey o, Gauges.wallCopy I (primaryKey o) (i + 1), -2, 0)
      (primaryKey o, Gauges.wallCopy I (primaryKey o) (i + 1), -1, 0) ω|) +
  (|labelPeriod hPF hp hMoment hμ I (primaryKey o) (Gauges.wallCopy I (primaryKey o) i) (-1) ω| +
    |labelPeriod hPF hp hMoment hμ I (primaryKey o) (Gauges.wallCopy I (primaryKey o) i) 0 ω| +
    |labelPeriod hPF hp hMoment hμ I (primaryKey o) (Gauges.wallCopy I (primaryKey o) (i + 1)) (-2)
      ω| +
    |labelPeriod hPF hp hMoment hμ I (primaryKey o) (Gauges.wallCopy I (primaryKey o) (i + 1)) (-1)
      ω|)

theorem wallWindow_nonneg (I : Run P p S) (o : Fin 2) (j : ℤ) (ω : I.Ω) :
    0 ≤ wallWindow hPF hp hMoment hμ I o j ω := by
  unfold wallWindow
  positivity

theorem linkEnvelope_nonneg (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) :
    0 ≤ linkEnvelope hPF hp hMoment hμ I o i ω := by
  have h1 := wallWindow_nonneg hPF hp hMoment hμ I o i ω
  have h2 := wallWindow_nonneg hPF hp hMoment hμ I o (i + 1) ω
  unfold linkEnvelope
  positivity

/-- A period defect in the window `−2, −1, 0` is at most the window. -/
theorem labelDefect_le_wallWindow (I : Run P p S) (o : Fin 2) (j k : ℤ) (ω : I.Ω)
    (hk : k = -2 ∨ k = -1 ∨ k = 0) :
    labelDefect hPF hp hMoment hμ I (primaryKey o) (Gauges.wallCopy I (primaryKey o) j) k ω ≤
      wallWindow hPF hp hMoment hμ I o j ω := by
  unfold wallWindow
  rcases hk with rfl | rfl | rfl <;>
    linarith [le_abs_self (labelDefect hPF hp hMoment hμ I (primaryKey o)
        (Gauges.wallCopy I (primaryKey o) j) (-2) ω),
      le_abs_self (labelDefect hPF hp hMoment hμ I (primaryKey o)
        (Gauges.wallCopy I (primaryKey o) j) (-1) ω),
      le_abs_self (labelDefect hPF hp hMoment hμ I (primaryKey o)
        (Gauges.wallCopy I (primaryKey o) j) 0 ω),
      abs_nonneg (labelDefect hPF hp hMoment hμ I (primaryKey o)
        (Gauges.wallCopy I (primaryKey o) j) (-2) ω),
      abs_nonneg (labelDefect hPF hp hMoment hμ I (primaryKey o)
        (Gauges.wallCopy I (primaryKey o) j) (-1) ω),
      abs_nonneg (labelDefect hPF hp hMoment hμ I (primaryKey o)
        (Gauges.wallCopy I (primaryKey o) j) 0 ω)]

/-- The signed wall defects within the window `[c_{−2}, c_1]` are at most the window. -/
theorem wallEnvelope_le_wallWindow (I : Run P p S) (o : Fin 2) (j : ℤ) (ω : I.Ω) :
    Recipes.Integrator.LinkCoding.MomentEstimates.wallDefectEnvelope hPF hp hMoment hμ I
        (primaryKey o) j (-2) 0 ω ≤ wallWindow hPF hp hMoment hμ I o j ω := by
  have e : Recipes.Integrator.LinkCoding.MomentEstimates.wallDefectEnvelope hPF hp hMoment hμ I
      (primaryKey o) j (-2) 0 ω =
      labelDefect hPF hp hMoment hμ I (primaryKey o) (Gauges.wallCopy I (primaryKey o) j) (-2) ω +
      labelDefect hPF hp hMoment hμ I (primaryKey o) (Gauges.wallCopy I (primaryKey o) j) (-1) ω +
      labelDefect hPF hp hMoment hμ I (primaryKey o) (Gauges.wallCopy I (primaryKey o) j) 0 ω := by
    unfold Recipes.Integrator.LinkCoding.MomentEstimates.wallDefectEnvelope
    rw [show Finset.Icc (-2 : ℤ) 0 = {-2, -1, 0} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [← add_assoc]
    rfl
  rw [e]
  unfold wallWindow
  linarith [le_abs_self (labelDefect hPF hp hMoment hμ I (primaryKey o)
      (Gauges.wallCopy I (primaryKey o) j) (-2) ω),
    le_abs_self (labelDefect hPF hp hMoment hμ I (primaryKey o)
      (Gauges.wallCopy I (primaryKey o) j) (-1) ω),
    le_abs_self (labelDefect hPF hp hMoment hμ I (primaryKey o)
      (Gauges.wallCopy I (primaryKey o) j) 0 ω)]

/-- The interpolated wall gauge at `u` against the wall potential at `u` is the label error of
its period up to a partial defect and a corrected period. -/
theorem centerError_bound (I : Run P p S) (o : Fin 2) (j : ℤ) (ω : I.Ω) (u : ℝ)
    (hdom : ∀ (R : ParametrizedWalk) (a b : ℝ), a ≤ b →
      0 ≤ Roads.intervalDefect (Gauges.calibration hPF hp hMoment hμ I.f)
        (Gauges.environment I (primaryKey o) ω) R a b) :
    |(phasedInterpolatedGauge hPF hp hMoment hμ I (primaryKey o) j ω u -
        Recipes.Integrator.LinkCoding.MomentEstimates.wallPotential hPF hp hMoment hμ I
          (primaryKey o) j ω u) -
      (phasedGauge hPF hp hMoment hμ I (primaryKey o, Gauges.wallCopy I (primaryKey o) j,
          ⌊(Links.wall I (primaryKey o) j ω).1.2 u⌋, 0) ω -
        Gauges.potential hPF hp hMoment hμ I (primaryKey o, Gauges.wallCopy I (primaryKey o) j,
          ⌊(Links.wall I (primaryKey o) j ω).1.2 u⌋, 0) ω)| ≤
      labelDefect hPF hp hMoment hμ I (primaryKey o) (Gauges.wallCopy I (primaryKey o) j)
          ⌊(Links.wall I (primaryKey o) j ω).1.2 u⌋ ω +
        |labelPeriod hPF hp hMoment hμ I (primaryKey o) (Gauges.wallCopy I (primaryKey o) j)
          ⌊(Links.wall I (primaryKey o) j ω).1.2 u⌋ ω| := by
  have he := labelInterpolated_eq hPF hp hMoment hμ I (primaryKey o)
    (Gauges.wallCopy I (primaryKey o) j) ω u
  have hd := partialDefect_le hPF hp hMoment hμ I (primaryKey o)
    (Gauges.wallCopy I (primaryKey o) j) ω u hdom
  have hf := abs_fract_mul_le ((Links.wall I (primaryKey o) j ω).1.2 u)
    (labelPeriod hPF hp hMoment hμ I (primaryKey o) (Gauges.wallCopy I (primaryKey o) j)
      ⌊(Links.wall I (primaryKey o) j ω).1.2 u⌋ ω)
  have e1 : phasedInterpolatedGauge hPF hp hMoment hμ I (primaryKey o) j ω u =
      P2.interpolatedGauge I.f.h (Gauges.environment I (primaryKey o) ω)
        (Gauges.road I (primaryKey o) (Gauges.wallCopy I (primaryKey o) j) ω)
        (fun k => phasedGauge hPF hp hMoment hμ I (primaryKey o, Gauges.wallCopy I (primaryKey o) j,
          k, 0) ω) u := rfl
  have e2 : Recipes.Integrator.LinkCoding.MomentEstimates.wallPotential hPF hp hMoment hμ I
      (primaryKey o) j ω u = roadPotential hPF hp hMoment hμ I
        (Gauges.environment I (primaryKey o) ω)
        (Gauges.road I (primaryKey o) (Gauges.wallCopy I (primaryKey o) j) ω) u := rfl
  simp only [Links.wall] at hf ⊢
  rw [e1, e2, he]
  have hre : ∀ (A V D c x : ℝ), (A + V + D - x * c) - V - A = D - x * c := by intros; ring
  rw [hre]
  exact (abs_sub _ _).trans (add_le_add hd hf)

/-- A nonnegative lower bound for every crossing is a lower bound for the real phased link. -/
theorem neg_le_phasedInfimum_toReal (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    {U : ℝ} (hU : 0 ≤ U)
    (h : ∀ c : Links.Crossing I w j row ω, -U ≤ phasedCost hPF hp hMoment hμ I w j row ω c) :
    -U ≤ (phasedInfimum hPF hp hMoment hμ I w j row ω).toReal := by
  by_cases hne : Nonempty (Links.Crossing I w j row ω)
  · have hle : ((-U : ℝ) : EReal) ≤ phasedInfimum hPF hp hMoment hμ I w j row ω :=
      le_iInf fun c => EReal.coe_le_coe_iff.mpr (h c)
    obtain ⟨c⟩ := hne
    have htop : phasedInfimum hPF hp hMoment hμ I w j row ω ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) (iInf_le _ c)
    have hbot : phasedInfimum hPF hp hMoment hμ I w j row ω ≠ ⊥ :=
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hle
    rw [← EReal.coe_toReal htop hbot] at hle
    exact EReal.coe_le_coe_iff.mp hle
  · have htop : phasedInfimum hPF hp hMoment hμ I w j row ω = ⊤ := by
      apply top_le_iff.mp
      apply le_iInf
      intro c
      exact absurd ⟨c⟩ hne
    rw [htop, EReal.toReal_top]
    linarith

/-- **I5 at one run.** -/
theorem crossing_lower_run (I : Run P p S) (hI : Closure.Improvement.Side I) (Kc : ℝ)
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
    ∃ U : I.Ω → ℝ, Integrable U (I.Q F) ∧ (∀ ω, 0 ≤ U ω) ∧
      (∫ ω, U ω ∂I.Q F) ≤ (18 + 12 * Kc) * I.β ∧
      ∀ᵐ ω ∂I.Q F, -U ω ≤ crossing hPF hp hMoment hμ I o i ω * I.β := by
  have h := Recipes.Primary.phaseExact_of_dvd I hI.phase_divisor o
  have hβ := I.β_pos
  have hs0 := slope_pos I
  have hs1 := slope_lt I
  set L : ℝ := Recipes.Primary.slope I / 2 + Recipes.Primary.heightRadius I with hLdef
  have hsl : Recipes.Primary.slope I = (I.plan.g.s : ℝ) := rfl
  have hhR : Recipes.Primary.heightRadius I =
      (1 + (I.plan.g.s : ℝ)) * (8 * ((I.plan.g.s : ℝ) / 1000)) := rfl
  have hL0 : 0 ≤ L := by rw [hLdef, hhR, hsl]; positivity
  have hL1 : L ≤ 1 / 4 := by rw [hLdef, hhR, hsl]; nlinarith
  -- the I1 increments
  have inc : ∀ (l l' : I.Λ), labelWorld l = labelWorld l' →
      (∀ a ω, |(phasedRegistration I a l ω).1 - (phasedRegistration I a l' ω).1| +
        |(phasedRegistration I a l ω).2 - (phasedRegistration I a l' ω).2| ≤ 1) →
      Integrable (fun ω => |labelIncrement hPF hp hMoment hμ I l l' ω|) (I.Q F) ∧
      (∫ ω, |labelIncrement hPF hp hMoment hμ I l l' ω| ∂I.Q F) ≤ Kc * I.β :=
    fun l l' hw hn => ⟨(hK l l' hw hn).1.abs, (hK l l' hw hn).2⟩
  have hE1 := inc (primaryKey o, Gauges.wallCopy I (primaryKey o) i, -1, 0)
    (primaryKey o, Gauges.wallCopy I (primaryKey o) i, 0, 0) rfl
    (fun a ω => registration_succ' I _ _ (-1) 0 (by norm_num) a ω)
  have hE2 := inc (primaryKey o, baselineCopy I o, i, 0)
    (primaryKey o, Gauges.wallCopy I (primaryKey o) i, 0, 0) rfl
    (fun a ω => baseline_wall_neighbours I o i h a ω)
  have hE3 := inc (primaryKey o, baselineCopy I o, i, 0) (primaryKey o, baselineCopy I o, i + 1, 0)
    rfl (fun a ω => registration_succ' I _ _ i (i + 1) rfl a ω)
  have hE4 := inc (primaryKey o, baselineCopy I o, i + 1, 0)
    (primaryKey o, Gauges.wallCopy I (primaryKey o) (i + 1), 0, 0) rfl
    (fun a ω => baseline_wall_neighbours I o (i + 1) h a ω)
  have hE5 := inc (primaryKey o, Gauges.wallCopy I (primaryKey o) (i + 1), -1, 0)
    (primaryKey o, Gauges.wallCopy I (primaryKey o) (i + 1), 0, 0) rfl
    (fun a ω => registration_succ' I _ _ (-1) 0 (by norm_num) a ω)
  have hE6 := inc (primaryKey o, Gauges.wallCopy I (primaryKey o) (i + 1), -2, 0)
    (primaryKey o, Gauges.wallCopy I (primaryKey o) (i + 1), -1, 0) rfl
    (fun a ω => registration_succ' I _ _ (-2) (-1) (by norm_num) a ω)
  have hKc : 0 ≤ Kc := by
    have h0 := (integral_nonneg (fun ω => abs_nonneg (labelIncrement hPF hp hMoment hμ I
      (primaryKey o, baselineCopy I o, i, 0) (primaryKey o, baselineCopy I o, i + 1, 0) ω))
      (μ := I.Q F)).trans hE3.2
    exact nonneg_of_mul_nonneg_left h0 hβ
  -- the period defects in absolute value
  have dfe : ∀ (j k : ℤ),
      Integrable (fun ω => |labelDefect hPF hp hMoment hμ I (primaryKey o)
        (Gauges.wallCopy I (primaryKey o) j) k ω|) (I.Q F) ∧
      (∫ ω, |labelDefect hPF hp hMoment hμ I (primaryKey o)
        (Gauges.wallCopy I (primaryKey o) j) k ω| ∂I.Q F) ≤ I.β := by
    intro j k
    obtain ⟨hi, hle, hnn⟩ := actualDefect_bound hPF hp hMoment hμ I hI (primaryKey o)
      (Gauges.wallCopy I (primaryKey o) j) k
    have hnn' : ∀ᵐ ω ∂I.Q F, 0 ≤ labelDefect hPF hp hMoment hμ I (primaryKey o)
        (Gauges.wallCopy I (primaryKey o) j) k ω := hnn
    refine ⟨hi.abs, ?_⟩
    rw [integral_congr_ae (hnn'.mono fun ω hω => abs_of_nonneg hω)]
    exact hle
  have per : ∀ (j k : ℤ),
      Integrable (fun ω => |labelPeriod hPF hp hMoment hμ I (primaryKey o)
        (Gauges.wallCopy I (primaryKey o) j) k ω|) (I.Q F) ∧
      (∫ ω, |labelPeriod hPF hp hMoment hμ I (primaryKey o)
        (Gauges.wallCopy I (primaryKey o) j) k ω| ∂I.Q F) ≤ (1 + Kc) * I.β :=
    fun j k => ⟨(labelPeriod_bound_run hPF hp hMoment hμ I hI Kc hK (primaryKey o) _ k).1.abs,
      (labelPeriod_bound_run hPF hp hMoment hμ I hI Kc hK (primaryKey o) _ k).2⟩
  have hww : ∀ j : ℤ, Integrable (wallWindow hPF hp hMoment hμ I o j) (I.Q F) ∧
      (∫ ω, wallWindow hPF hp hMoment hμ I o j ω ∂I.Q F) ≤ I.β + I.β + I.β :=
    fun j => L1_add (L1_add (dfe j (-2)) (dfe j (-1))) (dfe j 0)
  have h2ww : ∀ j : ℤ, Integrable (fun ω => 2 * wallWindow hPF hp hMoment hμ I o j ω) (I.Q F) ∧
      (∫ ω, 2 * wallWindow hPF hp hMoment hμ I o j ω ∂I.Q F) ≤ 2 * (I.β + I.β + I.β) :=
    fun j => ⟨(hww j).1.const_mul 2, by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hww j).2 (by norm_num)⟩
  have hLE := L1_add (L1_add (L1_add (h2ww i) (h2ww (i + 1)))
      (L1_add (L1_add (L1_add (L1_add (L1_add hE1 hE2) hE3) hE4) hE5) hE6))
    (L1_add (L1_add (L1_add (per i (-1)) (per i 0)) (per (i + 1) (-2))) (per (i + 1) (-1)))
  have harm : ∀ j : ℤ, Integrable (armEnvelope hPF hp hMoment hμ I o j) (I.Q F) ∧
      (∫ ω, armEnvelope hPF hp hMoment hμ I o j ω ∂I.Q F) ≤ 4 * ((1 + Kc) * I.β) := by
    intro j
    have hint : ∀ k ∈ Finset.Icc (-2 : ℤ) 1, Integrable (fun ω =>
        |wallPeriodCost hPF hp hMoment hμ I o j k ω|) (I.Q F) := fun k _ => (per j k).1
    refine ⟨integrable_finsetSum _ hint, ?_⟩
    unfold armEnvelope
    rw [integral_finsetSum _ hint]
    calc ∑ k ∈ Finset.Icc (-2 : ℤ) 1, (∫ ω, |wallPeriodCost hPF hp hMoment hμ I o j k ω| ∂I.Q F)
        ≤ ∑ k ∈ Finset.Icc (-2 : ℤ) 1, (1 + Kc) * I.β := Finset.sum_le_sum fun k _ => (per j k).2
      _ = 4 * ((1 + Kc) * I.β) := by
          rw [Finset.sum_const, Int.card_Icc]
          norm_num
  have hUarm : Integrable (fun ω => L * (armEnvelope hPF hp hMoment hμ I o i ω +
      armEnvelope hPF hp hMoment hμ I o (i + 1) ω)) (I.Q F) ∧
      (∫ ω, L * (armEnvelope hPF hp hMoment hμ I o i ω +
        armEnvelope hPF hp hMoment hμ I o (i + 1) ω) ∂I.Q F) ≤
        L * (4 * ((1 + Kc) * I.β) + 4 * ((1 + Kc) * I.β)) := by
    have hs := L1_add (harm i) (harm (i + 1))
    refine ⟨hs.1.const_mul L, ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hs.2 hL0
  refine ⟨fun ω => linkEnvelope hPF hp hMoment hμ I o i ω + L *
      (armEnvelope hPF hp hMoment hμ I o i ω + armEnvelope hPF hp hMoment hμ I o (i + 1) ω),
    hLE.1.add hUarm.1, fun ω => ?_, ?_, ?_⟩
  · have h1 := linkEnvelope_nonneg hPF hp hMoment hμ I o i ω
    have h2 : 0 ≤ armEnvelope hPF hp hMoment hμ I o i ω :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h3 : 0 ≤ armEnvelope hPF hp hMoment hμ I o (i + 1) ω :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    positivity
  · have hLEi : Integrable (linkEnvelope hPF hp hMoment hμ I o i) (I.Q F) := hLE.1
    have hA := hLE.2
    change (∫ ω, linkEnvelope hPF hp hMoment hμ I o i ω ∂I.Q F) ≤ _ at hA
    have hB := hUarm.2
    rw [integral_add hLEi hUarm.1]
    have hC : L * (4 * ((1 + Kc) * I.β) + 4 * ((1 + Kc) * I.β)) ≤ 2 * ((1 + Kc) * I.β) := by
      have : 0 ≤ (1 + Kc) * I.β := by positivity
      nlinarith
    linarith
  · filter_upwards [Recipes.Integrator.LinkCoding.MomentEstimates.ae_cost_lower_calibrated
        hPF hp hMoment hμ I (primaryKey o) i (Recipes.Primary.primaryRow I i),
      Recipes.Integrator.LinkCoding.MomentEstimates.ae_wallSignedDefect_bound hPF hp hMoment hμ I
        (primaryKey o) i (show (-2 : ℤ) ≤ 0 by norm_num),
      Recipes.Integrator.LinkCoding.MomentEstimates.ae_wallSignedDefect_bound hPF hp hMoment hμ I
        (primaryKey o) (i + 1) (show (-2 : ℤ) ≤ 0 by norm_num),
      ae_defect_nonneg hPF hp hMoment hμ I (primaryKey o), ae_cutHit I hPF hI o]
      with ω hcal hw0 hw1 hdom hcut
    -- clocks of the two centers
    have hθ := wallHeight_primary I o i h ω
    have hθ' := wallHeight_primary I o (i + 1) h ω
    have hφ := phase_div_mem I (Gauges.wallCopy I (primaryKey o) i) ω
    have hφ' := phase_div_mem I (Gauges.wallCopy I (primaryKey o) (i + 1)) ω
    have hc0 : (Links.wall I (primaryKey o) i ω).1.2
        (Links.center I (primaryKey o) i (Recipes.Primary.primaryRow I i) ω) =
        Recipes.Primary.slope I / 2 -
          ((Gauges.phase I (Gauges.wallCopy I (primaryKey o) i) ω : ℕ) : ℝ) /
            ((I.plan.phaseSize : ℕ) : ℝ) := by
      rw [show (Links.wall I (primaryKey o) i ω).1.2
          (Links.center I (primaryKey o) i (Recipes.Primary.primaryRow I i) ω) =
          Recipes.Primary.primaryRow I i - wallHeight I (primaryKey o) i ω from
          P1.clock_cutParameter _ _, hθ]
      unfold Recipes.Primary.primaryRow
      ring
    have hc1 : (Links.wall I (primaryKey o) (i + 1) ω).1.2
        (Links.center I (primaryKey o) (i + 1) (Recipes.Primary.primaryRow I i) ω) =
        -(Recipes.Primary.slope I / 2) -
          ((Gauges.phase I (Gauges.wallCopy I (primaryKey o) (i + 1)) ω : ℕ) : ℝ) /
            ((I.plan.phaseSize : ℕ) : ℝ) := by
      rw [show (Links.wall I (primaryKey o) (i + 1) ω).1.2
          (Links.center I (primaryKey o) (i + 1) (Recipes.Primary.primaryRow I i) ω) =
          Recipes.Primary.primaryRow I i - wallHeight I (primaryKey o) (i + 1) ω from
          P1.clock_cutParameter _ _, hθ']
      unfold Recipes.Primary.primaryRow
      push_cast
      ring
    have hk0 : ⌊(Links.wall I (primaryKey o) i ω).1.2
        (Links.center I (primaryKey o) i (Recipes.Primary.primaryRow I i) ω)⌋ = -1 ∨
        ⌊(Links.wall I (primaryKey o) i ω).1.2
          (Links.center I (primaryKey o) i (Recipes.Primary.primaryRow I i) ω)⌋ = 0 := by
      have := floor_mem_two (i := 0) (x := (Links.wall I (primaryKey o) i ω).1.2
        (Links.center I (primaryKey o) i (Recipes.Primary.primaryRow I i) ω))
        (by rw [hc0]; push_cast; linarith [hφ.1, hφ.2]) (by rw [hc0]; push_cast; linarith [hφ.1, hφ.2])
      simpa using this
    have hk1 : ⌊(Links.wall I (primaryKey o) (i + 1) ω).1.2
        (Links.center I (primaryKey o) (i + 1) (Recipes.Primary.primaryRow I i) ω)⌋ = -2 ∨
        ⌊(Links.wall I (primaryKey o) (i + 1) ω).1.2
          (Links.center I (primaryKey o) (i + 1) (Recipes.Primary.primaryRow I i) ω)⌋ = -1 := by
      have := floor_mem_two (i := -1) (x := (Links.wall I (primaryKey o) (i + 1) ω).1.2
        (Links.center I (primaryKey o) (i + 1) (Recipes.Primary.primaryRow I i) ω))
        (by rw [hc1]; push_cast; linarith [hφ'.1, hφ'.2])
        (by rw [hc1]; push_cast; linarith [hφ'.1, hφ'.2])
      norm_num at this
      exact this
    -- every crossing costs at least minus the link envelope
    have hcross : ∀ c : Links.Crossing I (primaryKey o) i (Recipes.Primary.primaryRow I i) ω,
        -linkEnvelope hPF hp hMoment hμ I o i ω ≤ phasedCost hPF hp hMoment hμ I (primaryKey o) i
          (Recipes.Primary.primaryRow I i) ω c := by
      intro c
      have hcal' := hcal c
      have hpc := phasedCost_eq hPF hp hMoment hμ I (primaryKey o) i
        (Recipes.Primary.primaryRow I i) ω c
      have hlw := c.left_window
      have hrw := c.right_window
      have hcut_le : ∀ (j : ℤ) (u : ℝ), -2 ≤ (Links.wall I (primaryKey o) j ω).1.2 u →
          (Links.wall I (primaryKey o) j ω).1.2 u < 1 →
          cutParameter (Links.wall I (primaryKey o) j ω) ((-2 : ℤ) : ℝ) ≤ u ∧
            u ≤ cutParameter (Links.wall I (primaryKey o) j ω) (((0 : ℤ) + 1 : ℤ) : ℝ) := by
        intro j u h1 h2
        refine ⟨(P1.cutParameter_le_iff _ _ _).mpr (by push_cast; exact h1),
          le_of_lt ((P1.lt_cutParameter_iff _ _ _).mpr (by push_cast; exact h2))⟩
      have hsd0 := hw0 _ _
        (hcut_le i _ (by rw [hc0]; linarith [hφ.1, hφ.2]) (by rw [hc0]; linarith [hφ.1, hφ.2])).1
        (hcut_le i _ (by rw [hc0]; linarith [hφ.1, hφ.2]) (by rw [hc0]; linarith [hφ.1, hφ.2])).2
        (hcut_le i c.leftOccurrence (by
            rw [hc0] at hlw; have := abs_le.mp hlw; linarith [hφ.1, hφ.2])
          (by rw [hc0] at hlw; have := abs_le.mp hlw; linarith [hφ.1, hφ.2])).1
        (hcut_le i c.leftOccurrence (by
            rw [hc0] at hlw; have := abs_le.mp hlw; linarith [hφ.1, hφ.2])
          (by rw [hc0] at hlw; have := abs_le.mp hlw; linarith [hφ.1, hφ.2])).2
      have hsd1 := hw1 _ _
        (hcut_le (i + 1) c.rightOccurrence (by
            rw [hc1] at hrw; have := abs_le.mp hrw; linarith [hφ'.1, hφ'.2])
          (by rw [hc1] at hrw; have := abs_le.mp hrw; linarith [hφ'.1, hφ'.2])).1
        (hcut_le (i + 1) c.rightOccurrence (by
            rw [hc1] at hrw; have := abs_le.mp hrw; linarith [hφ'.1, hφ'.2])
          (by rw [hc1] at hrw; have := abs_le.mp hrw; linarith [hφ'.1, hφ'.2])).2
        (hcut_le (i + 1) _ (by rw [hc1]; linarith [hφ'.1, hφ'.2])
          (by rw [hc1]; linarith [hφ'.1, hφ'.2])).1
        (hcut_le (i + 1) _ (by rw [hc1]; linarith [hφ'.1, hφ'.2])
          (by rw [hc1]; linarith [hφ'.1, hφ'.2])).2
      have hW0 := wallEnvelope_le_wallWindow hPF hp hMoment hμ I o i ω
      have hW1 := wallEnvelope_le_wallWindow hPF hp hMoment hμ I o (i + 1) ω
      have hce0 := centerError_bound hPF hp hMoment hμ I o i ω
        (Links.center I (primaryKey o) i (Recipes.Primary.primaryRow I i) ω) hdom
      have hce1 := centerError_bound hPF hp hMoment hμ I o (i + 1) ω
        (Links.center I (primaryKey o) (i + 1) (Recipes.Primary.primaryRow I i) ω) hdom
      have hD0 := labelDefect_le_wallWindow hPF hp hMoment hμ I o i
        ⌊(Links.wall I (primaryKey o) i ω).1.2
          (Links.center I (primaryKey o) i (Recipes.Primary.primaryRow I i) ω)⌋ ω
        (by rcases hk0 with e | e <;> simp [e])
      have hD1 := labelDefect_le_wallWindow hPF hp hMoment hμ I o (i + 1)
        ⌊(Links.wall I (primaryKey o) (i + 1) ω).1.2
          (Links.center I (primaryKey o) (i + 1) (Recipes.Primary.primaryRow I i) ω)⌋ ω
        (by rcases hk1 with e | e <;> simp [e])
      have hC0 : |labelPeriod hPF hp hMoment hμ I (primaryKey o) (Gauges.wallCopy I (primaryKey o) i)
          ⌊(Links.wall I (primaryKey o) i ω).1.2
            (Links.center I (primaryKey o) i (Recipes.Primary.primaryRow I i) ω)⌋ ω| ≤
          |labelPeriod hPF hp hMoment hμ I (primaryKey o) (Gauges.wallCopy I (primaryKey o) i) (-1)
            ω| +
          |labelPeriod hPF hp hMoment hμ I (primaryKey o) (Gauges.wallCopy I (primaryKey o) i) 0
            ω| := by
        rcases hk0 with e | e <;> rw [e] <;> linarith [abs_nonneg (labelPeriod hPF hp hMoment hμ I
          (primaryKey o) (Gauges.wallCopy I (primaryKey o) i) (-1) ω), abs_nonneg (labelPeriod hPF hp
          hMoment hμ I (primaryKey o) (Gauges.wallCopy I (primaryKey o) i) 0 ω)]
      have hC1 : |labelPeriod hPF hp hMoment hμ I (primaryKey o)
          (Gauges.wallCopy I (primaryKey o) (i + 1))
          ⌊(Links.wall I (primaryKey o) (i + 1) ω).1.2
            (Links.center I (primaryKey o) (i + 1) (Recipes.Primary.primaryRow I i) ω)⌋ ω| ≤
          |labelPeriod hPF hp hMoment hμ I (primaryKey o) (Gauges.wallCopy I (primaryKey o) (i + 1))
            (-2) ω| +
          |labelPeriod hPF hp hMoment hμ I (primaryKey o) (Gauges.wallCopy I (primaryKey o) (i + 1))
            (-1) ω| := by
        rcases hk1 with e | e <;> rw [e] <;> linarith [abs_nonneg (labelPeriod hPF hp hMoment hμ I
          (primaryKey o) (Gauges.wallCopy I (primaryKey o) (i + 1)) (-2) ω), abs_nonneg (labelPeriod
          hPF hp hMoment hμ I (primaryKey o) (Gauges.wallCopy I (primaryKey o) (i + 1)) (-1) ω)]
      have hchain := abs_chain6_le
        (x := phasedGauge hPF hp hMoment hμ I (primaryKey o, Gauges.wallCopy I (primaryKey o) i,
            ⌊(Links.wall I (primaryKey o) i ω).1.2
              (Links.center I (primaryKey o) i (Recipes.Primary.primaryRow I i) ω)⌋, 0) ω -
          Gauges.potential hPF hp hMoment hμ I (primaryKey o, Gauges.wallCopy I (primaryKey o) i,
            ⌊(Links.wall I (primaryKey o) i ω).1.2
              (Links.center I (primaryKey o) i (Recipes.Primary.primaryRow I i) ω)⌋, 0) ω)
        (y := phasedGauge hPF hp hMoment hμ I
            (primaryKey o, Gauges.wallCopy I (primaryKey o) (i + 1),
            ⌊(Links.wall I (primaryKey o) (i + 1) ω).1.2
              (Links.center I (primaryKey o) (i + 1) (Recipes.Primary.primaryRow I i) ω)⌋, 0) ω -
          Gauges.potential hPF hp hMoment hμ I
            (primaryKey o, Gauges.wallCopy I (primaryKey o) (i + 1),
            ⌊(Links.wall I (primaryKey o) (i + 1) ω).1.2
              (Links.center I (primaryKey o) (i + 1) (Recipes.Primary.primaryRow I i) ω)⌋, 0) ω)
        (a0 := phasedGauge hPF hp hMoment hμ I
            (primaryKey o, Gauges.wallCopy I (primaryKey o) i, -1, 0) ω -
          Gauges.potential hPF hp hMoment hμ I
            (primaryKey o, Gauges.wallCopy I (primaryKey o) i, -1, 0) ω)
        (a1 := phasedGauge hPF hp hMoment hμ I
            (primaryKey o, Gauges.wallCopy I (primaryKey o) i, 0, 0) ω -
          Gauges.potential hPF hp hMoment hμ I
            (primaryKey o, Gauges.wallCopy I (primaryKey o) i, 0, 0) ω)
        (a2 := phasedGauge hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, i, 0) ω -
          Gauges.potential hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, i, 0) ω)
        (a3 := phasedGauge hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, i + 1, 0) ω -
          Gauges.potential hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, i + 1, 0) ω)
        (a4 := phasedGauge hPF hp hMoment hμ I
            (primaryKey o, Gauges.wallCopy I (primaryKey o) (i + 1), 0, 0) ω -
          Gauges.potential hPF hp hMoment hμ I
            (primaryKey o, Gauges.wallCopy I (primaryKey o) (i + 1), 0, 0) ω)
        (a5 := phasedGauge hPF hp hMoment hμ I
            (primaryKey o, Gauges.wallCopy I (primaryKey o) (i + 1), -1, 0) ω -
          Gauges.potential hPF hp hMoment hμ I
            (primaryKey o, Gauges.wallCopy I (primaryKey o) (i + 1), -1, 0) ω)
        (a6 := phasedGauge hPF hp hMoment hμ I
            (primaryKey o, Gauges.wallCopy I (primaryKey o) (i + 1), -2, 0) ω -
          Gauges.potential hPF hp hMoment hμ I
            (primaryKey o, Gauges.wallCopy I (primaryKey o) (i + 1), -2, 0) ω)
        (by rcases hk0 with e | e <;> rw [e] <;> simp)
        (by rcases hk1 with e | e <;> rw [e] <;> simp)
      have i1 : |labelIncrement hPF hp hMoment hμ I
          (primaryKey o, Gauges.wallCopy I (primaryKey o) i, -1, 0)
          (primaryKey o, Gauges.wallCopy I (primaryKey o) i, 0, 0) ω| =
          |(phasedGauge hPF hp hMoment hμ I
              (primaryKey o, Gauges.wallCopy I (primaryKey o) i, 0, 0) ω -
            Gauges.potential hPF hp hMoment hμ I
              (primaryKey o, Gauges.wallCopy I (primaryKey o) i, 0, 0) ω) -
          (phasedGauge hPF hp hMoment hμ I
              (primaryKey o, Gauges.wallCopy I (primaryKey o) i, -1, 0) ω -
            Gauges.potential hPF hp hMoment hμ I
              (primaryKey o, Gauges.wallCopy I (primaryKey o) i, -1, 0) ω)| := by
        unfold labelIncrement
        ring_nf
      have i2 : |labelIncrement hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, i, 0)
          (primaryKey o, Gauges.wallCopy I (primaryKey o) i, 0, 0) ω| =
          |(phasedGauge hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, i, 0) ω -
            Gauges.potential hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, i, 0) ω) -
          (phasedGauge hPF hp hMoment hμ I
              (primaryKey o, Gauges.wallCopy I (primaryKey o) i, 0, 0) ω -
            Gauges.potential hPF hp hMoment hμ I
              (primaryKey o, Gauges.wallCopy I (primaryKey o) i, 0, 0) ω)| := by
        unfold labelIncrement
        rw [abs_sub_comm]
        ring_nf
      have i3 : |labelIncrement hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, i, 0)
          (primaryKey o, baselineCopy I o, i + 1, 0) ω| =
          |(phasedGauge hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, i + 1, 0) ω -
            Gauges.potential hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, i + 1, 0) ω) -
          (phasedGauge hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, i, 0) ω -
            Gauges.potential hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, i, 0) ω)| := by
        unfold labelIncrement
        ring_nf
      have i4 : |labelIncrement hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, i + 1, 0)
          (primaryKey o, Gauges.wallCopy I (primaryKey o) (i + 1), 0, 0) ω| =
          |(phasedGauge hPF hp hMoment hμ I
              (primaryKey o, Gauges.wallCopy I (primaryKey o) (i + 1), 0, 0) ω -
            Gauges.potential hPF hp hMoment hμ I
              (primaryKey o, Gauges.wallCopy I (primaryKey o) (i + 1), 0, 0) ω) -
          (phasedGauge hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, i + 1, 0) ω -
            Gauges.potential hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, i + 1, 0) ω)| := by
        unfold labelIncrement
        ring_nf
      have i5 : |labelIncrement hPF hp hMoment hμ I
          (primaryKey o, Gauges.wallCopy I (primaryKey o) (i + 1), -1, 0)
          (primaryKey o, Gauges.wallCopy I (primaryKey o) (i + 1), 0, 0) ω| =
          |(phasedGauge hPF hp hMoment hμ I
              (primaryKey o, Gauges.wallCopy I (primaryKey o) (i + 1), -1, 0) ω -
            Gauges.potential hPF hp hMoment hμ I
              (primaryKey o, Gauges.wallCopy I (primaryKey o) (i + 1), -1, 0) ω) -
          (phasedGauge hPF hp hMoment hμ I
              (primaryKey o, Gauges.wallCopy I (primaryKey o) (i + 1), 0, 0) ω -
            Gauges.potential hPF hp hMoment hμ I
              (primaryKey o, Gauges.wallCopy I (primaryKey o) (i + 1), 0, 0) ω)| := by
        unfold labelIncrement
        rw [abs_sub_comm]
        ring_nf
      have i6 : |labelIncrement hPF hp hMoment hμ I
          (primaryKey o, Gauges.wallCopy I (primaryKey o) (i + 1), -2, 0)
          (primaryKey o, Gauges.wallCopy I (primaryKey o) (i + 1), -1, 0) ω| =
          |(phasedGauge hPF hp hMoment hμ I
              (primaryKey o, Gauges.wallCopy I (primaryKey o) (i + 1), -2, 0) ω -
            Gauges.potential hPF hp hMoment hμ I
              (primaryKey o, Gauges.wallCopy I (primaryKey o) (i + 1), -2, 0) ω) -
          (phasedGauge hPF hp hMoment hμ I
              (primaryKey o, Gauges.wallCopy I (primaryKey o) (i + 1), -1, 0) ω -
            Gauges.potential hPF hp hMoment hμ I
              (primaryKey o, Gauges.wallCopy I (primaryKey o) (i + 1), -1, 0) ω)| := by
        unfold labelIncrement
        rw [abs_sub_comm]
        ring_nf
      have hce0' := abs_le.mp hce0
      have hce1' := abs_le.mp hce1
      have hxy := abs_le.mp ((le_refl _).trans hchain)
      unfold linkEnvelope
      rw [i1, i2, i3, i4, i5, i6]
      linarith [hcal', hpc, hsd0, hsd1, hW0, hW1, hce0'.1, hce0'.2, hce1'.1, hce1'.2, hD0, hD1,
        hC0, hC1, hchain, neg_abs_le ((phasedGauge hPF hp hMoment hμ I
            (primaryKey o, Gauges.wallCopy I (primaryKey o) i,
            ⌊(Links.wall I (primaryKey o) i ω).1.2
              (Links.center I (primaryKey o) i (Recipes.Primary.primaryRow I i) ω)⌋, 0) ω -
          Gauges.potential hPF hp hMoment hμ I (primaryKey o, Gauges.wallCopy I (primaryKey o) i,
            ⌊(Links.wall I (primaryKey o) i ω).1.2
              (Links.center I (primaryKey o) i (Recipes.Primary.primaryRow I i) ω)⌋, 0) ω) -
          (phasedGauge hPF hp hMoment hμ I
            (primaryKey o, Gauges.wallCopy I (primaryKey o) (i + 1),
            ⌊(Links.wall I (primaryKey o) (i + 1) ω).1.2
              (Links.center I (primaryKey o) (i + 1) (Recipes.Primary.primaryRow I i) ω)⌋, 0) ω -
          Gauges.potential hPF hp hMoment hμ I
            (primaryKey o, Gauges.wallCopy I (primaryKey o) (i + 1),
            ⌊(Links.wall I (primaryKey o) (i + 1) ω).1.2
              (Links.center I (primaryKey o) (i + 1) (Recipes.Primary.primaryRow I i) ω)⌋, 0) ω))]
    -- the link, then the corrected crossing
    have hX : -linkEnvelope hPF hp hMoment hμ I o i ω ≤
        phasedX hPF hp hMoment hμ I (Links.primaryLink I o) i ω := by
      have ht := Recipes.Integrator.templateOrientation_primaryLink I hI.two_links o
      have he : phasedX hPF hp hMoment hμ I (Links.primaryLink I o) i ω =
          (phasedInfimum hPF hp hMoment hμ I (primaryKey o) i (Recipes.Primary.primaryRow I i)
            ω).toReal := by
        unfold phasedX
        rw [ht]
        rfl
      rw [he]
      exact neg_le_phasedInfimum_toReal hPF hp hMoment hμ I _ _ _ ω
        (linkEnvelope_nonneg hPF hp hMoment hμ I o i ω) hcross
    have harms := abs_residualArms_le hPF hp hMoment hμ I o i ω h (hcut i) (hcut (i + 1))
    have hcr : crossing hPF hp hMoment hμ I o i ω * I.β =
        phasedX hPF hp hMoment hμ I (Links.primaryLink I o) i ω +
          residualArms hPF hp hMoment hμ I o i ω := by
      unfold crossing error
      field_simp
    rw [hcr]
    rw [← hLdef] at harms
    have ha := neg_abs_le (residualArms hPF hp hMoment hμ I o i ω)
    linarith

/-- **I5 from I1.** -/
theorem crossing_lower_of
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
    ∃ CN : StructuralConstant μ, ∀ (S : Schedule μ) (I : Run P p S),
      Closure.Improvement.Side I → ∀ (o : Fin 2) (i : ℤ), ∃ U : I.Ω → ℝ,
        Integrable U (I.Q F) ∧ (∀ ω, 0 ≤ U ω) ∧ (∫ ω, U ω ∂I.Q F) ≤ CN.at I * I.β ∧
        ∀ᵐ ω ∂I.Q F, -U ω ≤ crossing hPF hp hMoment hμ I o i ω * I.β := by
  obtain ⟨K, hK⟩ := hI1
  refine ⟨fun f H Cnet => 18 + 12 * K f H Cnet, fun S I hI o i => ?_⟩
  obtain ⟨U, h1, h2, h3, h4⟩ := crossing_lower_run hPF hp hMoment hμ I hI (K.at I) (hK S I hI) o i
  exact ⟨U, h1, h2, h3.trans_eq (by simp only [StructuralConstant.at]), h4⟩

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary
