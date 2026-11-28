/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.Tracking
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.PreservedPeriods
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.PhaseAverage

/-! # The corrected periods of every label road

Write `C_k = Q(k,k+1) − g_{k+1} + g_k`; additivity and nonnegativity of the defect give
`E|C_k| ≤ Cβ`.

For the road of copy `c` labeled in world `w`, with `V_k` the calibration potential at marked cut
`k` (`Gauges.potential` of the label `(w, c, k, 0)`) and `D_k` the calibration defect of the
complete period at the road's actual phase,
`C_k = D_k − [(g_{k+1} − g_k) − (V_{k+1} − V_k)]` (the raw cost is the defect plus the potential
increment). The defect is nonnegative and, at every fixed phase, has mean at most `β`
(`LocalComparison.phasePeriodDefect_moments`); it reads only spatial coordinates
(`LocalComparison.spatialMeasurable_phasePeriodDefect`), which are independent of the phase that
selects it, so its mean at the actual phase is still at most `β`
(`LocalComparison.integral_phase_choice_le`). The labels of consecutive marked cuts are phased
neighbours in every offset mesh (their phased nominal points differ by one period), so the label
comparison bounds the second term by `Kβ`. Hence `Cg = 1 + K`.

The label comparison enters only as the explicit premise `hI1` (its exact statement). The conclusion
spells out `labelPeriodCost` of `Closure/Improvement/Primary.lean`; it agrees with it definitionally.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary

open Integrator Recipes Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Consecutive marked cuts are phased neighbours -/

theorem fin_two_eq_or_transverse (a b : Fin 2) : a = b ∨ a = Gauges.transverse b := by
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  simp only [Gauges.transverse, Fin.mk.injEq]
  omega

theorem transverse_ne_self (o : Fin 2) : Gauges.transverse o ≠ o := by
  rcases o with ⟨o, ho⟩
  simp only [Gauges.transverse, ne_eq, Fin.mk.injEq]
  omega

theorem abFrame_improvedDirection (I : Run P p S) (o : Fin 2) :
    abFrame I.plan.g (improvedDirection I o) = Pi.single o 1 := by
  fin_cases o
  · simp only [improvedDirection, Fin.zero_eta, ↓reduceIte, abFrame_directionA]
  · simp only [improvedDirection, Fin.mk_one, one_ne_zero, ↓reduceIte, abFrame_directionB]

/-- Translating a point by one period of orientation `o'` moves its mesh point by one unit in the
coordinate of `o'`. -/
theorem meshPoint_add_periods (I : Run P p S) (w : WorldKey) (x : Plane) (o' : Fin 2) :
    Gauges.meshPoint I w (x + toPlane (I.periods o')) =
      ((Gauges.meshPoint I w x).1 + (Pi.single o' (1 : ℝ) : Fin 2 → ℝ) (Gauges.orientation w),
        (Gauges.meshPoint I w x).2 +
          (Pi.single o' (1 : ℝ) : Fin 2 → ℝ) (Gauges.transverse (Gauges.orientation w))) := by
  have hn : (I.n : ℝ) ≠ 0 := by
    have := I.n.pos
    positivity
  have hp : abFrame I.plan.g ((1 / (I.n : ℝ)) • toPlane (I.periods o')) = Pi.single o' 1 := by
    rw [toPlane_periods, smul_smul, map_smul, abFrame_improvedDirection,
      show 1 / (I.n : ℝ) * (I.n : ℝ) = 1 by field_simp, one_smul]
  have hx : x + toPlane (I.periods o') - toPlane (Gauges.origin w) =
      (x - toPlane (Gauges.origin w)) + toPlane (I.periods o') := by abel
  simp only [Gauges.meshPoint, hx, smul_add, map_add, hp, Pi.add_apply]

/-- The labels of marked cuts `k` and `k + 1` of one road copy in one world are neighbours in
every offset mesh, at every sample. -/
theorem phasedRegistration_succ (I : Run P p S) (w : WorldKey)
    (c : RoadCopy I.periods I.plan.phaseSize) (k : ℤ) (a : Fin (I.plan.phaseSize : ℕ))
    (ω : I.Ω) :
    |(phasedRegistration I a (w, c, k, 0) ω).1 - (phasedRegistration I a (w, c, k + 1, 0) ω).1| +
      |(phasedRegistration I a (w, c, k, 0) ω).2 -
        (phasedRegistration I a (w, c, k + 1, 0) ω).2| ≤ 1 := by
  have hx : phasedNominalPoint I (w, c, k + 1, 0) ω =
      phasedNominalPoint I (w, c, k, 0) ω + toPlane (I.periods (Gauges.copyOrientation I c)) := by
    unfold phasedNominalPoint
    rw [add_smul, one_smul, ← add_assoc, R418.toPlane_add]
  have hm := meshPoint_add_periods I w (phasedNominalPoint I (w, c, k, 0) ω)
    (Gauges.copyOrientation I c)
  unfold phasedRegistration
  change |⌈(Gauges.meshPoint I w (phasedNominalPoint I (w, c, k, 0) ω)).1 - 1 / 2⌉ -
      ⌈(Gauges.meshPoint I w (phasedNominalPoint I (w, c, k + 1, 0) ω)).1 - 1 / 2⌉| +
    |⌈(Gauges.meshPoint I w (phasedNominalPoint I (w, c, k, 0) ω)).2 -
        Gauges.phaseFraction I a - 1 / 2⌉ -
      ⌈(Gauges.meshPoint I w (phasedNominalPoint I (w, c, k + 1, 0) ω)).2 -
        Gauges.phaseFraction I a - 1 / 2⌉| ≤ 1
  rw [hx, hm]
  set m := Gauges.meshPoint I w (phasedNominalPoint I (w, c, k, 0) ω)
  rcases fin_two_eq_or_transverse (Gauges.copyOrientation I c) (Gauges.orientation w) with h | h
  · rw [h, Pi.single_eq_same, Pi.single_eq_of_ne (transverse_ne_self _), add_zero,
      show m.1 + 1 - 1 / 2 = (m.1 - 1 / 2) + 1 by ring, Int.ceil_add_one]
    simp
  · rw [h, Pi.single_eq_same, Pi.single_eq_of_ne (transverse_ne_self _).symm, add_zero,
      show m.2 + 1 - Gauges.phaseFraction I a - 1 / 2 =
        (m.2 - Gauges.phaseFraction I a - 1 / 2) + 1 by ring, Int.ceil_add_one]
    simp

/-! ### I2 from I1 -/

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The calibration potential of the label of marked cut `j`. -/
theorem potential_cut (I : Run P p S) (w : WorldKey) (c : RoadCopy I.periods I.plan.phaseSize)
    (j : ℤ) (ω : I.Ω) :
    Gauges.potential hPF hp hMoment hμ I (w, c, j, 0) ω =
      Roads.occurrencePotential (Gauges.calibration hPF hp hMoment hμ I.f)
          (Gauges.environment I w ω) (Gauges.road I w c ω)
          (cutParameter (Gauges.road I w c ω) j) -
        I.f.h (walkPoint (Gauges.road I w c ω) (cutParameter (Gauges.road I w c ω) j)) := by
  unfold Gauges.potential Gauges.anchor
  rw [Gauges.anchorParameter_zero, Roads.graphPotential_walkPointGraph]
  rfl

/-- The corrected period is the period defect at the actual phase minus the gauge-versus-potential
increment. -/
theorem correctedPeriod_eq_defect (I : Run P p S) (w : WorldKey)
    (c : RoadCopy I.periods I.plan.phaseSize) (k : ℤ) (ω : I.Ω) :
    P2.correctedPeriod I.f.h (Gauges.environment I w ω) (Gauges.road I w c ω)
        (fun k => phasedGauge hPF hp hMoment hμ I (w, c, k, 0) ω) k =
      Recipes.Integrator.LocalComparison.phasePeriodDefect hPF hp hMoment hμ I w c
          (Gauges.phase I c ω) k ω -
        (phasedGauge hPF hp hMoment hμ I (w, c, k + 1, 0) ω -
            phasedGauge hPF hp hMoment hμ I (w, c, k, 0) ω -
          (Gauges.potential hPF hp hMoment hμ I (w, c, k + 1, 0) ω -
            Gauges.potential hPF hp hMoment hμ I (w, c, k, 0) ω)) := by
  have hle : cutParameter (Gauges.road I w c ω) (k : ℝ) ≤
      cutParameter (Gauges.road I w c ω) ((k : ℝ) + 1) :=
    Roads.monotone_cutParameter _ (by linarith)
  have hD : Recipes.Integrator.LocalComparison.phasePeriodDefect hPF hp hMoment hμ I w c
      (Gauges.phase I c ω) k ω =
      Roads.intervalDefect (Gauges.calibration hPF hp hMoment hμ I.f) (Gauges.environment I w ω)
        (Gauges.road I w c ω) (cutParameter (Gauges.road I w c ω) k)
        (cutParameter (Gauges.road I w c ω) ((k : ℝ) + 1)) := rfl
  rw [hD, potential_cut, potential_cut]
  unfold P2.correctedPeriod Roads.intervalDefect
  rw [P2.rawOccurrenceCost_eq _ _ _ hle, map_sub]
  push_cast
  ring

/-- The calibration defect of a complete period of a label road, at the road's actual phase:
integrable, mean at most `β`, nonnegative almost surely. -/
theorem actualDefect_bound (I : Run P p S) (hI : Closure.Improvement.Side I) (w : WorldKey)
    (c : RoadCopy I.periods I.plan.phaseSize) (k : ℤ) :
    Integrable (fun ω => Recipes.Integrator.LocalComparison.phasePeriodDefect
      hPF hp hMoment hμ I w c (Gauges.phase I c ω) k ω) (I.Q F) ∧
    (∫ ω, Recipes.Integrator.LocalComparison.phasePeriodDefect
      hPF hp hMoment hμ I w c (Gauges.phase I c ω) k ω ∂I.Q F) ≤ I.β ∧
    ∀ᵐ ω ∂I.Q F, 0 ≤ Recipes.Integrator.LocalComparison.phasePeriodDefect
      hPF hp hMoment hμ I w c (Gauges.phase I c ω) k ω := by
  have hdiv := hI.local_side.divisible
  refine ⟨Recipes.Integrator.LocalComparison.integrable_phase_choice I (Gauges.phase I c)
      (Recipes.Integrator.LocalComparison.phaseMeasurable_phase I c)
      (fun a => Recipes.Integrator.LocalComparison.phasePeriodDefect hPF hp hMoment hμ I w c a k)
      (fun a => (Recipes.Integrator.LocalComparison.phasePeriodDefect_moments hPF hp hMoment hμ I
        hdiv w c a k).1),
    Recipes.Integrator.LocalComparison.integral_phase_choice_le I (Gauges.phase I c)
      (Recipes.Integrator.LocalComparison.phaseMeasurable_phase I c)
      (fun a => Recipes.Integrator.LocalComparison.phasePeriodDefect hPF hp hMoment hμ I w c a k)
      (fun a => Recipes.Integrator.LocalComparison.spatialMeasurable_phasePeriodDefect
        hPF hp hMoment hμ I w c a k)
      (fun a => (Recipes.Integrator.LocalComparison.phasePeriodDefect_moments hPF hp hMoment hμ I
        hdiv w c a k).1)
      (fun a => (Recipes.Integrator.LocalComparison.phasePeriodDefect_moments hPF hp hMoment hμ I
        hdiv w c a k).2), ?_⟩
  have hall : ∀ᵐ ω ∂I.Q F, ∀ (a : Fin (I.plan.phaseSize : ℕ)) (k : ℤ),
      0 ≤ Recipes.Integrator.LocalComparison.phasePeriodDefect hPF hp hMoment hμ I w c a k ω :=
    ae_all_iff.mpr fun a =>
      Recipes.Integrator.LocalComparison.ae_phasePeriodDefect_nonneg hPF hp hMoment hμ I w c a
  filter_upwards [hall] with ω hω
  exact hω _ k

/-- **I2 at one run.** If the labels of one world that are phased neighbours have gauge
increments within `Kc β` of their potential increments in `L¹` (I1 at this run), then every
corrected marked period of every labeled road copy has `L¹` norm at most `(1 + Kc) β`. -/
theorem labelPeriod_bound_run (I : Run P p S) (hI : Closure.Improvement.Side I) (Kc : ℝ)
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
    (w : WorldKey) (c : RoadCopy I.periods I.plan.phaseSize) (k : ℤ) :
    Integrable (fun ω => P2.correctedPeriod I.f.h (Gauges.environment I w ω)
      (Gauges.road I w c ω) (fun k => phasedGauge hPF hp hMoment hμ I (w, c, k, 0) ω) k)
      (I.Q F) ∧
    (∫ ω, |P2.correctedPeriod I.f.h (Gauges.environment I w ω) (Gauges.road I w c ω)
      (fun k => phasedGauge hPF hp hMoment hμ I (w, c, k, 0) ω) k| ∂I.Q F) ≤
      (1 + Kc) * I.β := by
  obtain ⟨hEint, hEle⟩ := hK (w, c, k, 0) (w, c, k + 1, 0) rfl
    (fun a ω => phasedRegistration_succ I w c k a ω)
  obtain ⟨hDint, hDle, hDnn⟩ := actualDefect_bound hPF hp hMoment hμ I hI w c k
  have hCint : Integrable (fun ω => P2.correctedPeriod I.f.h (Gauges.environment I w ω)
      (Gauges.road I w c ω) (fun k => phasedGauge hPF hp hMoment hμ I (w, c, k, 0) ω) k)
      (I.Q F) :=
    (hDint.sub hEint).congr (Filter.Eventually.of_forall fun ω =>
      (correctedPeriod_eq_defect hPF hp hMoment hμ I w c k ω).symm)
  refine ⟨hCint, ?_⟩
  have habs : ∀ᵐ ω ∂I.Q F,
      |P2.correctedPeriod I.f.h (Gauges.environment I w ω) (Gauges.road I w c ω)
          (fun k => phasedGauge hPF hp hMoment hμ I (w, c, k, 0) ω) k| ≤
        Recipes.Integrator.LocalComparison.phasePeriodDefect hPF hp hMoment hμ I w c
          (Gauges.phase I c ω) k ω +
        |phasedGauge hPF hp hMoment hμ I (w, c, k + 1, 0) ω -
            phasedGauge hPF hp hMoment hμ I (w, c, k, 0) ω -
          (Gauges.potential hPF hp hMoment hμ I (w, c, k + 1, 0) ω -
            Gauges.potential hPF hp hMoment hμ I (w, c, k, 0) ω)| := by
    filter_upwards [hDnn] with ω hω
    rw [correctedPeriod_eq_defect]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hω]
  calc (∫ ω, |P2.correctedPeriod I.f.h (Gauges.environment I w ω) (Gauges.road I w c ω)
          (fun k => phasedGauge hPF hp hMoment hμ I (w, c, k, 0) ω) k| ∂I.Q F)
      ≤ ∫ ω, (Recipes.Integrator.LocalComparison.phasePeriodDefect hPF hp hMoment hμ I w c
          (Gauges.phase I c ω) k ω +
        |phasedGauge hPF hp hMoment hμ I (w, c, k + 1, 0) ω -
            phasedGauge hPF hp hMoment hμ I (w, c, k, 0) ω -
          (Gauges.potential hPF hp hMoment hμ I (w, c, k + 1, 0) ω -
            Gauges.potential hPF hp hMoment hμ I (w, c, k, 0) ω)|) ∂I.Q F :=
        integral_mono_ae hCint.abs (hDint.add hEint.abs) habs
    _ = (∫ ω, Recipes.Integrator.LocalComparison.phasePeriodDefect hPF hp hMoment hμ I w c
          (Gauges.phase I c ω) k ω ∂I.Q F) +
        ∫ ω, |phasedGauge hPF hp hMoment hμ I (w, c, k + 1, 0) ω -
            phasedGauge hPF hp hMoment hμ I (w, c, k, 0) ω -
          (Gauges.potential hPF hp hMoment hμ I (w, c, k + 1, 0) ω -
            Gauges.potential hPF hp hMoment hμ I (w, c, k, 0) ω)| ∂I.Q F :=
        integral_add hDint hEint.abs
    _ ≤ I.β + Kc * I.β := add_le_add hDle hEle
    _ = (1 + Kc) * I.β := by ring

/-- **I2 from I1.** Every corrected marked period of every labeled road copy has `L¹` norm at
most `(1 + K) β`, where `K` is I1's constant. -/
theorem labelPeriod_bound_of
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
    ∃ Cg : StructuralConstant μ, ∀ (S : Schedule μ) (I : Run P p S),
      Closure.Improvement.Side I → ∀ (w : WorldKey) (c : RoadCopy I.periods I.plan.phaseSize)
        (k : ℤ),
        Integrable (fun ω => P2.correctedPeriod I.f.h (Gauges.environment I w ω)
          (Gauges.road I w c ω) (fun k => phasedGauge hPF hp hMoment hμ I (w, c, k, 0) ω) k)
          (I.Q F) ∧
        (∫ ω, |P2.correctedPeriod I.f.h (Gauges.environment I w ω) (Gauges.road I w c ω)
          (fun k => phasedGauge hPF hp hMoment hμ I (w, c, k, 0) ω) k| ∂I.Q F) ≤
          Cg.at I * I.β := by
  obtain ⟨K, hK⟩ := hI1
  refine ⟨fun f H Cnet => 1 + K f H Cnet, fun S I hI w c k => ?_⟩
  have h := labelPeriod_bound_run hPF hp hMoment hμ I hI (K.at I) (hK S I hI) w c k
  exact ⟨h.1, h.2.trans_eq (by simp only [StructuralConstant.at])⟩

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary
