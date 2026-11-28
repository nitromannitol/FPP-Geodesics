/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.PhasedAnalysis
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.Measurability
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.Integrability
public import AhlbergHoffman.Strict.R415.Recipes.Primary.Measurable
import Mathlib.Tactic

/-! # Measurability, product formula, integrability and mean of the phased gauge

These are the versions for the phased gauge of `Recipes.Integrator.measurable_gauge`,
`Recipes.Integrator.gauge_ae_projectedGauge`, `integrable_gauge` and of the formula for the mean
of the gauge. The only new point: the phased
registration `z` of a mesh and the phased reference are read from the sample, through finitely many
phase values (`Gauges.phase` of the label's copy and of the reference wall). Hence
* measurability and integrability go through selections by a finite index;
* the a.e. identification of the product kernels with conditional expectations is made for all
  (countably many) registrations at once, then evaluated at the actual registration;
* in the mean, the event `{phase of the label = b}` fixes the registration and is a phase event,
  so the two `Δ` terms have the same set integrals on it (`setIntegral_condExp`) and cancel.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts

open Integrator Recipes

/-! ### Selection by a finite index -/

theorem integrable_comp_fin {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {m : ℕ}
    {ph : Ω → Fin m} (hph : Measurable ph) {f : Fin m → Ω → ℝ} (hf : ∀ b, Integrable (f b) ν) :
    Integrable (fun ω => f (ph ω) ω) ν := by
  have he : (fun ω => f (ph ω) ω) = fun ω => ∑ b : Fin m, Set.indicator {ω | ph ω = b} (f b) ω := by
    funext ω
    rw [Finset.sum_eq_single (ph ω)]
    · exact (Set.indicator_of_mem (show ω ∈ {ω | ph ω = ph ω} from rfl) _).symm
    · intro b _ hb
      exact Set.indicator_of_notMem (fun h => hb h.symm) _
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [he]
  exact integrable_finsetSum _ fun b _ => (hf b).indicator (hph (measurableSet_singleton b))

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### The phase-dependent registration and reference -/

theorem measurable_displacement (I : Run P p S) (r : RoadCopy I.periods I.plan.phaseSize) :
    Measurable (Gauges.displacement I r) :=
  (measurable_of_countable (fun b : Fin (I.plan.phaseSize : ℕ) => Gauges.nominalOrigin I r +
    Gauges.offsetVector I (I.periods (Gauges.copyOrientation I r)) b)).comp
    (Gauges.measurable_phase I r)

theorem measurable_phasedRegistration (I : Run P p S) (a : Fin (I.plan.phaseSize : ℕ))
    (l : I.Λ) : Measurable (Closure.Improvement.phasedRegistration I a l) :=
  (measurable_of_countable (fun d : ℤ × ℤ =>
    ((⌈(Gauges.meshPoint I (labelWorld l)
        (toPlane (d + l.2.2.1 • I.periods (Gauges.copyOrientation I l.2.1)))).1 - 1/2⌉,
      ⌈(Gauges.meshPoint I (labelWorld l)
        (toPlane (d + l.2.2.1 • I.periods (Gauges.copyOrientation I l.2.1)))).2 -
          Gauges.phaseFraction I a - 1/2⌉) : ℤ × ℤ))).comp (measurable_displacement I l.2.1)

/-- The phased registration as a function of the label's phase. -/
def regOfPhase (I : Run P p S) (a : Fin (I.plan.phaseSize : ℕ)) (l : I.Λ)
    (b : Fin (I.plan.phaseSize : ℕ)) : ℤ × ℤ :=
  let x := Gauges.meshPoint I (labelWorld l) (toPlane (Gauges.nominalOrigin I l.2.1 +
      Gauges.offsetVector I (I.periods (Gauges.copyOrientation I l.2.1)) b +
      l.2.2.1 • I.periods (Gauges.copyOrientation I l.2.1)))
  (⌈x.1 - 1/2⌉, ⌈x.2 - Gauges.phaseFraction I a - 1/2⌉)

/-- The phased reference label as a function of the reference wall's phase. -/
def refOfPhase (I : Run P p S) (w : WorldKey) (a : Fin (I.plan.phaseSize : ℕ)) (z : ℤ × ℤ)
    (b : Fin (I.plan.phaseSize : ℕ)) : I.Λ :=
  (w, Gauges.wallCopy I w (z.1 + Gauges.absoluteStartColumn I w),
    ⌈(z.2 : ℝ) + Gauges.phaseFraction I a -
      (Gauges.meshPoint I w (toPlane (Gauges.nominalOrigin I
        (Gauges.wallCopy I w (z.1 + Gauges.absoluteStartColumn I w)) +
        Gauges.offsetVector I (I.periods (Gauges.copyOrientation I
          (Gauges.wallCopy I w (z.1 + Gauges.absoluteStartColumn I w)))) b))).2 - 1/2⌉, 0)

/-- The phase of a road copy is a phase observation. -/
theorem measurable_phase_phaseSigma (I : Run P p S) (r : RoadCopy I.periods I.plan.phaseSize) :
    Measurable[Fields.phaseSigma (I := I)] (Gauges.phase I r) := by
  by_cases h : r.1.2.2 = RoadKind.wall
  · have he : Gauges.phase I r = fun ω => ω (.inr (.inr (r.1.1, Gauges.copyOrigin I r))) := by
      funext ω
      simp only [Gauges.phase, h, ite_true]
      rfl
    rw [he]
    exact World.measurable_coordinate ⟨r.1.1, Gauges.copyOrigin I r, rfl⟩
  · have he : Gauges.phase I r = fun _ => ⟨0, I.plan.phaseSize.pos⟩ := by
      funext ω
      simp only [Gauges.phase, h, ite_false]
    rw [he]
    exact measurable_const

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-! ### Measurability -/

theorem measurable_kernel (I : Run P p S) (A : Set I.Coord) {f : I.Ω → ℝ} (hf : Measurable f) :
    Measurable (Access.signedKernel (I.Q F) A f) :=
  (Access.measurable_signedKernel _ A hf).mono (Access.coordinateObservation_le A) le_rfl

theorem measurable_referencePotential (I : Run P p S) (w : WorldKey)
    (a : Fin (I.plan.phaseSize : ℕ)) (z : ℤ × ℤ) :
    Measurable (fun ω =>
      Gauges.potential hPF hp hMoment hμ I (Closure.Improvement.phasedReference I w a z ω) ω) := by
  have hk : Measurable (fun ω => ⌈(z.2 : ℝ) + Gauges.phaseFraction I a -
      (Gauges.meshPoint I w (toPlane (Gauges.displacement I
        (Gauges.wallCopy I w (z.1 + Gauges.absoluteStartColumn I w)) ω))).2 - 1/2⌉) :=
    (measurable_of_countable (fun d : ℤ × ℤ => ⌈(z.2 : ℝ) + Gauges.phaseFraction I a -
      (Gauges.meshPoint I w (toPlane d)).2 - 1/2⌉)).comp (measurable_displacement I _)
  exact Recipes.Primary.measurable_select hk
    (F := fun k ω => Gauges.potential hPF hp hMoment hμ I
      (w, Gauges.wallCopy I w (z.1 + Gauges.absoluteStartColumn I w), k, 0) ω)
    (fun k => Recipes.Integrator.measurable_potential hPF hp hMoment hμ I _)

theorem integrable_referencePotential (I : Run P p S) (w : WorldKey)
    (a : Fin (I.plan.phaseSize : ℕ)) (z : ℤ × ℤ) :
    Integrable (fun ω =>
      Gauges.potential hPF hp hMoment hμ I (Closure.Improvement.phasedReference I w a z ω) ω)
      (I.Q F) :=
  integrable_comp_fin (Gauges.measurable_phase I _)
    (f := fun b ω => Gauges.potential hPF hp hMoment hμ I (refOfPhase I w a z b) ω)
    fun _ => Recipes.Integrator.integrable_potential hPF hp hMoment hμ I _

/-- **The phased gauge is measurable.** -/
theorem measurable_phasedGauge (I : Run P p S) (l : I.Λ) :
    Measurable (Closure.Improvement.phasedGauge hPF hp hMoment hμ I l) := by
  have hV := Recipes.Integrator.measurable_potential hPF hp hMoment hμ I
  unfold Closure.Improvement.phasedGauge
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro a _
  have key : ∀ z : ℤ × ℤ, Measurable (fun ω =>
      Access.signedKernel (I.Q F) (Fields.phaseCoordinates (I := I))
          (Gauges.potential hPF hp hMoment hμ I l) ω +
        Access.signedKernel (I.Q F)
          ({i | Gauges.cell I (labelWorld l) a i ∈
              Fields.square (Closure.Improvement.phasedRadius I) z} ∪
            Fields.phaseCoordinates (I := I))
          (fun ω' => Gauges.potential hPF hp hMoment hμ I l ω' -
            Gauges.potential hPF hp hMoment hμ I (Closure.Improvement.phasedReference I
              (labelWorld l) a (z + (4 * (Closure.Improvement.phasedRadius I : ℤ),
                4 * (Closure.Improvement.phasedRadius I : ℤ))) ω') ω') ω -
        Access.signedKernel (I.Q F) (Fields.phaseCoordinates (I := I))
          (fun ω' => Gauges.potential hPF hp hMoment hμ I l ω' -
            Gauges.potential hPF hp hMoment hμ I (Closure.Improvement.phasedReference I
              (labelWorld l) a (z + (4 * (Closure.Improvement.phasedRadius I : ℤ),
                4 * (Closure.Improvement.phasedRadius I : ℤ))) ω') ω') ω) := by
    intro z
    have hΔ := (hV l).sub (measurable_referencePotential hPF hp hMoment hμ I (labelWorld l) a
      (z + (4 * (Closure.Improvement.phasedRadius I : ℤ),
        4 * (Closure.Improvement.phasedRadius I : ℤ))))
    exact ((measurable_kernel I _ (hV l)).add (measurable_kernel I _ hΔ)).sub
      (measurable_kernel I _ hΔ)
  exact Recipes.Primary.measurable_select (measurable_phasedRegistration I a l) key

/-! ### The product formula is the conditional formula -/

/-- The increment to the reference of the mesh index `z` (as in the phased gauge). -/
def refIncrement (I : Run P p S) (l : I.Λ) (a : Fin (I.plan.phaseSize : ℕ)) (z : ℤ × ℤ) :
    I.Ω → ℝ :=
  fun ω' => Gauges.potential hPF hp hMoment hμ I l ω' -
    Gauges.potential hPF hp hMoment hμ I (Closure.Improvement.phasedReference I (labelWorld l) a
      (z + (4 * (Closure.Improvement.phasedRadius I : ℤ),
        4 * (Closure.Improvement.phasedRadius I : ℤ))) ω') ω'

theorem measurable_refIncrement (I : Run P p S) (l : I.Λ) (a : Fin (I.plan.phaseSize : ℕ))
    (z : ℤ × ℤ) : Measurable (refIncrement hPF hp hMoment hμ I l a z) :=
  (Recipes.Integrator.measurable_potential hPF hp hMoment hμ I l).sub
    (measurable_referencePotential hPF hp hMoment hμ I _ a _)

theorem integrable_refIncrement (I : Run P p S) (l : I.Λ) (a : Fin (I.plan.phaseSize : ℕ))
    (z : ℤ × ℤ) : Integrable (refIncrement hPF hp hMoment hμ I l a z) (I.Q F) :=
  (Recipes.Integrator.integrable_potential hPF hp hMoment hμ I l).sub
    (integrable_referencePotential hPF hp hMoment hμ I _ a _)

/-- The conditioning field of the window of mesh `a` at index `z`, with the phases. -/
abbrev windowSigma (I : Run P p S) (l : I.Λ) (a : Fin (I.plan.phaseSize : ℕ)) (z : ℤ × ℤ) :
    MeasurableSpace I.Ω :=
  World.observation {i | Gauges.cell I (labelWorld l) a i ∈
    Fields.square (Closure.Improvement.phasedRadius I) z} ⊔ Fields.phaseSigma (I := I)

/-- **The phased gauge agrees a.e. with its conditional formula.** -/
theorem phasedGauge_ae_projected (I : Run P p S) (l : I.Λ) :
    Closure.Improvement.phasedGauge hPF hp hMoment hμ I l =ᵐ[I.Q F]
      Closure.phasedProjectedGauge hPF hp hMoment hμ I l := by
  have hproj (A : Set I.Coord) (f : I.Ω → ℝ) (hfm : Measurable f)
      (hfi : Integrable f (I.Q F)) :
      Access.signedKernel (I.Q F) A f =ᵐ[I.Q F] (I.Q F)[f | World.observation A] :=
    Access.signedKernel_ae_condExp (World.coordinateLaw I.U I.periods I.plan.phaseSize F) A hfm hfi
  have hobs (A : Set I.Coord) : World.observation (A ∪ Fields.phaseCoordinates (I := I)) =
      World.observation A ⊔ Fields.phaseSigma (I := I) :=
    Access.coordinateObservation_union A _
  have hv := hproj (Fields.phaseCoordinates (I := I)) (Gauges.potential hPF hp hMoment hμ I l)
    (Recipes.Integrator.measurable_potential hPF hp hMoment hμ I l)
    (Recipes.Integrator.integrable_potential hPF hp hMoment hμ I l)
  have ht (a : Fin (I.plan.phaseSize : ℕ)) (z : ℤ × ℤ) :
      ∀ᵐ ω ∂I.Q F,
        Access.signedKernel (I.Q F) ({i | Gauges.cell I (labelWorld l) a i ∈
            Fields.square (Closure.Improvement.phasedRadius I) z} ∪ Fields.phaseCoordinates (I := I))
            (refIncrement hPF hp hMoment hμ I l a z) ω =
          (I.Q F)[refIncrement hPF hp hMoment hμ I l a z | windowSigma I l a z] ω ∧
        Access.signedKernel (I.Q F) (Fields.phaseCoordinates (I := I))
            (refIncrement hPF hp hMoment hμ I l a z) ω =
          (I.Q F)[refIncrement hPF hp hMoment hμ I l a z | Fields.phaseSigma (I := I)] ω := by
    have hd := hproj ({i | Gauges.cell I (labelWorld l) a i ∈
        Fields.square (Closure.Improvement.phasedRadius I) z} ∪ Fields.phaseCoordinates (I := I)) _
      (measurable_refIncrement hPF hp hMoment hμ I l a z)
      (integrable_refIncrement hPF hp hMoment hμ I l a z)
    rw [hobs] at hd
    have hd' := hproj (Fields.phaseCoordinates (I := I)) _
      (measurable_refIncrement hPF hp hMoment hμ I l a z)
      (integrable_refIncrement hPF hp hMoment hμ I l a z)
    filter_upwards [hd, hd'] with ω h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [hv, ae_all_iff.mpr fun a => ae_all_iff.mpr fun z => ht a z] with ω hv hω
  change (∑ a : Fin (I.plan.phaseSize : ℕ), _) / _ = (∑ a : Fin (I.plan.phaseSize : ℕ), _) / _
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨h1, h2⟩ := hω a (Closure.Improvement.phasedRegistration I a l ω)
  exact congrArg₂ (fun b c : ℝ => b - c) (congrArg₂ (· + ·) hv h1) h2

/-! ### Integrability and mean of the conditional formula -/

/-- The difference of the two conditional `Δ` terms at a fixed registration. -/
def condDiff (I : Run P p S) (l : I.Λ) (a : Fin (I.plan.phaseSize : ℕ)) (z : ℤ × ℤ) :
    I.Ω → ℝ :=
  fun ω => (I.Q F)[refIncrement hPF hp hMoment hμ I l a z | windowSigma I l a z] ω -
    (I.Q F)[refIncrement hPF hp hMoment hμ I l a z | Fields.phaseSigma (I := I)] ω

theorem projected_eq (I : Run P p S) (l : I.Λ) (ω : I.Ω) :
    Closure.phasedProjectedGauge hPF hp hMoment hμ I l ω =
      (∑ a : Fin (I.plan.phaseSize : ℕ),
        ((I.Q F)[Gauges.potential hPF hp hMoment hμ I l | Fields.phaseSigma (I := I)] ω +
          condDiff hPF hp hMoment hμ I l a
            (Closure.Improvement.phasedRegistration I a l ω) ω)) / (I.plan.phaseSize : ℝ) := by
  change (∑ a : Fin (I.plan.phaseSize : ℕ), _) / _ = (∑ a : Fin (I.plan.phaseSize : ℕ), _) / _
  congr 1
  exact Finset.sum_congr rfl fun a _ => add_sub_assoc _ _ _

theorem integrable_condDiff_sel (I : Run P p S) (l : I.Λ) (a : Fin (I.plan.phaseSize : ℕ)) :
    Integrable (fun ω => condDiff hPF hp hMoment hμ I l a
      (Closure.Improvement.phasedRegistration I a l ω) ω) (I.Q F) :=
  integrable_comp_fin (Gauges.measurable_phase I l.2.1)
    (f := fun b => condDiff hPF hp hMoment hμ I l a (regOfPhase I a l b))
    fun _ => integrable_condExp.sub integrable_condExp

/-- The conditional formula is integrable. -/
theorem integrable_phasedProjectedGauge (I : Run P p S) (l : I.Λ) :
    Integrable (Closure.phasedProjectedGauge hPF hp hMoment hμ I l) (I.Q F) := by
  have h : Integrable (fun ω => (∑ a : Fin (I.plan.phaseSize : ℕ),
      ((I.Q F)[Gauges.potential hPF hp hMoment hμ I l | Fields.phaseSigma (I := I)] ω +
        condDiff hPF hp hMoment hμ I l a
          (Closure.Improvement.phasedRegistration I a l ω) ω)) / (I.plan.phaseSize : ℝ)) (I.Q F) :=
    (integrable_finsetSum _ fun a _ =>
      integrable_condExp.add (integrable_condDiff_sel hPF hp hMoment hμ I l a)).div_const _
  exact h.congr (Filter.Eventually.of_forall fun ω => (projected_eq hPF hp hMoment hμ I l ω).symm)

/-- **The two `Δ` terms cancel in mean**: on each phase event the registration is fixed, and the
event is measurable for both conditioning fields. -/
theorem integral_condDiff_sel (I : Run P p S) (l : I.Λ) (a : Fin (I.plan.phaseSize : ℕ)) :
    ∫ ω, condDiff hPF hp hMoment hμ I l a (Closure.Improvement.phasedRegistration I a l ω) ω
      ∂I.Q F = 0 := by
  have hphase : Fields.phaseSigma (I := I) ≤ (MeasurableSpace.pi : MeasurableSpace I.Ω) :=
    Recipes.Integrator.observation_le I _
  have hE (b : Fin (I.plan.phaseSize : ℕ)) :
      MeasurableSet[Fields.phaseSigma (I := I)] {ω | Gauges.phase I l.2.1 ω = b} :=
    measurable_phase_phaseSigma I l.2.1 (measurableSet_singleton b)
  have he : (fun ω => condDiff hPF hp hMoment hμ I l a
        (Closure.Improvement.phasedRegistration I a l ω) ω) =
      fun ω => ∑ b : Fin (I.plan.phaseSize : ℕ),
        Set.indicator {ω | Gauges.phase I l.2.1 ω = b}
          (condDiff hPF hp hMoment hμ I l a (regOfPhase I a l b)) ω := by
    funext ω
    rw [Finset.sum_eq_single (Gauges.phase I l.2.1 ω)]
    · exact (Set.indicator_of_mem
        (show ω ∈ {ω | Gauges.phase I l.2.1 ω = Gauges.phase I l.2.1 ω} from rfl) _).symm
    · intro b _ hb
      exact Set.indicator_of_notMem (fun h => hb h.symm) _
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [he, integral_finsetSum]
  · refine Finset.sum_eq_zero fun b _ => ?_
    have hEm : MeasurableSet {ω | Gauges.phase I l.2.1 ω = b} := hphase _ (hE b)
    have hW : windowSigma I l a (regOfPhase I a l b) ≤ (MeasurableSpace.pi : MeasurableSpace I.Ω) :=
      sup_le (Recipes.Integrator.observation_le I _) hphase
    have hEW : MeasurableSet[windowSigma I l a (regOfPhase I a l b)]
        {ω | Gauges.phase I l.2.1 ω = b} := le_sup_right (a := World.observation _) _ (hE b)
    rw [integral_indicator hEm]
    unfold condDiff
    rw [integral_sub integrable_condExp.integrableOn integrable_condExp.integrableOn,
      setIntegral_condExp hW (integrable_refIncrement hPF hp hMoment hμ I l a _) hEW,
      setIntegral_condExp hphase (integrable_refIncrement hPF hp hMoment hμ I l a _) (hE b),
      sub_self]
  · intro b _
    exact (integrable_condExp.sub integrable_condExp).indicator
      (hphase _ (hE b))

/-- **The conditional formula has the mean of the potential.** -/
theorem integral_phasedProjectedGauge (I : Run P p S) (l : I.Λ) :
    ∫ ω, Closure.phasedProjectedGauge hPF hp hMoment hμ I l ω ∂I.Q F =
      ∫ ω, Gauges.potential hPF hp hMoment hμ I l ω ∂I.Q F := by
  have hphase : Fields.phaseSigma (I := I) ≤ (MeasurableSpace.pi : MeasurableSpace I.Ω) :=
    Recipes.Integrator.observation_le I _
  rw [integral_congr_ae (Filter.Eventually.of_forall fun ω =>
    projected_eq hPF hp hMoment hμ I l ω), integral_div, integral_finsetSum]
  · have hterm (a : Fin (I.plan.phaseSize : ℕ)) :
        ∫ ω, ((I.Q F)[Gauges.potential hPF hp hMoment hμ I l | Fields.phaseSigma (I := I)] ω +
          condDiff hPF hp hMoment hμ I l a
            (Closure.Improvement.phasedRegistration I a l ω) ω) ∂I.Q F =
          ∫ ω, Gauges.potential hPF hp hMoment hμ I l ω ∂I.Q F := by
      rw [integral_add integrable_condExp (integrable_condDiff_sel hPF hp hMoment hμ I l a),
        integral_condExp hphase, integral_condDiff_sel hPF hp hMoment hμ I l a, add_zero]
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (by exact_mod_cast I.plan.phaseSize.ne_zero)
  · intro a _
    exact integrable_condExp.add (integrable_condDiff_sel hPF hp hMoment hμ I l a)

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts
