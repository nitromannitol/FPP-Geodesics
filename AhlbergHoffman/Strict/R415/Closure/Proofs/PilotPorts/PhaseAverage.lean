/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts.GaugeLocality
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.PhaseAverage
import Mathlib.Tactic

/-! # Phase averaging of the fixed-phase gauge increment

This is the phased version of the phase choice in `Recipes.Integrator.LocalComparison.localComparisonInputs`. The
phased gauge reads the spatial inputs and the phases on its finite key set `phasedPhaseKeys`;
the potential reads the spatial inputs and the label's own phase. So the increment of two labels
is, at every sample, its template at the sample's phases on the union of the two key sets. Each
template depends on the spatial inputs only; the finite phase choice of
`LocalComparison.integral_phase_choice_le` then averages the fixed-phase bounds. No independence
between phase values is used.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts

open Integrator Recipes

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The phased gauge reads the spatial inputs and the phases on its finite key set only. -/
theorem phasedGauge_dependsOn_keys (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (l : I.Λ) :
    Access.DependsOn I (Closure.Improvement.phasedGauge hPF hp hMoment hμ I l)
      (Access.spatialSet I ∪ Access.phaseCoord I '' (Closure.phasedPhaseKeys I l : Set _)) := by
  intro x y hxy
  have hkey (k) (hk : k ∈ Closure.phasedPhaseKeys I l) :
      x (Access.phaseCoord I k) = y (Access.phaseCoord I k) :=
    hxy _ (Or.inr ⟨k, hk, rfl⟩)
  have hΦsp (i : I.Coord) (hi : i ∈ Fields.phaseCoordinates (I := I))
      (hsp : i ∈ Access.spatialSet I) : False := by
    obtain ⟨w, z, rfl⟩ := hi
    exact hsp (w, z) rfl
  have hv : Access.signedKernel (I.Q F) (Fields.phaseCoordinates (I := I))
        (Gauges.potential hPF hp hMoment hμ I l) x =
      Access.signedKernel (I.Q F) (Fields.phaseCoordinates (I := I))
        (Gauges.potential hPF hp hMoment hμ I l) y := by
    refine Access.signedKernel_dependsOn _ _ _ (Gauges.potential_dependsOn hPF hp hMoment hμ I l)
      x y fun i hi => ?_
    rcases hi.2 with hsp | hph
    · exact (hΦsp i hi.1 hsp).elim
    · rw [Set.mem_singleton_iff] at hph
      subst hph
      exact hkey _ (own_mem_phasedPhaseKeys I l)
  unfold Closure.Improvement.phasedGauge
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have hreg := phasedRegistration_eq_of_key I a l x y (hkey _ (own_mem_phasedPhaseKeys I l))
  have hrefkey := ref_mem_phasedPhaseKeys I hdiv a l x
  simp only []
  rw [← hreg]
  generalize Closure.Improvement.phasedRegistration I a l x = z at hrefkey ⊢
  have hd (A : Set I.Coord) :
      Access.signedKernel (I.Q F) A (refIncrement hPF hp hMoment hμ I l a z) x =
        Access.signedKernel (I.Q F) A (refIncrement hPF hp hMoment hμ I l a z) y := by
    refine Access.signedKernel_dependsOn _ A _ (refIncrement_dependsOn hPF hp hMoment hμ I l a z)
      x y fun i hi => ?_
    rcases hi.2 with hsp | hph
    · exact hxy i (Or.inl hsp)
    · rcases hph with rfl | hph
      · exact hkey _ (own_mem_phasedPhaseKeys I l)
      · rw [Set.mem_singleton_iff] at hph
        subst hph
        exact hkey _ hrefkey
  exact congrArg₂ (fun b c : ℝ => b - c) (congrArg₂ (· + ·) hv (hd _)) (hd _)

/-- The phase keys read by the increment of two labels. -/
def pairPhaseKeys (I : Run P p S) (l l' : I.Λ) : Finset (WorldKey × (ℤ × ℤ)) :=
  Closure.phasedPhaseKeys I l ∪ Closure.phasedPhaseKeys I l'

/-- The gauge-minus-potential increment of two labels. -/
def gaugeIncrement (I : Run P p S) (l l' : I.Λ) (ω : I.Ω) : ℝ :=
  Closure.Improvement.phasedGauge hPF hp hMoment hμ I l' ω -
      Closure.Improvement.phasedGauge hPF hp hMoment hμ I l ω -
    (Gauges.potential hPF hp hMoment hμ I l' ω - Gauges.potential hPF hp hMoment hμ I l ω)

theorem measurable_gaugeIncrement (I : Run P p S) (l l' : I.Λ) :
    Measurable (gaugeIncrement hPF hp hMoment hμ I l l') :=
  ((measurable_phasedGauge hPF hp hMoment hμ I l').sub
      (measurable_phasedGauge hPF hp hMoment hμ I l)).sub
    ((Recipes.Integrator.measurable_potential hPF hp hMoment hμ I l').sub
      (Recipes.Integrator.measurable_potential hPF hp hMoment hμ I l))

theorem phasedGauge_dependsOn_pair (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (l l₁ l₂ : I.Λ)
    (hl : Closure.phasedPhaseKeys I l ⊆ pairPhaseKeys I l₁ l₂) :
    Access.DependsOn I (Closure.Improvement.phasedGauge hPF hp hMoment hμ I l)
      (Set.univ ∩ Access.spatialSet I ∪ Access.phaseCoord I '' (pairPhaseKeys I l₁ l₂ : Set _)) :=
  dependsOn_mono I (phasedGauge_dependsOn_keys hPF hp hMoment hμ I hdiv l) (by
    rintro i (hi | ⟨k, hk, rfl⟩)
    · exact Or.inl ⟨Set.mem_univ _, hi⟩
    · exact Or.inr ⟨k, hl hk, rfl⟩)

theorem potential_dependsOn_pair (I : Run P p S) (l l₁ l₂ : I.Λ)
    (hl : Closure.phasedPhaseKeys I l ⊆ pairPhaseKeys I l₁ l₂) :
    Access.DependsOn I (Gauges.potential hPF hp hMoment hμ I l)
      (Set.univ ∩ Access.spatialSet I ∪ Access.phaseCoord I '' (pairPhaseKeys I l₁ l₂ : Set _)) :=
  dependsOn_mono I (Gauges.potential_dependsOn hPF hp hMoment hμ I l) (by
    rintro i (hi | hi)
    · exact Or.inl ⟨Set.mem_univ _, hi⟩
    · rw [Set.mem_singleton_iff] at hi
      subst hi
      exact Or.inr ⟨_, hl (own_mem_phasedPhaseKeys I l), rfl⟩)

/-- The increment reads the spatial inputs and the phases on the pair's key set only. -/
theorem gaugeIncrement_dependsOn (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (l l' : I.Λ) :
    Access.DependsOn I (gaugeIncrement hPF hp hMoment hμ I l l')
      (Set.univ ∩ Access.spatialSet I ∪ Access.phaseCoord I '' (pairPhaseKeys I l l' : Set _)) := by
  have h₁ : Closure.phasedPhaseKeys I l ⊆ pairPhaseKeys I l l' := Finset.subset_union_left
  have h₂ : Closure.phasedPhaseKeys I l' ⊆ pairPhaseKeys I l l' := Finset.subset_union_right
  intro x y hxy
  unfold gaugeIncrement
  rw [phasedGauge_dependsOn_pair hPF hp hMoment hμ I hdiv l' l l' h₂ x y hxy,
    phasedGauge_dependsOn_pair hPF hp hMoment hμ I hdiv l l l' h₁ x y hxy,
    potential_dependsOn_pair hPF hp hMoment hμ I l' l l' h₂ x y hxy,
    potential_dependsOn_pair hPF hp hMoment hμ I l l l' h₁ x y hxy]

/-- The sample's phases on the pair's key set. -/
def pairPhases (I : Run P p S) (l l' : I.Λ) (ω : I.Ω) :
    pairPhaseKeys I l l' → Fin (I.plan.phaseSize : ℕ) :=
  fun k => Access.phaseValue I ω k.1

theorem phaseMeasurable_pairPhases (I : Run P p S) (l l' : I.Λ) :
    Measurable[Fields.phaseSigma (I := I)] (pairPhases I l l') :=
  @Measurable.of_eval _ _ _ (Fields.phaseSigma (I := I)) _ _ fun k =>
    World.measurable_coordinate ⟨k.1.1, k.1.2, rfl⟩

theorem gaugeIncrement_eq_template (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (l l' : I.Λ) (ω : I.Ω) :
    gaugeIncrement hPF hp hMoment hμ I l l'
        (Access.withPhases I (Access.extendTemplate I (pairPhaseKeys I l l')
          (pairPhases I l l' ω)) ω) =
      gaugeIncrement hPF hp hMoment hμ I l l' ω :=
  Access.eq_withPhases_of_agree I (gaugeIncrement_dependsOn hPF hp hMoment hμ I hdiv l l') _ ω
    fun k hk => by simp only [Access.extendTemplate, Finset.mem_coe.1 hk, dite_true, pairPhases]

/-- A template of the absolute increment is measurable for the spatial inputs. -/
theorem spatialMeasurable_template (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (l l' : I.Λ)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) :
    Measurable[Recipes.Integrator.LocalComparison.spatialSigma I]
      (fun ω => |gaugeIncrement hPF hp hMoment hμ I l l' (Access.withPhases I π ω)|) := by
  have hdep := Access.dependsOn_withPhases I (gaugeIncrement_dependsOn hPF hp hMoment hμ I hdiv l l') π
  have hdep' : Access.DependsOn I
      (fun ω => |gaugeIncrement hPF hp hMoment hμ I l l' (Access.withPhases I π ω)|)
      (Recipes.Integrator.LocalComparison.spatialCoordinates I) := by
    intro x y hxy
    refine congrArg abs (hdep x y fun i hi => hxy i ?_)
    rcases i with e | r | k
    · trivial
    · trivial
    · exact hi.2 k rfl
  exact Access.measurable_observation_of_dependsOn I
    (continuous_abs.measurable.comp
      ((measurable_gaugeIncrement hPF hp hMoment hμ I l l').comp (Access.measurable_withPhases I π)))
    hdep' (Classical.choice (nonempty_of_isProbabilityMeasure (I.Q F)))

/-- **Phase averaging of the fixed-phase increment bounds.** -/
theorem phase_average_increment (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (l l' : I.Λ) {K : ℝ}
    (hfix : ∀ π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ),
      Integrable (fun ω => gaugeIncrement hPF hp hMoment hμ I l l' (Access.withPhases I π ω))
        (I.Q F) ∧
      (∫ ω, |gaugeIncrement hPF hp hMoment hμ I l l' (Access.withPhases I π ω)| ∂I.Q F) ≤ K) :
    Integrable (gaugeIncrement hPF hp hMoment hμ I l l') (I.Q F) ∧
      (∫ ω, |gaugeIncrement hPF hp hMoment hμ I l l' ω| ∂I.Q F) ≤ K := by
  let π : (pairPhaseKeys I l l' → Fin (I.plan.phaseSize : ℕ)) →
      WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ) :=
    Access.extendTemplate I (pairPhaseKeys I l l')
  have hq := phaseMeasurable_pairPhases I l l'
  have heq (ω : I.Ω) := gaugeIncrement_eq_template hPF hp hMoment hμ I hdiv l l' ω
  constructor
  · have h := Recipes.Integrator.LocalComparison.integrable_phase_choice I (pairPhases I l l') hq
      (fun t ω => gaugeIncrement hPF hp hMoment hμ I l l' (Access.withPhases I (π t) ω))
      (fun t => (hfix (π t)).1)
    exact h.congr (Filter.Eventually.of_forall heq)
  · have h := Recipes.Integrator.LocalComparison.integral_phase_choice_le I (pairPhases I l l') hq
      (fun t ω => |gaugeIncrement hPF hp hMoment hμ I l l' (Access.withPhases I (π t) ω)|)
      (fun t => spatialMeasurable_template hPF hp hMoment hμ I hdiv l l' (π t))
      (fun t => (hfix (π t)).1.abs) (fun t => (hfix (π t)).2)
    simp only [π, heq] at h
    exact h

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts
