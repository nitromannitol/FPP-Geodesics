/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Integrator.OwnerInputs
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.FixedComparison

/-! # The exact all-label local comparison input for the actual recipes

All actual
label phases are combined on I.Ω. Their joint values can be correlated.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison

open AhlbergHoffman.Strict.R415.Integrator

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- Every run satisfying the explicit numerical schedule conditions supplies
exactly `LocalComparisonInputs` for `Gauges.potential`. -/
theorem localComparisonInputs (I : Run P p S) (hside : Side I) :
    LocalComparisonInputs hPF hp hMoment hμ I := by
  intro a l l' hw hz
  let A := Fin (I.plan.phaseSize : ℕ) × Fin (I.plan.phaseSize : ℕ)
  choose e hem herr using (fun t : A =>
    exists_fixedPhaseComparison hPF hp hMoment hμ I hside l l' hw a hz t.1 t.2)
  let phases : I.Ω → A := fun ω => (Gauges.phase I l.2.1 ω, Gauges.phase I l'.2.1 ω)
  let full : I.Ω → ℝ := fun ω => e (phases ω) ω
  let G : A → I.Ω → ℝ := fun t => comparisonEnvelope hPF hp hMoment hμ I l l' t.1 t.2
  let d : I.Ω → ℝ := fun ω => Gauges.potential hPF hp hMoment hμ I l' ω -
    Gauges.potential hPF hp hMoment hμ I l ω
  let J := {i : I.Coord | Gauges.cell I (labelWorld l) a i ∈ Fields.square I.plan.H (Gauges.registration I a l)}
  let m : MeasurableSpace I.Ω := World.observation J ⊔ Fields.phaseSigma (I := I)
  have hq : Measurable[Fields.phaseSigma (I := I)] phases :=
    (phaseMeasurable_phase I l.2.1).prodMk (phaseMeasurable_phase I l'.2.1)
  have hEm (t : A) : Measurable[m] (e t) :=
    (hem t).mono (le_sup_of_le_left (observation_mono I (fun _ hi => hi.2))) le_rfl
  have hqm : Measurable[m] phases := hq.mono le_sup_right le_rfl
  have hFullm : Measurable[m] full := by
    let : MeasurableSpace I.Ω := m
    have heq : full = (fun ω => ∑ t : A, (phases ⁻¹' {t}).indicator (e t) ω) := by
      funext ω
      simp only [full, Set.indicator, Set.mem_preimage, Set.mem_singleton_iff]
      exact (Fintype.sum_ite_eq (phases ω) (fun t => e t ω)).symm
    rw [heq]
    exact Finset.measurable_sum _ (fun t _ => (hEm t).indicator (hqm (measurableSet_singleton t)))
  have hmle : m ≤ (MeasurableSpace.pi : MeasurableSpace I.Ω) :=
    sup_le (Recipes.Integrator.observation_le I J) (Recipes.Integrator.observation_le I _)
  have hFullg : Measurable[MeasurableSpace.pi] full := hFullm.mono hmle le_rfl
  have hGi (t : A) : Integrable (G t) (I.Q F) :=
    integrable_comparisonEnvelope hPF hp hMoment hμ I hside.divisible l l' t.1 t.2
  have hGm (t : A) : Measurable[spatialSigma I] (G t) :=
    spatialMeasurable_comparisonEnvelope hPF hp hMoment hμ I l l' t.1 t.2
  have hG := integrable_phase_choice I phases hq G hGi
  have hGmean := integral_phase_choice_le I phases hq G hGm hGi
    (fun t => integral_comparisonEnvelope_le hPF hp hMoment hμ I hside.divisible l l' t.1 t.2)
  have hErr : ∀ᵐ ω ∂I.Q F, |full ω-d ω| ≤ G (phases ω) ω := by
    filter_upwards [ae_all_iff.mpr herr] with ω hω
    have ht := hω (phases ω)
    change |full ω - (phasePotential hPF hp hMoment hμ I l' (Gauges.phase I l'.2.1 ω) ω -
      phasePotential hPF hp hMoment hμ I l (Gauges.phase I l.2.1 ω) ω)| ≤ G (phases ω) ω at ht
    rw [← potential_eq_phasePotential hPF hp hMoment hμ I l' ω,
      ← potential_eq_phasePotential hPF hp hMoment hμ I l ω] at ht
    exact ht
  have hd : Integrable d (I.Q F) :=
    (Recipes.Integrator.integrable_potential hPF hp hMoment hμ I l').sub
      (Recipes.Integrator.integrable_potential hPF hp hMoment hμ I l)
  have hiErr : Integrable (fun ω => full ω-d ω) (I.Q F) :=
    hG.mono' (hFullg.aestronglyMeasurable.sub hd.aestronglyMeasurable)
      (hErr.mono (fun _ h => by simpa only [Real.norm_eq_abs] using h))
  have hi : Integrable full (I.Q F) := by
    convert hiErr.add hd using 1
    funext ω
    exact (sub_add_cancel (full ω) (d ω)).symm
  refine ⟨full,hFullm,hi,?_⟩
  exact ((integral_mono_ae hiErr.abs hG hErr).trans hGmean).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hside.plan.coefficient] : (51 : ℝ) ≤ I.plan.Cnet) I.β_pos.le)

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison
