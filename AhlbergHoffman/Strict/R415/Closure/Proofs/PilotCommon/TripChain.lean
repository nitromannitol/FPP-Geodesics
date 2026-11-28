/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Producer
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.PhaseAverage
import Mathlib.Tactic

/-! # A telescoped chain of fixed-phase comparisons

A phase-measurable finite choice `q` selects a chain `lab (q ω) 0, …, lab (q ω) M` of labels.
Consecutive labels are registered within distance `1`, and their copies' phases at the sample are
`ph (q ω) m`. The fixed-phase comparison (`exists_fixedPhaseComparison`) gives, for
every value `t` and step `m`, a representative on the step's local cells whose error is dominated
pointwise by a spatial envelope of mean at most `51 β`.

The selected sum of the representatives (`e ω = ∑ₘ e_{q ω, m} ω`) is measurable for the local
cells and the phases. Its error against the potential increment of the chain telescopes, and is
dominated by the selected sum of the envelopes. Since the envelopes are spatial and the choice is
phase-measurable, the mean of the selected envelope is at most `M · 51 β`, uniformly in the phase
size (`chain_comparison`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCommon

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem fin_sum_telescope (M : ℕ) (f : ℕ → ℝ) :
    ∑ m : Fin M, (f ((m : ℕ) + 1) - f m) = f M - f 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (i + 1) - f i) M, Finset.sum_range_sub]

/-- **A phase-selected chain of local comparisons.** -/
theorem chain_comparison (I : Run P p S) (hside : Side I)
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (q : I.Ω → α) (hq : Measurable[Fields.phaseSigma (I := I)] q)
    (M : ℕ) (lab : α → ℕ → I.Λ) (ph : α → ℕ → Fin (I.plan.phaseSize : ℕ))
    (a : Fin (I.plan.phaseSize : ℕ)) (J : Set I.Coord)
    (hw : ∀ t m, labelWorld (lab t m) = labelWorld (lab t (m + 1)))
    (hreg : ∀ t m, m < M →
      |(Gauges.registration I a (lab t m)).1 - (Gauges.registration I a (lab t (m + 1))).1| +
        |(Gauges.registration I a (lab t m)).2 - (Gauges.registration I a (lab t (m + 1))).2| ≤ 1)
    (hJ : ∀ t m, m < M →
      localSpatial I (labelWorld (lab t m)) a I.plan.H (Gauges.registration I a (lab t m)) ⊆ J)
    (hph : ∀ ω m, m ≤ M → Gauges.phase I (lab (q ω) m).2.1 ω = ph (q ω) m) :
    ∃ e : I.Ω → ℝ, Measurable[World.observation J ⊔ Fields.phaseSigma (I := I)] e ∧
      Integrable e (I.Q F) ∧
      Integrable (fun ω => Gauges.potential hPF hp hMoment hμ I (lab (q ω) M) ω -
        Gauges.potential hPF hp hMoment hμ I (lab (q ω) 0) ω) (I.Q F) ∧
      (∫ ω, |e ω - (Gauges.potential hPF hp hMoment hμ I (lab (q ω) M) ω -
        Gauges.potential hPF hp hMoment hμ I (lab (q ω) 0) ω)| ∂I.Q F) ≤ M * (51 * I.β) := by
  choose e hem herr using fun (t : α) (m : Fin M) =>
    exists_fixedPhaseComparison hPF hp hMoment hμ I hside (lab t m) (lab t ((m : ℕ) + 1))
      (hw t m) a (hreg t m m.2) (ph t m) (ph t ((m : ℕ) + 1))
  let et : α → I.Ω → ℝ := fun t ω => ∑ m : Fin M, e t m ω
  let Gt : α → I.Ω → ℝ := fun t ω => ∑ m : Fin M,
    comparisonEnvelope hPF hp hMoment hμ I (lab t m) (lab t ((m : ℕ) + 1)) (ph t m)
      (ph t ((m : ℕ) + 1)) ω
  let full : I.Ω → ℝ := fun ω => et (q ω) ω
  let dt : α → I.Ω → ℝ := fun t ω => Gauges.potential hPF hp hMoment hμ I (lab t M) ω -
    Gauges.potential hPF hp hMoment hμ I (lab t 0) ω
  let m' : MeasurableSpace I.Ω := World.observation J ⊔ Fields.phaseSigma (I := I)
  -- measurability of the selected sum
  have hEm (t : α) : Measurable[m'] (et t) := by
    let _ : MeasurableSpace I.Ω := m'
    refine Finset.measurable_sum _ fun m _ => ?_
    exact (hem t m).mono (le_sup_of_le_left (observation_mono I (hJ t m m.2))) le_rfl
  have hqm : Measurable[m'] q := hq.mono le_sup_right le_rfl
  have hFullm : Measurable[m'] full := by
    let _ : MeasurableSpace I.Ω := m'
    have heq : full = (fun ω => ∑ t : α, (q ⁻¹' {t}).indicator (et t) ω) := by
      funext ω
      simp only [full, Set.indicator, Set.mem_preimage, Set.mem_singleton_iff]
      exact (Fintype.sum_ite_eq (q ω) (fun t => et t ω)).symm
    rw [heq]
    exact Finset.measurable_sum _ (fun t _ => (hEm t).indicator (hqm (measurableSet_singleton t)))
  have hmle : m' ≤ (MeasurableSpace.pi : MeasurableSpace I.Ω) :=
    sup_le (Recipes.Integrator.observation_le I J) (Recipes.Integrator.observation_le I _)
  have hFullg : Measurable[MeasurableSpace.pi] full := hFullm.mono hmle le_rfl
  -- the selected envelope
  have hGi (t : α) : Integrable (Gt t) (I.Q F) :=
    integrable_finsetSum _ fun m _ =>
      integrable_comparisonEnvelope hPF hp hMoment hμ I hside.divisible _ _ _ _
  have hGm (t : α) : Measurable[spatialSigma I] (Gt t) := by
    let _ : MeasurableSpace I.Ω := spatialSigma I
    exact Finset.measurable_sum _ fun m _ =>
      spatialMeasurable_comparisonEnvelope hPF hp hMoment hμ I _ _ _ _
  have hGmean (t : α) : (∫ ω, Gt t ω ∂I.Q F) ≤ M * (51 * I.β) := by
    rw [integral_finsetSum _ fun m _ =>
      integrable_comparisonEnvelope hPF hp hMoment hμ I hside.divisible _ _ _ _]
    calc ∑ m : Fin M, (∫ ω, comparisonEnvelope hPF hp hMoment hμ I (lab t m)
          (lab t ((m : ℕ) + 1)) (ph t m) (ph t ((m : ℕ) + 1)) ω ∂I.Q F)
        ≤ ∑ _m : Fin M, 51 * I.β := Finset.sum_le_sum fun m _ =>
          integral_comparisonEnvelope_le hPF hp hMoment hμ I hside.divisible _ _ _ _
      _ = M * (51 * I.β) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hG := integrable_phase_choice I q hq Gt hGi
  have hGle := integral_phase_choice_le I q hq Gt hGm hGi hGmean
  -- the potential increment is integrable
  have hd := integrable_phase_choice I q hq dt fun t =>
    (Recipes.Integrator.integrable_potential hPF hp hMoment hμ I _).sub
      (Recipes.Integrator.integrable_potential hPF hp hMoment hμ I _)
  -- the pointwise error telescopes
  have hErr : ∀ᵐ ω ∂I.Q F, |full ω - dt (q ω) ω| ≤ Gt (q ω) ω := by
    filter_upwards [ae_all_iff.mpr fun t => ae_all_iff.mpr fun m => herr t m] with ω hω
    set t := q ω with htdef
    have hpot : ∀ m, m ≤ M → Gauges.potential hPF hp hMoment hμ I (lab t m) ω =
        phasePotential hPF hp hMoment hμ I (lab t m) (ph t m) ω := by
      intro m hm
      rw [potential_eq_phasePotential hPF hp hMoment hμ I (lab t m) ω, htdef, hph ω m hm]
    have htel : dt t ω = ∑ m : Fin M,
        (phasePotential hPF hp hMoment hμ I (lab t ((m : ℕ) + 1)) (ph t ((m : ℕ) + 1)) ω -
          phasePotential hPF hp hMoment hμ I (lab t m) (ph t m) ω) := by
      rw [fin_sum_telescope M (fun m => phasePotential hPF hp hMoment hμ I (lab t m) (ph t m) ω)]
      simp only [dt]
      rw [hpot M le_rfl, hpot 0 (Nat.zero_le _)]
    have hsplit : full ω - dt t ω = ∑ m : Fin M, (e t m ω -
        (phasePotential hPF hp hMoment hμ I (lab t ((m : ℕ) + 1)) (ph t ((m : ℕ) + 1)) ω -
          phasePotential hPF hp hMoment hμ I (lab t m) (ph t m) ω)) := by
      show (∑ m : Fin M, e t m ω) - dt t ω = _
      rw [htel, ← Finset.sum_sub_distrib]
    rw [hsplit]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => hω t m)
  have hiErr : Integrable (fun ω => full ω - dt (q ω) ω) (I.Q F) :=
    hG.mono' (hFullg.aestronglyMeasurable.sub hd.aestronglyMeasurable)
      (hErr.mono fun _ h => by simpa only [Real.norm_eq_abs] using h)
  have hi : Integrable full (I.Q F) := by
    convert hiErr.add hd using 1
    funext ω
    exact (sub_add_cancel (full ω) (dt (q ω) ω)).symm
  exact ⟨full, hFullm, hi, hd, (integral_mono_ae hiErr.abs hG hErr).trans hGle⟩

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCommon
