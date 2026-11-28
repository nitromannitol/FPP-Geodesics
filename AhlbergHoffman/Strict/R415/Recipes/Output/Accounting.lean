/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Integrator.HLocal
public import AhlbergHoffman.Strict.R415.Deterministic.Replacement.ActualCuts
import Mathlib.Tactic

/-! # Exact actual-cut accounting in expectation (H8)

The zero-weight occurrence convention is used throughout.

`Deterministic.Replacement.actualPeriod_eq_charge_add_remainders` gives, pathwise and for
every integer period `i`, the identity `ruleSignedPeriod h ω R i = β Z_i + E_{i+1} - E_i`
from the whole-block identity, where `E_i` is the endpoint remainder at level `i`. Here the
remainders are integrated: their joint covariance under measure-preserving shifts gives
`∫ E_{i+1} = ∫ E_i` (stationarity of the complete selected endpoint label),
hence `∫ ruleSignedPeriod i = β ∫ Z_i` at EVERY period, in original
physical units.

`h8_of_blockAccounting` instantiates it on the world `I.Ω` with law `I.Q F`, the original
weights `World.weights`, the output field and the charge field.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Output

open Integrator Deterministic.Replacement

/-- Transfer of an integral along a measure-preserving map under an a.e. identity. -/
theorem integral_eq_of_measurePreserving_ae {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (T : Ω → Ω) (hT : MeasurePreserving T Q Q)
    (f g : Ω → ℝ) (hf : Integrable f Q) (he : (fun ω => f (T ω)) =ᵐ[Q] g) :
    (∫ ω, g ω ∂Q) = ∫ ω, f ω ∂Q := by
  have hm : AEStronglyMeasurable f (Measure.map T Q) := by
    rw [hT.map_eq]
    exact hf.aestronglyMeasurable
  calc
    _ = ∫ ω, f (T ω) ∂Q := integral_congr_ae he.symm
    _ = ∫ ω, f ω ∂Measure.map T Q := (integral_map hT.measurable.aemeasurable hm).symm
    _ = _ := by rw [hT.map_eq]

/-- The exact mean identity at every period, from the whole-block identity, integrable
charges and remainders, and joint covariance of road, partition, anchors, gauges and
charges under measure-preserving shifts. -/
theorem integral_actualPeriod_eq_charge {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (h : Plane →L[ℝ] ℝ) (env : Ω → Config) (R : Ω → ParametrizedWalk)
    (P : Ω → SlotPartition) (K g Z : ℤ → Ω → ℝ) (β : ℝ)
    (hZ : ∀ i, Integrable (Z i) Q)
    (hE : ∀ i, Integrable (fun ω => endpointRemainder h (env ω) (R ω) (P ω)
      (fun k => K k ω) (fun j => g j ω) (fun j => Z j ω) β i) Q)
    (hwhole : ∀ᵐ ω ∂Q, ∀ k,
      P2.rawOccurrenceCost h (env ω) (R ω) (K k ω) (K (k + 1) ω) -
        g ((P ω).boundary (k + 1)) ω + g ((P ω).boundary k) ω =
          β * ∑ j ∈ Finset.Ico ((P ω).boundary k) ((P ω).boundary (k + 1)), Z j ω)
    (shift : ℤ → Ω → Ω) (hshift : ∀ k, MeasurePreserving (shift k) Q Q)
    (hcov : ∀ k, ∀ᵐ ω ∂Q, ∃ l : ℤ, ∃ z : ℤ × ℤ,
      env (shift k ω) = Shape.shift z (env ω) ∧
      (∀ j, (P (shift k ω)).block j =
        (((P ω).block (j + k)).1 - k, ((P ω).block (j + k)).2 - k)) ∧
      (∀ j, K (j + (P ω).index k) ω = K j (shift k ω) + l) ∧
      (∀ j, (R ω).1.1 (j + l) = (R (shift k ω)).1.1 j + z) ∧
      (∀ u : ℝ, (R ω).1.2 (u + l) = (R (shift k ω)).1.2 u + (k : ℝ)) ∧
      (∀ j, g (j + k) ω = g j (shift k ω)) ∧ (∀ j, Z (j + k) ω = Z j (shift k ω))) :
    ∀ i : ℤ, Integrable (fun ω => P10.ruleSignedPeriod h (env ω) (R ω) i) Q ∧
      (∫ ω, P10.ruleSignedPeriod h (env ω) (R ω) i ∂Q) = β * (∫ ω, Z i ω ∂Q) := by
  let E (i : ℤ) (ω : Ω) := endpointRemainder h (env ω) (R ω) (P ω)
    (fun k => K k ω) (fun j => g j ω) (fun j => Z j ω) β i
  have hEc (k i : ℤ) : (fun ω => E i (shift k ω)) =ᵐ[Q] E (i + k) := by
    filter_upwards [hcov k] with ω hω
    rcases hω with ⟨l, z, hen, hb, hK, hv, hc, hg, hZ⟩
    have he := endpointRemainder_rebase h (env ω) (R ω) (R (shift k ω)) (P ω) (P (shift k ω))
      (fun j => K j ω) (fun j => K j (shift k ω)) (fun j => g j ω) (fun j => g j (shift k ω))
      (fun j => Z j ω) (fun j => Z j (shift k ω)) β k l z hb hK hv hc hg hZ i
    rw [← hen] at he
    exact he.symm
  have hmean (i : ℤ) : (∫ ω, E i ω ∂Q) = ∫ ω, E 0 ω ∂Q :=
    integral_eq_of_measurePreserving_ae Q (shift i) (hshift i) (E 0) (E i) (hE 0)
      (by simpa only [zero_add] using hEc i 0)
  intro i
  have he : (fun ω => P10.ruleSignedPeriod h (env ω) (R ω) i) =ᵐ[Q]
      fun ω => β * Z i ω + E (i + 1) ω - E i ω := by
    filter_upwards [hwhole] with ω hω
    exact actualPeriod_eq_charge_add_remainders h (env ω) (R ω) (P ω)
      (fun j => K j ω) (fun j => g j ω) (fun j => Z j ω) β hω i
  have hi := ((hZ i).const_mul β |>.fun_add (hE (i + 1))).sub (hE i)
  refine ⟨hi.congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_sub ((hZ i).const_mul β |>.fun_add (hE (i + 1))) (hE i),
    integral_add ((hZ i).const_mul β) (hE (i + 1)), integral_const_mul]
  change β * (∫ ω, Z i ω ∂Q) + (∫ ω, E (i + 1) ω ∂Q) - (∫ ω, E i ω ∂Q) = _
  rw [hmean (i + 1), hmean i]
  ring

variable {P : Measure Config} [IsProbabilityMeasure P]
  {F : Measure ℝ≥0} [IsProbabilityMeasure F] {p : ℝ} {μ : PlaneNorm}

omit [IsProbabilityMeasure F] in
/-- H8 from the world-level block accounting of the output field against the charge field:
the replacement partition `Pt`, the designated block endpoints `K` on the output walk, the
endpoint gauges `g` in physical units, measure-preserving slot shifts, integrable charges and
endpoint remainders, the whole-block identity in the ORIGINAL weights, and joint
covariance. Nothing about the period identity or its expectation is assumed. -/
theorem h8_of_blockAccounting (S : Construction P p μ)
    (Pt : (I : Run P p S.schedule) → ℝ → Fin 2 → I.Ω → SlotPartition)
    (K g : (I : Run P p S.schedule) → ℝ → Fin 2 → ℤ → I.Ω → ℝ)
    (shift : (I : Run P p S.schedule) → Fin 2 → ℤ → I.Ω → I.Ω)
    (hshift : ∀ I o k, MeasurePreserving (shift I o k) (I.Q F) (I.Q F))
    (hcharge : ∀ I, ∀ M ∈ P7.dyadicMenu I.plan.M₀ I.plan.J, ∀ o i,
      Integrable ((S.fields I).charge M o i) (I.Q F))
    (hE : ∀ I, ∀ M ∈ P7.dyadicMenu I.plan.M₀ I.plan.J, ∀ o i,
      Integrable (fun ω => endpointRemainder I.f.h (World.weights ω) ((S.fields I).output M o ω)
        (Pt I M o ω) (fun k => K I M o k ω) (fun j => g I M o j ω)
        (fun j => (S.fields I).charge M o j ω) I.β i) (I.Q F))
    (hwhole : ∀ I, ∀ M ∈ P7.dyadicMenu I.plan.M₀ I.plan.J, ∀ o, ∀ᵐ ω ∂I.Q F, ∀ k,
      P2.rawOccurrenceCost I.f.h (World.weights ω) ((S.fields I).output M o ω)
          (K I M o k ω) (K I M o (k + 1) ω) -
        g I M o ((Pt I M o ω).boundary (k + 1)) ω + g I M o ((Pt I M o ω).boundary k) ω =
          I.β * ∑ j ∈ Finset.Ico ((Pt I M o ω).boundary k) ((Pt I M o ω).boundary (k + 1)),
            (S.fields I).charge M o j ω)
    (hcov : ∀ I, ∀ M ∈ P7.dyadicMenu I.plan.M₀ I.plan.J, ∀ o k, ∀ᵐ ω ∂I.Q F,
      ∃ l : ℤ, ∃ z : ℤ × ℤ,
        World.weights (shift I o k ω) = Shape.shift z (World.weights ω) ∧
        (∀ j, (Pt I M o (shift I o k ω)).block j =
          (((Pt I M o ω).block (j + k)).1 - k, ((Pt I M o ω).block (j + k)).2 - k)) ∧
        (∀ j, K I M o (j + (Pt I M o ω).index k) ω = K I M o j (shift I o k ω) + l) ∧
        (∀ j, ((S.fields I).output M o ω).1.1 (j + l) =
          ((S.fields I).output M o (shift I o k ω)).1.1 j + z) ∧
        (∀ u : ℝ, ((S.fields I).output M o ω).1.2 (u + l) =
          ((S.fields I).output M o (shift I o k ω)).1.2 u + (k : ℝ)) ∧
        (∀ j, g I M o (j + k) ω = g I M o j (shift I o k ω)) ∧
        (∀ j, (S.fields I).charge M o (j + k) ω = (S.fields I).charge M o j (shift I o k ω))) :
    H8 (F := F) S := by
  intro I M hM o i
  exact integral_actualPeriod_eq_charge (I.Q F) I.f.h World.weights ((S.fields I).output M o)
    (Pt I M o) (K I M o) (g I M o) ((S.fields I).charge M o) I.β (hcharge I M hM o)
    (hE I M hM o) (hwhole I M hM o) (shift I o) (hshift I o) (hcov I M hM o) i

end AhlbergHoffman.Strict.R415.Recipes.Output
