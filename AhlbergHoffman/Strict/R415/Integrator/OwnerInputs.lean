/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Integrator.RecipeData

/-! # The exact remaining source inputs of the actual recipe construction

CONDITIONAL source frontier. These propositions are mathematical tasks,
not numeric side conditions, and no existence theorem asserts them here.
The collector in OwnerAssembly consumes every component. No H1–H8 clause
is used as an input in place of its current owner's reduction.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Integrator

open Recipes Recipes.Output Deterministic.Replacement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The local comparison for the one label class, with phase parameters fixed. -/
def LocalComparisonInputs (I : Run P p S) : Prop :=
  ∀ (a : Fin (I.plan.phaseSize : ℕ)) (l l' : I.Λ), labelWorld l = labelWorld l' →
    |(Gauges.registration I a l).1 - (Gauges.registration I a l').1| +
      |(Gauges.registration I a l).2 - (Gauges.registration I a l').2| ≤ 1 →
    ∃ e : I.Ω → ℝ,
      Measurable[World.observation {i | Gauges.cell I (labelWorld l) a i ∈
        Fields.square I.plan.H (Gauges.registration I a l)} ⊔ Fields.phaseSigma (I := I)] e ∧
      Integrable e (I.Q F) ∧
      (∫ ω, |e ω - (Gauges.potential hPF hp hMoment hμ I l' ω -
        Gauges.potential hPF hp hMoment hμ I l ω)| ∂I.Q F) ≤ I.plan.Cnet * I.β

/-- The five remaining clauses of H7 for the actual output. The period lattice
is already proved by `Output.outputDirection_period_lattice`. -/
structure WorldRoadInputs (I : Run P p S) (v : Fields I) : Prop where
  measurable_rule : ∀ M ∈ P7.dyadicMenu I.plan.M₀ I.plan.J, ∀ o,
    Measurable fun ω => (v.output M o ω).1
  tracking : ∀ M ∈ P7.dyadicMenu I.plan.M₀ I.plan.J, ∀ o, ∀ᵐ ω ∂I.Q F, ∀ u : ℝ,
    ‖I.plan.g.frame ((1 / (I.n : ℝ)) • walkPoint (v.output M o ω) u -
      (v.output M o ω).1.2 u • outputDirection I.plan.g o)‖ ≤
        I.constants.CTr * (I.plan.g.s : ℝ)
  locality : ∀ M ∈ P7.dyadicMenu I.plan.M₀ I.plan.J, ∀ o, ∀ a b : ℝ, ∀ hab : a ≤ b,
    Measurable[World.observation (worldTube I.U I.periods I.plan.phaseSize I.n I.plan.g.frame
      (outputDirection I.plan.g o) I.constants.ROut a b), borel _]
      (fun ω => roadRecord (v.output M o ω) a b hab)
  covariance : ∀ M ∈ P7.dyadicMenu I.plan.M₀ I.plan.J, ∀ o, ∀ᵐ ω ∂I.Q F,
    ∀ (i : ℤ) (z : ℤ × ℤ), toPlane z = (I.n : ℝ) • ((i : ℝ) • outputDirection I.plan.g o) →
      ∃ k : ℤ, (∀ j : ℤ, (v.output M o ω).1.1 (j + k) =
          (v.output M o (worldShift I.U I.periods I.plan.phaseSize transitionKeyShift z ω)).1.1 j + z) ∧
        ∀ t : ℝ, (v.output M o ω).1.2 (t + k) =
          (v.output M o (worldShift I.U I.periods I.plan.phaseSize transitionKeyShift z ω)).1.2 t + i
  finite_period_mean : ∀ M ∈ P7.dyadicMenu I.plan.M₀ I.plan.J, ∀ o i,
    Integrable (fun ω => roadPeriodCost (World.weights ω) (v.output M o ω) i) (I.Q F)

/-- The remaining `H8` clauses on the actual bundled road data and its
partition, rather than a separately prescribed flag/test partition. -/
structure AccountingInputs (I : Run P p S) (v : Fields I) (R : ℕ) (hR : 64 ≤ R)
    (carrier : ℝ → Fin 2 → I.Ω → BundledCarrier R hR)
    (gauge : Fin 2 → ℤ → I.Ω → ℝ) : Prop where
  localCharge : ∀ M ∈ P7.dyadicMenu I.plan.M₀ I.plan.J, ∀ o, ∀ᵐ ω ∂I.Q F, ∀ j,
      (carrier M o ω).localCharge I.f.h (World.weights ω) (fun i => gauge o i ω) I.β j =
        v.charge M o j ω
  remainder_measurable : ∀ M ∈ P7.dyadicMenu I.plan.M₀ I.plan.J, ∀ o i,
      AEStronglyMeasurable (fun ω => endpointRemainder I.f.h (World.weights ω)
        (v.output M o ω) (carrier M o ω).partition
        (fun k => (carrier M o ω).anchor k) (fun j => gauge o j ω)
        (fun j => v.charge M o j ω) I.β i) (I.Q F)
  gauge_integrable : ∀ o j, Integrable (gauge o j) (I.Q F)
  displacement : ∀ M ∈ P7.dyadicMenu I.plan.M₀ I.plan.J, ∀ o,
      ∃ H : ℝ, ∀ᵐ ω ∂I.Q F, ∀ i,
      |I.f.h (walkPoint (v.output M o ω) ((carrier M o ω).anchor
          (cutBlock (carrier M o ω).partition i + 1)) -
        walkPoint (v.output M o ω) ((carrier M o ω).anchor
          (cutBlock (carrier M o ω).partition i)))| ≤ H ∧
      |I.f.h (walkPoint (v.output M o ω) (cutParameter (v.output M o ω) i) -
        walkPoint (v.output M o ω) ((carrier M o ω).anchor
          (cutBlock (carrier M o ω).partition i)))| ≤ H
  covariance : ∀ M ∈ P7.dyadicMenu I.plan.M₀ I.plan.J, ∀ o k, ∀ᵐ ω ∂I.Q F,
      ∃ l : ℤ, ∃ z : ℤ × ℤ,
        World.weights (Output.slotShift I o k ω) = Shape.shift z (World.weights ω) ∧
        (∀ j, (carrier M o (Output.slotShift I o k ω)).partition.block j =
          (((carrier M o ω).partition.block (j + k)).1 - k,
            ((carrier M o ω).partition.block (j + k)).2 - k)) ∧
        (∀ j, (carrier M o ω).anchor (j + (carrier M o ω).partition.index k) =
          (carrier M o (Output.slotShift I o k ω)).anchor j + l) ∧
        (∀ j, (v.output M o ω).1.1 (j + l) =
          (v.output M o (Output.slotShift I o k ω)).1.1 j + z) ∧
        (∀ u : ℝ, (v.output M o ω).1.2 (u + l) =
          (v.output M o (Output.slotShift I o k ω)).1.2 u + (k : ℝ)) ∧
        (∀ j, gauge o (j + k) ω = gauge o j (Output.slotShift I o k ω)) ∧
        (∀ j, v.charge M o (j + k) ω = v.charge M o j (Output.slotShift I o k ω))

/-- The replacement interface minus facts already proved by the primary
reduction or by recipe measurability. -/
structure ReplacementInputs (I : Run P p S) (F : Measure ℝ≥0)
    (Z : Fin 2 → ℤ → I.Ω → ℝ) (transition : Fin 2 → Fin 2 → ℤ → I.Ω → ℝ)
    (spare : Fin 2 → ℤ → I.Ω → ℝ) (R : ℕ) : Prop where
  measurable_transition : ∀ o side j, Measurable (transition o side j)
  integrable_spare : ∀ o j, Integrable (spare o j) (I.Q F)
  spare_mean : ∀ o j, ∫ ω, |spare o j ω| ∂I.Q F ≤ I.constants.CV
  stationary : ∀ o (k : ℤ), ∃ T : I.Ω → I.Ω, MeasurePreserving T (I.Q F) (I.Q F) ∧
    ∀ᵐ ω ∂I.Q F, ∀ j, Z o (j + k) ω = Z o j (T ω) ∧
      transition o 0 (j + k) ω = transition o 0 j (T ω) ∧
      transition o 1 (j + k) ω = transition o 1 j (T ω) ∧ spare o (j + k) ω = spare o j (T ω)
  indep_flag : ∀ o (j : ℤ), (R : ℤ) < |j| → IndepFun (Z o 0) (Z o j) (I.Q F)
  indep_test : ∀ o side (j : ℤ), (R : ℤ) < |j| → IndepFun (Z o 0) (transition o side j) (I.Q F)
  indep_spare : ∀ o j, IndepFun (spare o j) (Z o 0) (I.Q F)

end AhlbergHoffman.Strict.R415.Integrator
