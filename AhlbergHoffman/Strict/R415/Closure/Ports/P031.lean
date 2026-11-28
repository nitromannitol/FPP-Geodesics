/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.PhasedAnalysis
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Realization
public import AhlbergHoffman.Strict.R415.Closure.Ports.C001
public import AhlbergHoffman.Strict.R415.Closure.Ports.P028
public import AhlbergHoffman.Strict.R415.Closure.Ports.P029
public import AhlbergHoffman.Strict.R415.Closure.Ports.P030
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes Recipes.Access Improvement
variable {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  {p : ℝ} {μ : PlaneNorm}
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
include hPF hp hMoment hμ

/-- Compose world, column
and fractional row transports for the actual 62-link transition. -/
theorem transitionLink_transport
    (hC001 : closure_statement% @completed_row_coupling)
    (hP028 : closure_statement% @phased_world_link_law)
    (hP029 : closure_statement% @phased_column_link_law)
    (hP030 : closure_statement% @transition_row_mesh)
    (S : Schedule μ) (I : Run P p S) (hI : (2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
      Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
      (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧ PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
        Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
      ‖I.plan.g.frame.toContinuousLinearMap‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
      ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q)) (o side : Fin 2)
    (i : ℤ) (t : Fin 62) :
    (I.Q F).map (fun ω => transitionLink hPF hp hMoment hμ I o side i
        (transitionStart side i + 1 + (t : ℕ)) ω / I.β) =
      (I.Q F).map (fun ω => phasedX hPF hp hMoment hμ I (Links.primaryLink I o) 0 ω / I.β) := by
  obtain ⟨hlinks, hgeom, -, ⟨-, -, hdiv, -⟩, -, hrows⟩ := hI
  have hto : Links.templateOrientation I (Links.primaryLink I o) = o := by
    apply Fin.ext
    have h1 : o.val < (I.plan.links : ℕ) := lt_of_lt_of_le o.isLt hlinks
    simp only [Links.templateOrientation, Links.primaryLink, Nat.mod_eq_of_lt h1,
      Nat.mod_eq_of_lt o.isLt]
  obtain ⟨q, hq⟩ := hP030 hPF hp hMoment hμ I hgeom hrows side i t
  have hrow : transitionRow I side i (transitionStart side i + 1 + (t : ℕ)) -
      ((transitionStart side i + 1 + (t : ℕ) - i : ℤ) : ℝ) * (I.plan.g.s : ℝ) =
      (I.plan.g.s : ℝ) / 2 + (q : ℝ) / (I.plan.phaseSize : ℝ) := by
    linarith
  have hC := hC001 hPF hp hMoment hμ I hdiv (Gauges.worldKey WorldKind.primary o 0) o
    (Gauges.orientation_worldKey _ _ _) q
  have h3 : (I.Q F).map (fun ω => (phasedInfimum hPF hp hMoment hμ I
      (Gauges.worldKey WorldKind.primary o 0) 0
        ((I.plan.g.s : ℝ) / 2 + (q : ℝ) / (I.plan.phaseSize : ℝ)) ω).toReal / I.β) =
      (I.Q F).map (fun ω => (phasedInfimum hPF hp hMoment hμ I
        (Gauges.worldKey WorldKind.primary o 0) 0 ((I.plan.g.s : ℝ) / 2) ω).toReal / I.β) := by
    have hae : (fun ω => (phasedInfimum hPF hp hMoment hμ I
        (Gauges.worldKey WorldKind.primary o 0) 0
          ((I.plan.g.s : ℝ) / 2 + (q : ℝ) / (I.plan.phaseSize : ℝ)) ω).toReal / I.β) =ᵐ[I.Q F]
        fun ω => (phasedInfimum hPF hp hMoment hμ I (Gauges.worldKey WorldKind.primary o 0) 0
          ((I.plan.g.s : ℝ) / 2)
          (completedRowShift I (Gauges.worldKey WorldKind.primary o 0) o q ω)).toReal / I.β := by
      filter_upwards [hC.2.2.2.2 0 ((I.plan.g.s : ℝ) / 2)] with ω hω
      rw [hω]
    rw [Measure.map_congr hae]
    exact Proofs.PilotCoupling.map_comp_equiv
      (Proofs.PilotCoupling.rowShiftEquiv I (Gauges.worldKey WorldKind.primary o 0) o q) hC.1
      (fun ω => (phasedInfimum hPF hp hMoment hμ I (Gauges.worldKey WorldKind.primary o 0) 0
        ((I.plan.g.s : ℝ) / 2) ω).toReal / I.β)
  have h4 : (fun ω => phasedX hPF hp hMoment hμ I (Links.primaryLink I o) 0 ω / I.β) =
      fun ω => (phasedInfimum hPF hp hMoment hμ I (Gauges.worldKey WorldKind.primary o 0) 0
        ((I.plan.g.s : ℝ) / 2) ω).toReal / I.β := by
    funext ω
    unfold phasedX
    rw [hto, show (((0 : ℤ) : ℝ) + 1 / 2) * (I.plan.g.s : ℝ) = (I.plan.g.s : ℝ) / 2 by
      push_cast; ring]
  rw [h4, ← h3, ← hrow, ← hP029 hPF hp hMoment hμ I hdiv o _ _]
  exact hP028 hPF hp hMoment hμ I hdiv (if side = 0 then WorldKind.incoming else WorldKind.outgoing)
    o i _ _

end AhlbergHoffman.Strict.R415.Closure
