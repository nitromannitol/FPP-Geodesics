/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseAccess
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J1.O001
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J1.O002
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J1.O076
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J1.O077
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.EnvelopeCovariance
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.CovarianceLift
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.LocalUCovariance
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.ChargeCovariance

/-! # The charge covariance for the reward template laws

`reward_template_laws` asks that the template rewards at two sparse sites have the same law. The
reward is a kernel of `rawReward = tunnelReward improvement charge`. `raw_tunnel_covariance` gives
the covariance of `improvement` only. The charge is built from kernels of
`localU = spatialKernel (neighborhood) accessEnvelope` at the two endpoint cells, so its covariance
under the completed coarse shift is built from the access envelope upward:

* `access_envelope_covariance_template`: at a fixed phase template, from `access_road_covariance`
  (roads), `access_marked_gauge_covariance` (marked gauges) and
  `environment_completedLatticeShift` (environment): near labels re-indexed by `shiftLabel`,
  windows moved by the parameter shift of the road covariance, corrected costs, interpolated
  gauges at real parameters, and common physical points of two roads.
* `access_envelope_covariance`: the same at random phases, by disintegration over
  the phase coordinates (Fubini, with measurability of the covariance event).
* `localU_covariance`: the shift as a coordinate bijection, the kernel transport
  `spatialKernel A f (T ω) = spatialKernel (σ A) (f ∘ T) ω`
  (`measurePreserving_completedLatticeShift`), and the transport of
  `neighborhood c` (cells under `edgeShift`, private locations, wall phase keys under the
  longitudinal phase-site correction).
* `charge_covariance`: the form of `raw_tunnel_covariance` for the charge (transport of
  `testCells`, invariance of `phaseSet`, interplay with `withPhases`).

`reward_template_laws` then takes `charge_covariance` beside `raw_tunnel_covariance`,
`local_reward_agrees_source`, `compatible_sparse_templates` and
`measurePreserving_completedCoarseShift`.
-/

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Conditional form of `access_envelope_covariance_template`: covariance of the access envelope at
a fixed phase template. -/
theorem access_envelope_covariance_template_obligation
    (hO001 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.access_road_covariance)
    (hO002 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.access_marked_gauge_covariance)
    (hO077 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.environment_completedLatticeShift) :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S)
  (_hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (_hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (D : AhlbergHoffman.Strict.R415.Recipes.Access.AccessDesign) (o : Fin (2 : ℕ)) (d : AhlbergHoffman.Strict.R415.Recipes.Access.Site) (c : ℤ × ℤ)
  (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
  (fun (ω : I.Ω) => AhlbergHoffman.Strict.R415.Closure.RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o (c + AhlbergHoffman.Strict.R415.Recipes.Access.siteVec (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.relativeSite o d))
      (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)) =ᵐ[I.Q F]
    fun (ω : I.Ω) => AhlbergHoffman.Strict.R415.Closure.RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c
      (AhlbergHoffman.Strict.R415.Closure.completedCoarseShift I (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.world o) d (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)) := by
  intro P _ F _ p μ S hPF hp hMoment hAtom hμ I hdiv hfine D o d c π
  exact Proofs.PilotAccess.accessEnvelope_ccs hPF hp hMoment hμ D I o d c π
    (fun ω => hO077 hPF I (RealizedAccess.world o) (Integrator.siteDisplacement I d) ω)
    (fun l => hO001 hPF hp hMoment hAtom hμ I hdiv hfine o d l π)
    (fun l k => hO002 hPF hp hMoment hAtom hμ I hdiv hfine o d l k π)

/-- Discharge the listed source lemmas. -/
theorem access_envelope_covariance_template :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S)
  (_hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (_hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (D : AhlbergHoffman.Strict.R415.Recipes.Access.AccessDesign) (o : Fin (2 : ℕ)) (d : AhlbergHoffman.Strict.R415.Recipes.Access.Site) (c : ℤ × ℤ)
  (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
  (fun (ω : I.Ω) => AhlbergHoffman.Strict.R415.Closure.RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o (c + AhlbergHoffman.Strict.R415.Recipes.Access.siteVec (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.relativeSite o d))
      (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)) =ᵐ[I.Q F]
    fun (ω : I.Ω) => AhlbergHoffman.Strict.R415.Closure.RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c
      (AhlbergHoffman.Strict.R415.Closure.completedCoarseShift I (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.world o) d (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)) :=
  access_envelope_covariance_template_obligation @AhlbergHoffman.Strict.R415.Closure.access_road_covariance
    @AhlbergHoffman.Strict.R415.Closure.access_marked_gauge_covariance @AhlbergHoffman.Strict.R415.Closure.environment_completedLatticeShift

/-- Conditional form of `access_envelope_covariance`: covariance of the access envelope at random
phases. -/
theorem access_envelope_covariance_obligation
    (hO032a : closure_statement% @AhlbergHoffman.Strict.R415.Closure.access_envelope_covariance_template) :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S)
  (_hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (_hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (D : AhlbergHoffman.Strict.R415.Recipes.Access.AccessDesign) (o : Fin (2 : ℕ)) (d : AhlbergHoffman.Strict.R415.Recipes.Access.Site) (c : ℤ × ℤ),
  (fun (ω : I.Ω) => AhlbergHoffman.Strict.R415.Closure.RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o (c + AhlbergHoffman.Strict.R415.Recipes.Access.siteVec (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.relativeSite o d)) ω)
    =ᵐ[I.Q F] fun (ω : I.Ω) => AhlbergHoffman.Strict.R415.Closure.RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c (AhlbergHoffman.Strict.R415.Closure.completedCoarseShift I (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.world o) d ω) := by
  intro P _ F _ p μ S hPF hp hMoment hAtom hμ I hdiv hfine D o d c
  exact Proofs.PilotAccess.accessEnvelope_ccs_of_templates hPF hp hMoment hμ D I o d c
    fun π => hO032a hPF hp hMoment hAtom hμ I hdiv hfine D o d c π

/-- Discharge the listed source lemmas. -/
theorem access_envelope_covariance :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S)
  (_hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (_hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (D : AhlbergHoffman.Strict.R415.Recipes.Access.AccessDesign) (o : Fin (2 : ℕ)) (d : AhlbergHoffman.Strict.R415.Recipes.Access.Site) (c : ℤ × ℤ),
  (fun (ω : I.Ω) => AhlbergHoffman.Strict.R415.Closure.RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o (c + AhlbergHoffman.Strict.R415.Recipes.Access.siteVec (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.relativeSite o d)) ω)
    =ᵐ[I.Q F] fun (ω : I.Ω) => AhlbergHoffman.Strict.R415.Closure.RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c (AhlbergHoffman.Strict.R415.Closure.completedCoarseShift I (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.world o) d ω) :=
  access_envelope_covariance_obligation @AhlbergHoffman.Strict.R415.Closure.access_envelope_covariance_template

/-- Conditional form of `localU_covariance`: covariance of the local version of `U`. -/
theorem localU_covariance_obligation
    (hO032b : closure_statement% @AhlbergHoffman.Strict.R415.Closure.access_envelope_covariance) :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S)
  (_hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (_hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (D : AhlbergHoffman.Strict.R415.Recipes.Access.AccessDesign) (o : Fin (2 : ℕ)) (d : AhlbergHoffman.Strict.R415.Recipes.Access.Site) (c : ℤ × ℤ),
  (fun (ω : I.Ω) => AhlbergHoffman.Strict.R415.Closure.RealizedAccess.localU hPF hp hMoment hμ D I o (c + AhlbergHoffman.Strict.R415.Recipes.Access.siteVec (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.relativeSite o d)) ω)
    =ᵐ[I.Q F] fun (ω : I.Ω) => AhlbergHoffman.Strict.R415.Closure.RealizedAccess.localU hPF hp hMoment hμ D I o c (AhlbergHoffman.Strict.R415.Closure.completedCoarseShift I (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.world o) d ω) := by
  intro P _ F _ p μ S hPF hp hMoment hAtom hμ I hdiv hfine D o d c
  exact Proofs.PilotAccess.localU_ccs hPF hp hMoment hμ D I o d c
    (hO032b hPF hp hMoment hAtom hμ I hdiv hfine D o d c)

/-- Discharge the listed source lemmas. -/
theorem localU_covariance :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S)
  (_hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (_hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (D : AhlbergHoffman.Strict.R415.Recipes.Access.AccessDesign) (o : Fin (2 : ℕ)) (d : AhlbergHoffman.Strict.R415.Recipes.Access.Site) (c : ℤ × ℤ),
  (fun (ω : I.Ω) => AhlbergHoffman.Strict.R415.Closure.RealizedAccess.localU hPF hp hMoment hμ D I o (c + AhlbergHoffman.Strict.R415.Recipes.Access.siteVec (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.relativeSite o d)) ω)
    =ᵐ[I.Q F] fun (ω : I.Ω) => AhlbergHoffman.Strict.R415.Closure.RealizedAccess.localU hPF hp hMoment hμ D I o c (AhlbergHoffman.Strict.R415.Closure.completedCoarseShift I (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.world o) d ω) :=
  localU_covariance_obligation @AhlbergHoffman.Strict.R415.Closure.access_envelope_covariance

/-- Conditional form of `charge_covariance`: covariance of the charge. -/
theorem charge_covariance_obligation
    (hO032d : closure_statement% @AhlbergHoffman.Strict.R415.Closure.localU_covariance) :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S)
  (_hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (_hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (D : AhlbergHoffman.Strict.R415.Recipes.Access.AccessDesign) (o : Fin (2 : ℕ)) (d : AhlbergHoffman.Strict.R415.Recipes.Access.Site) (z : AhlbergHoffman.Strict.R415.Recipes.Access.Site) (ty : AhlbergHoffman.Strict.R415.Recipes.Access.TestType)
  (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
  (fun (ω : I.Ω) => AhlbergHoffman.Strict.R415.Closure.RealizedAccess.charge hPF hp hMoment hμ D I o ty (z + AhlbergHoffman.Strict.R415.Closure.RealizedAccess.relativeSite o d)
      (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)) =ᵐ[I.Q F]
    fun (ω : I.Ω) => AhlbergHoffman.Strict.R415.Closure.RealizedAccess.charge hPF hp hMoment hμ D I o ty z (AhlbergHoffman.Strict.R415.Closure.completedCoarseShift I (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.world o) d (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)) := by
  intro P _ F _ p μ S hPF hp hMoment hAtom hμ I hdiv hfine D o d z ty π
  exact Proofs.PilotAccess.charge_ccs hPF hp hMoment hμ D I o d z ty π
    fun c => hO032d hPF hp hMoment hAtom hμ I hdiv hfine D o d c

/-- Discharge the listed source lemmas. -/
theorem charge_covariance :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S)
  (_hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (_hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (D : AhlbergHoffman.Strict.R415.Recipes.Access.AccessDesign) (o : Fin (2 : ℕ)) (d : AhlbergHoffman.Strict.R415.Recipes.Access.Site) (z : AhlbergHoffman.Strict.R415.Recipes.Access.Site) (ty : AhlbergHoffman.Strict.R415.Recipes.Access.TestType)
  (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
  (fun (ω : I.Ω) => AhlbergHoffman.Strict.R415.Closure.RealizedAccess.charge hPF hp hMoment hμ D I o ty (z + AhlbergHoffman.Strict.R415.Closure.RealizedAccess.relativeSite o d)
      (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)) =ᵐ[I.Q F]
    fun (ω : I.Ω) => AhlbergHoffman.Strict.R415.Closure.RealizedAccess.charge hPF hp hMoment hμ D I o ty z (AhlbergHoffman.Strict.R415.Closure.completedCoarseShift I (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.world o) d (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)) :=
  charge_covariance_obligation @AhlbergHoffman.Strict.R415.Closure.localU_covariance

end AhlbergHoffman.Strict.R415.Closure
