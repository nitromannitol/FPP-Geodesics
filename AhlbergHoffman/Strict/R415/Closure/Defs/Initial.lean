/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.Fields
public import AhlbergHoffman.Strict.R415.Closure.Defs.SideFormula
@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes Recipes.Access
variable {P : Measure Config} [IsProbabilityMeasure P]
  {F : Measure ℝ≥0} [IsProbabilityMeasure F] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞)
  (hAtom : F {weightEssInf F} < (1/2 : ℝ≥0∞)) (hμ : IsShapeNorm P μ)
include hPF hp hMoment hAtom hμ

variable {t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants}

/-- The initial numeric scale bounds, retained while later owner bounds
are collected. -/
def initialBounds (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) : Prop :=
  (((orderedData hPF hp hMoment hμ).schedule.threshold I.f I.request
    I.C I.c₀ I.hC I.hc₀).1 : ℕ) ∣ (I.n : ℕ) ∧
  ((orderedData hPF hp hMoment hμ).schedule.threshold I.f I.request
    I.C I.c₀ I.hC I.hc₀).2 ≤ I.n

/-- Restore only the initial threshold admission proofs. Every face, request,
scale and input road is the same.
This is the run used to apply the existing `OrderedNumeric` conditions. -/
def initialRun (I : Run P p (sourceSchedule hPF hp hMoment hμ t))
    (hinit : initialBounds hPF hp hMoment hμ I) :
    Run P p (orderedData hPF hp hMoment hμ).schedule :=
  { f := I.f, request := I.request, C := I.C, c₀ := I.c₀, hC := I.hC, hc₀ := I.hc₀,
    n := I.n, divisible := hinit.1, large := hinit.2, roads := I.roads,
    lower := I.lower, upper := I.upper }

omit hAtom in
/-- The actual construction supplies every run condition. -/
theorem side_of_initialBounds
    (hnumeric : OrderedNumeric hPF hp hMoment hμ (orderedData hPF hp hMoment hμ))
    (I : Run P p (sourceSchedule hPF hp hMoment hμ t))
    (hinit : initialBounds hPF hp hMoment hμ I) : Improvement.Side I := by
  have h := hnumeric.2.2.2.1 (initialRun hPF hp hMoment hμ I hinit)
  exact ⟨h.two_links,h.geometry_s,h.phase_divisor,
    ⟨h.local_side.plan,h.local_side.divisible,h.local_side.large⟩,h.fine,h.rows⟩

omit hAtom in
/-- The original fineness condition is supplied separately by `OrderedNumeric`. -/
theorem fine_of_initialBounds
    (hnumeric : OrderedNumeric hPF hp hMoment hμ (orderedData hPF hp hMoment hμ))
    (I : Run P p (sourceSchedule hPF hp hMoment hμ t))
    (hinit : initialBounds hPF hp hMoment hμ I) :
    100*(1+‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ (I.n : ℝ) := by
  exact hnumeric.2.2.2.2.1 (initialRun hPF hp hMoment hμ I hinit)

omit hPF hp hMoment hAtom hμ in
/-- One admissible uniform threshold supplies the expanded run condition for
all thresholds on the actual plan family.
No additional assumption is imposed on the theorem. -/
theorem source_run_condition_uniform
    (hPF : IsIIDWeights P F) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞)
    (_hAtom : F {weightEssInf F} < (1/2 : ℝ≥0∞)) (hμ : IsShapeNorm P μ)
    (hnumeric : OrderedNumeric hPF hp hMoment hμ (orderedData hPF hp hMoment hμ)) :
    UniformBounds (P := P) (p := p) (K := (orderedData hPF hp hMoment hμ).schedule.constants)
      (B := (orderedData hPF hp hMoment hμ).schedule.plan)
      (fun _t I => (2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
      AhlbergHoffman.Strict.R415.Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
      (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧
        AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
        AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
      ‖I.plan.g.frame.toContinuousLinearMap‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
      ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q)) := by
  refine ⟨(orderedData hPF hp hMoment hμ).schedule.threshold, fun t I hd hn => ?_⟩
  exact (side_iff_formula I).mp (side_of_initialBounds hPF hp hMoment hμ hnumeric I ⟨hd,hn⟩)

end AhlbergHoffman.Strict.R415.Closure
