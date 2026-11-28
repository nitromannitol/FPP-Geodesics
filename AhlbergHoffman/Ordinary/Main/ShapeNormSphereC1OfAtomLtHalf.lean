/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Main.Differentiability
public import AhlbergHoffman.Ordinary.Obligations.Smoothness.ContDiffNorm
public import AhlbergHoffman.Ordinary.Obligations.Smoothness.SphereCurve
public import AhlbergHoffman.Statements.HEdge
public import AhlbergHoffman.Statements.VEdge

/-!
# Provider of the regular `C¹` unit sphere with an atom below one half at the essential infimum

Proof of the frozen theorem `AhlbergHoffman.shapeNorm_sphere_regularC1Curve_of_atom_lt_half` (Part I, Sections
1 and 6). The theorem `differentiableAt_of_broaderLaw` gives differentiability off the origin;
the derivative is then continuous (`contDiffOn_planeNorm_of_differentiableAt`) and the radial parametrization
`e(θ)/μ(e(θ))` is a regular `C¹` parametrization of `{μ = 1}` (`sphere_regularC1Curve_of_contDiffOn`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Ordinary.Main

/-- Provider of `AhlbergHoffman.shapeNorm_sphere_regularC1Curve_of_atom_lt_half` (Part I, Sections 1 and 6). -/
theorem shapeNorm_sphere_regularC1Curve_of_atom_lt_half (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (hAtom : F {Strict.weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hMoment : ∫⁻ ω, ((min (min (ω (hEdge 0)) (ω (vEdge 0)))
      (min (ω (hEdge (-1, 0))) (ω (vEdge (0, -1)))) : ℝ≥0) : ℝ≥0∞) ^ 2 ∂P < ∞)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∃ γ : ℝ → Plane, ContDiff ℝ 1 γ ∧ Function.Periodic γ (2 * Real.pi) ∧
      (∀ t, deriv γ t ≠ 0) ∧ Set.InjOn γ (Set.Ico 0 (2 * Real.pi)) ∧
      Set.range γ = {x : Plane | μ.1 x = 1} :=
  sphere_regularC1Curve_of_contDiffOn μ
    (contDiffOn_planeNorm_of_differentiableAt μ
      (differentiableAt_of_broaderLaw P ⟨F, inferInstance, hPF, hAtom, hMoment⟩ μ hμ))

end AhlbergHoffman.Ordinary.Main
