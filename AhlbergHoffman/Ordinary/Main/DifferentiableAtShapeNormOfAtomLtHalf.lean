/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Main.Differentiability
public import AhlbergHoffman.Statements.HEdge
public import AhlbergHoffman.Statements.VEdge

/-!
# Provider of the differentiability theorem with an atom below one half at the essential infimum

Proof of the frozen theorem `AhlbergHoffman.differentiableAt_shapeNorm_of_atom_lt_half` (Part I, Sections 1, 3 and 6).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Ordinary.Main

/-- Provider of `AhlbergHoffman.differentiableAt_shapeNorm_of_atom_lt_half` (Part I, Sections 1 and 6). -/
theorem differentiableAt_shapeNorm_of_atom_lt_half (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (hAtom : F {Strict.weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hMoment : ∫⁻ ω, ((min (min (ω (hEdge 0)) (ω (vEdge 0)))
      (min (ω (hEdge (-1, 0))) (ω (vEdge (0, -1)))) : ℝ≥0) : ℝ≥0∞) ^ 2 ∂P < ∞)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (x : Plane) (hx : x ≠ 0) :
    DifferentiableAt ℝ μ.1 x :=
  differentiableAt_of_broaderLaw P ⟨F, inferInstance, hPF, hAtom, hMoment⟩ μ hμ x hx

end AhlbergHoffman.Ordinary.Main
