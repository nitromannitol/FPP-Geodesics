/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Improvement.Realization
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Main
public import AhlbergHoffman.Strict.R415.Recipes.Primary.Side

/-! # Numeric side conditions and structural constants

New definitions, no theorem. `Side I` collects only numeric conditions fixed by the plan and the
threshold for `n` (divisibility, fineness of the lattice against `s`, plan radii, link count,
row mesh). It contains no stochastic estimate. The joint schedule must
supply it for every admitted run.

`StructuralConstant μ` is the shape of every constant produced by the estimates of this folder:
a function of the face and of the plan's comparison radius `H` and coefficient `Cnet` only
(`H`, `Cnet` and the support radius are fixed before `s`, the caps, `n` and the input roads).
It therefore does not depend on the request,
the menu, `δ`, `Kδ`, the scale or the road law.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Improvement

open Integrator Recipes

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- Numeric conditions of one admitted run used by the estimates on the aligned realization.
* `two_links`: the slot link `Links.X (primaryLink o)` is that of orientation `o`
  (`Closure.phased_X_primaryLink`);
* `geometry_s`: the plan's slope is the requested `s`;
* `phase_divisor`: every wall phase is a lattice step;
* `local_side`: the local-comparison radii and scale, under which
  `LocalComparison.localComparisonInputs` is proved;
* `fine`: lattice edges are short against `r = s/1000`;
* `rows`: `s·m/128 ∈ ℤ`, so every primary row `(i+1/2)s` and every transition row
  (`T* = 64`) is a multiple of `1/m`. -/
structure Side (I : Run P p S) : Prop where
  two_links : 2 ≤ (I.plan.links : ℕ)
  geometry_s : I.plan.g.s = I.request.s
  phase_divisor : Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ)
  local_side : Recipes.Integrator.LocalComparison.Side I
  fine : ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ / (I.n : ℝ) ≤ (I.plan.g.s : ℝ) / 1000
  rows : ∃ q : ℤ, (I.plan.g.s : ℚ) * ((I.plan.phaseSize : ℕ) : ℚ) = 128 * q

/-- A structural constant: a function of the face, of `H` and of `Cnet` only. -/
abbrev StructuralConstant (μ : PlaneNorm) := FlatFace μ → ℕ → ℝ → ℝ

/-- The value of a structural constant at a run. -/
def StructuralConstant.at (C : StructuralConstant μ) (I : Run P p S) : ℝ :=
  C I.f I.plan.H I.plan.Cnet

/-- A structural support radius, in slab units: a function of `H` only (`R_g` and `R_*` are fixed
before `s` and every cap). -/
abbrev StructuralRadius := ℕ → ℝ

/-- The fixed transition-link cap `K_link = 248 CX / δ`: ONE upper cap, fixed before the threshold
for `n`. -/
def linkCap (I : Run P p S) (CX : ℝ) : ℝ := 248 * CX / I.plan.δ

end AhlbergHoffman.Strict.R415.Closure.Improvement
