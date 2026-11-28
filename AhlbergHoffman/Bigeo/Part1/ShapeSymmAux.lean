/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Reduction
public import AhlbergHoffman.R418.Metric.Symmetry

/-!
# Part 1 shape-norm symmetry helper

Reflections and exchange of coordinates for the shape norm (`shapeNorm_symm`).
-/

@[expose] public section

namespace AhlbergHoffman.Bigeo.Part1

open AhlbergHoffman

theorem shapeNorm_symm_aux (P : MeasureTheory.Measure Config)
    [MeasureTheory.IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (a b : ℝ) :
    μ.1 !₂[-a, b] = μ.1 !₂[a, b] ∧ μ.1 !₂[a, -b] = μ.1 !₂[a, b] ∧ μ.1 !₂[b, a] = μ.1 !₂[a, b] := by
  obtain ⟨F, hF, hI, -, -⟩ := hP
  have rot := R418.shapeNorm_rot hI hμ
  have hsw := Shape.isShapeNorm_unique P (R413.isShapeNorm_swapNorm hI hμ) hμ
  have swap : ∀ x y : ℝ, μ.1 !₂[y, x] = μ.1 !₂[x, y] := fun x y => by
    have h := congrArg (fun ν : PlaneNorm => ν.1 !₂[x, y]) hsw
    simp only [R413.swapNorm, R413.swapSeminorm_apply] at h
    rw [← h]
    congr 1
    ext i; fin_cases i <;> simp [R413.swapL]
  have h1 : μ.1 !₂[-a, b] = μ.1 !₂[a, b] := by
    have := rot !₂[b, a]
    simp at this
    rw [this, swap]
  refine ⟨h1, ?_, swap a b⟩
  have : !₂[a, -b] = -(!₂[-a, b] : EuclideanSpace ℝ (Fin 2)) := by
    ext i; fin_cases i <;> simp
  rw [this, map_neg_eq_map, h1]

end AhlbergHoffman.Bigeo.Part1
