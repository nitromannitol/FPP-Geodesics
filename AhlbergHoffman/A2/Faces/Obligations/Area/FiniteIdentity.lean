/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Obligations.Area.FiniteIdentityAux

/-!
# The finite identity of the column comparison
Part II, Section 5.2 (difference identity: sum oint (f_i df_{i+1} - g_i dg_{i+1}) = oint sum d_i d(h_{i+1} - h_{i-1})); Part II, (5.6) (eq:polar).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **The finite identity of the column comparison** (Part II, Section 5.2). Let `F` be a finite
cyclic family of potentials, dominated along the steps of a closed list `W` and of its image under a map `π`
(the column projection). Then `Σ_i ∮_W F_i dF_{i+1} - Σ_i ∮_{π W} F_i dF_{i+1}` equals the sum over the steps of
`Σ_i ∫ d_i d(h_{i+1} - h_{i-1})`, where on a step `d_i` is the difference and `h_i` the mean of the interpolations of
`F_i` on the step and on its projection, with the common step parameter. -/
theorem sum_loopIntegral_sub_eq (ω : Config) {m : ℕ} (F : Fin m → ℤ × ℤ → ℝ) (W : List (ℤ × ℤ))
    (π : ℤ × ℤ → ℤ × ℤ)
    (hF : ∀ i, ∀ p ∈ W.zip (W.rotate 1),
      |F i p.1 - F i p.2| ≤ (passageTime ω p.1 p.2 : ℝ) ∧
        |F i (π p.1) - F i (π p.2)| ≤ (passageTime ω (π p.1) (π p.2) : ℝ)) :
    ∑ i : Fin m, (loopIntegral ω (F i) (F (finRotate m i)) W -
        loopIntegral ω (F i) (F (finRotate m i)) (W.map π)) =
      (((W.zip (W.rotate 1)).map fun p => ∑ i : Fin m, ∫ t in (0 : ℝ)..1,
        (stepFn ω (F i) p.1 p.2 t - stepFn ω (F i) (π p.1) (π p.2) t) *
          deriv (fun t : ℝ =>
            (stepFn ω (F (finRotate m i)) p.1 p.2 t + stepFn ω (F (finRotate m i)) (π p.1) (π p.2) t -
              (stepFn ω (F ((finRotate m).symm i)) p.1 p.2 t +
                stepFn ω (F ((finRotate m).symm i)) (π p.1) (π p.2) t)) / 2) t).sum) := by
  exact finIdMain ω F W π hF

end AhlbergHoffman.A2.Faces
