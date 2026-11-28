/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Obligations.Differentiability.NoCorner
public import AhlbergHoffman.R413.Reduction

/-!
# Differentiability of the shape norm under the broader law

Source: Part I, Section 6 (the corner exclusion on every vertical section
gives differentiability away from the origin, Sections 3-6). The one-sided slopes agree on every section of slope at
most one, for `μ` and for its reflection in the diagonal (which is again the shape norm of an i.i.d. law); the
reduction `R413.differentiableAt_of_aLeft_eq_aRight` concludes. Shared by the providers of the differentiability
theorem under A1 and under the broader law.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Ordinary.Main

/-- **Differentiability away from the origin under the broader law** (Part I, Section 6). -/
theorem differentiableAt_of_broaderLaw (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (x : Plane) (hx : x ≠ 0) : DifferentiableAt ℝ μ.1 x := by
  obtain ⟨F, _, hPF, -, -⟩ := id hP
  exact R413.differentiableAt_of_aLeft_eq_aRight μ.2 (aLeft_eq_aRight_of_broaderLaw P hP μ hμ)
    (aLeft_eq_aRight_of_broaderLaw P hP (R413.swapNorm μ) (R413.isShapeNorm_swapNorm hPF hμ)) hx

end AhlbergHoffman.Ordinary.Main
