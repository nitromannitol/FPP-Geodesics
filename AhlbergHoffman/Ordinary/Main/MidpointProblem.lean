/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.Midpoint

/-!
# Provider of the midpoint problem (Theorem 2.1; Part I, Section 9)
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Ordinary.Main

/-- Provider of `AhlbergHoffman.midpoint_problem` (Part I, Section 9). -/
theorem midpoint_problem (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (u v : ℕ → ℤ × ℤ) (hu : Tendsto u atTop cofinite) (hv : Tendsto v atTop cofinite) :
    Tendsto (fun k => P {ω | ∃ p : grid.Walk (u k) (v k), IsGeodesic ω p ∧ (0 : ℤ × ℤ) ∈ p.support})
      atTop (𝓝 0) :=
  tendsto_measure_isGeodesic_mem_support P hP u v hu hv

end AhlbergHoffman.Ordinary.Main
