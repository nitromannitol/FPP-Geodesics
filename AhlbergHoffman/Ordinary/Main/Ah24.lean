/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Main.CardRays

/-!
# Provider of the almost surely constant number of rays (Theorem 2.4)
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Ordinary.Main

/-- Provider of `AhlbergHoffman.ah_2_4` (Part I, Section 7). -/
theorem ah_2_4 (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P) :
    ∃ κ : Cardinal, ∀ᵐ ω ∂P, Cardinal.mk (rays ω 0) = κ :=
  ⟨Cardinal.continuum, (card_rays P hP).mono fun _ h => h 0⟩

end AhlbergHoffman.Ordinary.Main
