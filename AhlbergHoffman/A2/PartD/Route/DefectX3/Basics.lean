/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.DefectBasics

/-! # Additivity of the defect along a geodesic ray (X3 S6) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace AhlbergHoffman.A2.PartD

/-- X3 S6: nonnegativity, monotonicity, and the additive increment formula. -/
theorem defect_nonneg_monotone_add {ω : Config} {z : ℕ → ℤ × ℤ}
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω z B) {v : ℤ × ℤ} {g : ℕ → ℤ × ℤ}
    (hg : g ∈ rays ω v) :
    (∀ j, 0 ≤ defect ω B v g j) ∧ Monotone (defect ω B v g) ∧
      ∀ i j, i ≤ j → defect ω B v g j = defect ω B v g i + defect ω B (g i) g j := by
  obtain ⟨hnonneg, hmono⟩ := defect_nonneg_monotone_proof hB hg
  refine ⟨hnonneg, hmono, fun i j hij => ?_⟩
  have hT := R418.passageTime_ray_add hg (Nat.zero_le i) hij
  rw [hg.1] at hT
  have hC := isCocycle_of_isBusemann hB v (g i) (g j)
  unfold defect
  linarith only [hT, hC]

end AhlbergHoffman.A2.PartD
