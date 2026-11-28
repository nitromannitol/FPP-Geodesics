/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.GapDefect
public import AhlbergHoffman.A2.PartD.Route.DefectX3.Defect

/-!
# Exact form of the divergent defects at the endpoints of a gap (`ae_defect_eventually_large_proof`)
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartD

/-- **Divergent defects at the endpoints of a gap**: by the divergence part of the finite-edit defect lemma at the
endpoints `a, b` of a gap, almost surely, for every gap, every ray `h` from `0` strictly between `G_a(0)` and `G_b(0)`,
and every `M`, eventually along `h` both defects exceed `3M`. -/
theorem ae_defect_eventually_large_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
      IsCanonicalFamily P (G a) a ∧ IsCanonicalFamily P (G b) b) :
    ∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
      ∀ Ba Bb : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω (G a ω 0) Ba → IsBusemann ω (G b ω 0) Bb →
      ∀ h ∈ rays ω 0, EndsCCW (G a ω 0) h (G b ω 0) → ∀ M : ℝ, ∀ᶠ j in atTop,
        3 * M < (passageTime ω 0 (h j) : ℝ) - Ba 0 (h j) ∧
        3 * M < (passageTime ω 0 (h j) : ℝ) - Bb 0 (h j) :=
  ae_defect_eventually_large_of_defect P hP (fun hG' => ae_defect_tendsto_atTop_proof P hP hG') G hG

end AhlbergHoffman.A2.PartD
