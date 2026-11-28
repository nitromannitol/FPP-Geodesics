/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Integrator.OwnerSides
public import AhlbergHoffman.Strict.R415.Integrator.GeometryChoices
import Mathlib.Tactic

/-! # Joint ordered choices for the pure side conditions

The structural bounds are enlarged before any request. For each request:
δ, Kδ, ζ, extraction error, access threshold, lower cap, finite menu,
exceptional tolerances, and finally nearby rational directions are chosen.
No random estimate is assumed or proved by this numeric construction.
-/

@[expose] public noncomputable section

open Set
open scoped Classical

namespace AhlbergHoffman.Strict.R415.Integrator

open Recipes

variable {μ : PlaneNorm}

/-- Positive exceptional tolerances exist even when the finite coefficient
is negative. We use absolute values only to choose a sufficiently small one. -/
private theorem exists_positive_multiplier (x e : ℝ) (he : 0 < e) :
    ∃ t : ℝ, 0 < t ∧ x * t ≤ e := by
  let t := e / (|x| + 1)
  have ht : 0 < t := div_pos he (by positivity)
  refine ⟨t, ht, ?_⟩
  have h := (div_le_iff₀ (by positivity : 0 < |x| + 1)).mpr
    (show x * e ≤ e * (|x| + 1) by
      have hh := mul_le_mul_of_nonneg_right (le_abs_self x) he.le
      nlinarith only [hh, he])
  simpa only [t, mul_div_assoc] using h

/-- The mesh must contain s, the midpoint s/2, and every additional
rational offset in use, and be fine enough for the link rows. This is a pure
arithmetic condition, not a row-law or gauge-covariance hypothesis. -/
def PhaseMeshCompatible (s : ℚ) (offsets : Finset ℚ) (m : ℕ+) : Prop :=
  1 / (m : ℚ) < s / 1000 ∧
    ∀ q ∈ insert (s / 2) (insert s offsets), ∃ z : ℤ, (m : ℚ) * q = z

end AhlbergHoffman.Strict.R415.Integrator
