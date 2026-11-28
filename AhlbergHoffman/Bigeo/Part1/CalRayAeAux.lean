/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part1.CalRayAux
public import AhlbergHoffman.R418.Allrays.Main
public import AhlbergHoffman.R418.Deductions.Basic
public import AhlbergHoffman.Statements.Main.AePosAndExistsUniqueGeodesic

/-!
# Calibrated rays from every vertex, almost surely

The existence of calibrated rays from every vertex (`exists_calibrated_ray`), restated as a helper so that
helper modules of `Obligations/Exceptional.lean` can use it without importing that module (no import
cycle).
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.Bigeo.Part1

theorem ae_exists_calibrated_ray (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ (y : ℤ × ℤ), ∀ p ∈ rays ω y, ∀ ρ : Plane →L[ℝ] ℝ, BusemannLinearTo ω p ρ →
      ∀ B : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω p B → ∀ x : ℤ × ℤ,
        ∃ q ∈ rays ω x, (∀ j, (passageTime ω x (q j) : ℝ) = B x (q j)) ∧ BusemannLinearTo ω q ρ := by
  have hsmooth := R418.Deductions.smooth hP hμ
  filter_upwards [ae_pos_and_existsUnique_geodesic P hP, R418.Allrays.allrays hP hμ hsmooth]
    with ω h1 h2
  intro y p hp ρ hρ B hB x
  obtain ⟨q, hq, hcal⟩ := exists_calibrated_ray_of_pos h1.1 h1.2 hp hB x
  obtain ⟨σ, -, hσ, -⟩ := (h2 x).1 q hq
  exact ⟨q, hq, hcal, (eq_of_calibrated hB hcal hρ hσ) ▸ hσ⟩

end AhlbergHoffman.Bigeo.Part1
