/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Infra.Shape.Moments
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.Infra.Shape.Radial
public import AhlbergHoffman.Strict.MI.Shape.Radial

/-!
# The mean passage time dominates the norm

Source: Part I, Section 3 (stationarity and subadditivity; Fatou with rooted shape).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The mean passage time dominates the norm** (Part I, Section 3). For the broader law and a shape norm `μ`,
`E T(A, B) ≥ μ(B - A)` for all lattice sites `A, B` (stationarity moves the root to the origin). -/
theorem le_integral_passageTime (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (A B : ℤ × ℤ) :
    μ.1 (toPlane (B - A)) ≤ ∫ ω, (passageTime ω A B : ℝ) ∂P := by
  obtain ⟨F, hF, hiid, -⟩ := hP.exists_atom_lt_half
  have hA : ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞ := hP.lintegral_sq_min_lt_top
  -- stationarity moves the root to the origin
  have hshift : ∫ ω, (passageTime ω A B : ℝ) ∂P = ∫ ω, (passageTime ω 0 (B - A) : ℝ) ∂P := by
    rw [← (Shape.measurePreserving_shift hiid A).integral_comp'
      (fun ω : Config => (passageTime ω 0 (B - A) : ℝ))]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [Shape.passageTime_shift, zero_add, sub_add_cancel]
  rw [hshift]
  by_cases hz : B - A = 0
  · rw [hz, Shape.toPlane_zero, map_zero]
    exact integral_nonneg fun ω => NNReal.coe_nonneg _
  have hint := Shape.integrable_passageTime hiid hA 0 (B - A)
  -- the radial limit of the passage times is both the shape norm and the infimum of the means
  have hne : (ae P).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero P)
  obtain ⟨ω, h1, h2⟩ := ((Shape.ae_tendsto_passageTime_div hiid hz hint).and hμ).exists
  have heq := tendsto_nhds_unique h1 (Strict.MI.tendsto_radial h2 hz)
  rw [← heq]
  refine (ciInf_le ⟨0, ?_⟩ 0).trans (le_of_eq (by simp))
  rintro _ ⟨n, rfl⟩
  exact div_nonneg (integral_nonneg fun ω => NNReal.coe_nonneg _) (by positivity)

end AhlbergHoffman.Ordinary
