/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.R413.Lowering.HighEdges
public import AhlbergHoffman.Strict.Statements.Percolation.HalfLeBondCriticalProb
import AhlbergHoffman.Strict.Percolation.Weights.Levels
import AhlbergHoffman.Ordinary.Obligations.Differentiability.LoweringThresholdsAuxGeometry

/-!
# Thresholds for the finite decrease under the broader law

Source: Part I, Section 4 (thresholds a_0<l<h with nu([0,h])<1/2; Harris bound only).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Thresholds for the finite decrease under the broader law** (Part I, Section 4). If the atom of the weight law
`F` at its essential infimum has mass below `1/2`, there are thresholds `a_lo < b_hi` with `F [0, a_lo] > 0`,
`F [0, b_hi]` below the bond threshold (so below `1/2 ≤ p_c`) and `F (b_hi, ∞) > 0`. -/
theorem exists_thresholds_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : F {Strict.weightEssInf F} < 1 / 2) :
    ∃ aLo bHi : ℝ≥0, aLo < bHi ∧ 0 < F (Iic aLo) ∧
      F (Iic bHi) < ENNReal.ofReal (CurvatureVariance.bondCriticalProb 1) ∧ 0 < F (Ioi bHi) := by
  obtain ⟨b, hab, hb⟩ := Strict.Percolation.exists_high_level F hF
  obtain ⟨a, haF, hab'⟩ := exists_between hab
  exact ⟨a, b, hab', LoweringThresholdsAux.measure_Iic_pos_of_essInf_lt F haF,
    hb.trans_le LoweringThresholdsAux.one_half_le_ofReal_bondCriticalProb,
    LoweringThresholdsAux.measure_Ioi_pos_of_measure_Iic_lt_half F hb⟩

end AhlbergHoffman.Ordinary
