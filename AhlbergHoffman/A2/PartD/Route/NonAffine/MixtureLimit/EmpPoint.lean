/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.Shape.Basic
public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.OrbitAverageLimit
public import AhlbergHoffman.Infra.WeakLimit

/-!
# The empirical points and the mixtures `Q_m^#`: measurability, shifts and the shift inequality
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartD

theorem jointShift_empPoint (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (z : ℤ × ℤ) (ω : Config) (u : ℤ × ℤ) :
    jointShift z (empPoint H B ω u) = empPoint H B ω (u + z) := by
  have h : ∀ x : ℤ × ℤ, u + (x + z) = u + z + x := fun x => by abel
  unfold jointShift empPoint cocycleShift
  simp only [latticeShift_latticeShift, h]

instance mixtureLimit_uniformBox_isProbabilityMeasure (N : ℕ) :
    IsProbabilityMeasure (uniformBox N) := by
  constructor
  unfold uniformBox
  rw [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.dirac_apply, smul_eq_mul]
  have hc : ((boxFinset N).card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (card_boxFinset_pos N).ne'
  simp [ENNReal.inv_mul_cancel hc (ENNReal.natCast_ne_top _)]

end AhlbergHoffman.A2.PartD
