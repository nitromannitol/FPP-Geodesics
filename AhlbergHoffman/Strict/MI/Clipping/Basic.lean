/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Selection.Theorem

/-! # The pointwise clipping lift -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.MI

/-- The excess `(τ-M)₊` at each edge, expressed as nonnegative truncated subtraction. -/
def excessConfig (M : ℝ≥0) (ω : Config) : Config := fun e => ω e - M

/-- The excess summed along the actual walk, with traversal multiplicity. -/
def excessCost (M : ℝ≥0) (ω : Config) {u v : ℤ × ℤ} (path : grid.Walk u v) : ℝ≥0 :=
  walkCost (excessConfig M ω) path

/-- The mean clipped passage time `g_M(z)` under the original environment law. -/
def meanClippedPassageTime (P : Measure Config) (M : ℝ≥0∞) (z : ℤ × ℤ) : ℝ :=
  ∫ ω, (passageTime (clipConfig M ω) 0 z : ℝ) ∂P

theorem clipWeight_coe (M t : ℝ≥0) : clipWeight (M : ℝ≥0∞) t = min t M := by
  rw [clipWeight, ← ENNReal.coe_min, ENNReal.toNNReal_coe]

theorem clipWeight_le (M : ℝ≥0∞) (t : ℝ≥0) : clipWeight M t ≤ t := by
  apply ENNReal.coe_le_coe.mp
  rw [coe_clipWeight]
  exact min_le_left _ _

theorem clipWeight_add_excess (M t : ℝ≥0) : clipWeight (M : ℝ≥0∞) t + (t - M) = t := by
  rw [clipWeight_coe]
  rcases le_total t M with h | h
  · rw [min_eq_left h, tsub_eq_zero_of_le h, add_zero]
  · rw [min_eq_right h, add_tsub_cancel_of_le h]

theorem walkCost_add (ω η : Config) {u v : ℤ × ℤ} (path : grid.Walk u v) :
    walkCost (fun e => ω e + η e) path = walkCost ω path + walkCost η path := by
  induction path with
  | nil => simp only [walkCost, SimpleGraph.Walk.darts_nil, List.map_nil, List.sum_nil, add_zero]
  | cons h path ih =>
    simp only [AhlbergHoffman.Shape.walkCost_cons, ih]
    abel

theorem walkCost_mono {ω η : Config} (hle : ∀ e, ω e ≤ η e) {u v : ℤ × ℤ}
    (path : grid.Walk u v) : walkCost ω path ≤ walkCost η path := by
  induction path with
  | nil => exact le_rfl
  | cons h path ih =>
    simpa only [AhlbergHoffman.Shape.walkCost_cons] using add_le_add (hle _) ih

/-- The exact decomposition of every finite walk cost, without an optimality assumption. -/
theorem walkCost_eq_clipped_add_excess (M : ℝ≥0) (ω : Config) {u v : ℤ × ℤ}
    (path : grid.Walk u v) :
    walkCost ω path = walkCost (clipConfig M ω) path + excessCost M ω path := by
  rw [excessCost, ← walkCost_add]
  congr 1
  funext e
  exact (clipWeight_add_excess M (ω e)).symm

theorem passageTime_mono {ω η : Config} (hle : ∀ e, ω e ≤ η e) (u v : ℤ × ℤ) :
    passageTime ω u v ≤ passageTime η u v := by
  obtain ⟨path, _, _⟩ := CurvatureVariance.Infra.FPP.exists_isPath_length_eq_l1Dist
    (Bridge.toVertex u) (Bridge.toVertex v)
  have : Nonempty (grid.Walk u v) := ⟨(Bridge.walkEquiv u v).symm path⟩
  apply le_ciInf
  intro p
  exact (AhlbergHoffman.Shape.passageTime_le_walkCost ω p).trans (walkCost_mono hle p)

theorem selected_cost_eq_clippedPassageTime {ω : Config} {M : ℝ≥0∞} {u v : ℤ × ℤ}
    {path : grid.Walk u v} (hp : IsSelectedGeodesic ω M path) :
    clippedWalkCost ω M path = (passageTime (clipConfig M ω) u v : ℝ) := by
  rw [clippedWalkCost_eq]
  have : Nonempty (grid.Walk u v) := ⟨path⟩
  have hmin : walkCost (clipConfig M ω) path ≤ passageTime (clipConfig M ω) u v := by
    apply le_ciInf
    intro other
    exact NNReal.coe_le_coe.mp (by simpa only [clippedWalkCost_eq] using hp.2.1 other)
  exact congrArg NNReal.toReal
    (le_antisymm hmin (AhlbergHoffman.Shape.passageTime_le_walkCost _ path))

/-- The two pointwise inequalities of the lifting lemma for clipped weights. -/
theorem passageTime_clipping_lift {M : ℝ≥0} {ω : Config} {u v : ℤ × ℤ}
    {path : grid.Walk u v} (hp : IsSelectedGeodesic ω (M : ℝ≥0∞) path) :
    passageTime (clipConfig M ω) u v ≤ passageTime ω u v ∧
      (passageTime ω u v : ℝ) ≤ (passageTime (clipConfig M ω) u v : ℝ) + excessCost M ω path := by
  refine ⟨passageTime_mono (fun e => clipWeight_le M (ω e)) u v, ?_⟩
  have h := NNReal.coe_le_coe.mpr (AhlbergHoffman.Shape.passageTime_le_walkCost ω path)
  rw [walkCost_eq_clipped_add_excess M ω path, NNReal.coe_add,
    ← clippedWalkCost_eq, selected_cost_eq_clippedPassageTime hp] at h
  exact h

end AhlbergHoffman.Strict.MI
