/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Selection.Clipped

/-! # Coordinate competitors and their exact means -/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.MI

variable {P : Measure Config} {F : Measure ℝ≥0}

theorem integrable_walkCost (hPF : IsIIDWeights P F)
    (hF : Integrable (fun t : ℝ≥0 => (t : ℝ)) F) {u v : ℤ × ℤ} (path : grid.Walk u v) :
    Integrable (fun ω => (walkCost ω path : ℝ)) P := by
  have h := CurvatureVariance.Infra.FPP.IsIIDWeights.integrable_walkCost
    ((Bridge.isIIDWeights_map_iff P F).mp hPF) (Bridge.walkEquiv u v path) hF
  rw [integrable_map_equiv] at h
  refine h.congr (ae_of_all _ fun ω => ?_)
  exact congrArg NNReal.toReal (Bridge.walkCost_walkEquiv ω path)

theorem integral_walkCost (hPF : IsIIDWeights P F)
    (hF : Integrable (fun t : ℝ≥0 => (t : ℝ)) F) {u v : ℤ × ℤ} (path : grid.Walk u v) :
    (∫ ω, (walkCost ω path : ℝ) ∂P) = path.length * meanWeight F := by
  have h := CurvatureVariance.Infra.FPP.IsIIDWeights.integral_walkCost
    ((Bridge.isIIDWeights_map_iff P F).mp hPF) (Bridge.walkEquiv u v path) hF
  rw [integral_map_equiv] at h
  have heq : (∫ ω, (walkCost ω path : ℝ) ∂P) =
      ∫ ω, (CurvatureVariance.walkCost (Bridge.configEquiv ω) (Bridge.walkEquiv u v path) : ℝ) ∂P :=
    integral_congr_ae (ae_of_all _ fun ω => congrArg NNReal.toReal
      (Bridge.walkCost_walkEquiv ω path).symm)
  rw [heq, h, Bridge.length_walkEquiv]
  rfl

/-- A coordinate path has exactly `|z|₁` edges, including the zero displacement. -/
theorem exists_coordinate_path (z : ℤ × ℤ) :
    ∃ path : grid.Walk 0 z, path.IsPath ∧ (path.length : ℝ) = latticeL1 z := by
  obtain ⟨path, hp, hlen⟩ := CurvatureVariance.Infra.FPP.exists_isPath_length_eq_l1Dist
    (Bridge.toVertex 0) (Bridge.toVertex z)
  let q := (Bridge.walkEquiv 0 z).symm path
  have hq : Bridge.walkEquiv 0 z q = path := Equiv.apply_symm_apply _ _
  refine ⟨q, ?_, ?_⟩
  · rw [← Bridge.isPath_walkEquiv, hq]
    exact hp
  · have hlength : q.length = path.length := by
      rw [← Bridge.length_walkEquiv, hq]
    rw [hlength, hlen]
    exact l1Dist_toVertex z

theorem clippedWalkCost_le_walkCost (ω : Config) (M : ℝ≥0∞) {u v : ℤ × ℤ}
    (path : grid.Walk u v) : clippedWalkCost ω M path ≤ (walkCost ω path : ℝ) := by
  rw [clippedWalkCost, walkCost, NNReal.coe_list_sum, List.map_map]
  apply List.sum_le_sum
  intro d _
  exact ENNReal.toReal_mono ENNReal.coe_ne_top (min_le_left _ _)

theorem clippedWalkCost_top (ω : Config) {u v : ℤ × ℤ} (path : grid.Walk u v) :
    clippedWalkCost ω ⊤ path = (walkCost ω path : ℝ) := by
  rw [clippedWalkCost_eq]
  have hconfig : clipConfig ⊤ ω = ω := by
    funext e
    rw [clipConfig, clipWeight, min_eq_left le_top, ENNReal.toNNReal_coe]
  rw [hconfig]

end AhlbergHoffman.Strict.MI
