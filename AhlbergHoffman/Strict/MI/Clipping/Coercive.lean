/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Clipping.Basic
import CurvatureVariance.Infra.Geodesics.Basic

/-! # Existence after raising one clipped coordinate -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.MI

/-- Exclusion of long cheap paths persists under increasing the clipped weights, and
therefore supplies a first minimizer in the increased environment. -/
theorem exists_selected_of_clip_mono {ω η : Config} {M : ℝ≥0∞} {ε : ℝ}
    (hε : 0 < ε) (hω : ∀ᶠ n : ℕ in atTop, ω ∉ cheapPathEvent M ε n)
    (hle : ∀ e, clipConfig M ω e ≤ clipConfig M η e) (z : ℤ × ℤ) :
    ∃ path : grid.Walk 0 z, IsSelectedGeodesic η M path := by
  have hlong : ∀ᶠ n : ℕ in atTop,
      ∀ (v : CurvatureVariance.Vertex 1)
        (q : (CurvatureVariance.latticeGraph 1).Walk (Bridge.toVertex 0) v),
        q.IsPath → n ≤ q.length →
          ε * n ≤ CurvatureVariance.walkCost (Bridge.configEquiv (clipConfig M η)) q := by
    filter_upwards [hω] with n hn v q hq hlen
    obtain ⟨v, rfl⟩ := Bridge.toVertex.surjective v
    let path := (Bridge.walkEquiv 0 v).symm q
    have hp : path.IsPath := by
      rw [← Bridge.isPath_walkEquiv, Equiv.apply_symm_apply]
      exact hq
    have hplen : n ≤ path.length := by
      rwa [← Bridge.length_walkEquiv, Equiv.apply_symm_apply]
    have hc : ε * path.length < clippedWalkCost ω M path := by
      by_contra hc
      exact hn ⟨v, path, hp, hplen, not_lt.mp hc⟩
    have hm := NNReal.coe_le_coe.mpr (walkCost_mono hle path)
    rw [← clippedWalkCost_eq, ← clippedWalkCost_eq] at hm
    calc ε * n ≤ ε * path.length := mul_le_mul_of_nonneg_left (by exact_mod_cast hplen) hε.le
      _ ≤ clippedWalkCost ω M path := hc.le
      _ ≤ clippedWalkCost η M path := hm
      _ = CurvatureVariance.walkCost (Bridge.configEquiv (clipConfig M η)) q := by
        rw [clippedWalkCost_eq, ← Bridge.walkCost_walkEquiv, Equiv.apply_symm_apply]
  obtain ⟨q, hq, heq⟩ :=
    CurvatureVariance.Infra.Geodesics.exists_isPath_walkCost_eq_passageTime hε hlong
      (Bridge.toVertex z)
  apply exists_isSelectedGeodesic
  refine ⟨(Bridge.walkEquiv 0 z).symm q, ?_, ?_⟩
  · rwa [← Bridge.isPath_walkEquiv, Equiv.apply_symm_apply]
  intro other
  rw [clippedWalkCost_eq, clippedWalkCost_eq, ← Bridge.walkCost_walkEquiv,
    Equiv.apply_symm_apply, heq, ← Bridge.passageTime_eq]
  exact NNReal.coe_le_coe.mpr (AhlbergHoffman.Shape.passageTime_le_walkCost _ other)

theorem clipConfig_update_max_mono (M : ℝ≥0) (ω : Config) (e : Edge) :
    ∀ f, clipConfig M ω f ≤ clipConfig M (Function.update ω e M) f := by
  classical
  intro f
  by_cases h : f = e
  · subst f
    simp only [clipConfig, Function.update_self, clipWeight_coe, min_self]
    exact min_le_right _ _
  · simp only [clipConfig, Function.update_of_ne h]
    exact le_rfl

end AhlbergHoffman.Strict.MI
