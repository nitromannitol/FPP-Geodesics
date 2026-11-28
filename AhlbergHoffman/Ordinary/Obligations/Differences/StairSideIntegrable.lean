/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Ordinary.Core.Staircase
import AhlbergHoffman.Ordinary.Obligations.Differences.StairSideWalks
import AhlbergHoffman.Ordinary.Obligations.Differences.MinWalkCostIntegrable
import AhlbergHoffman.Infra.Shape.Cylinder

/-!
# Integrability of the side passage time

Source: Part I, Section 7 (the side passage time D_j = D(w_j, w_{j+1}) is finite and integrable).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Integrability of the side passage time** (Part I, Section 7). On each closed side `H` of the staircase of
`q = (a, b)` the internal passage time between consecutive period points `0` and `Q` is finite for every
configuration and, under the broader law, integrable. -/
theorem integrable_passageTimeIn_stairSide (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (a : ℕ+) (b : ℕ) (hb : b ≤ a) {H : Set (ℤ × ℤ)} (hH : H = stairUpper a b ∨ H = stairLower a b) :
    (∀ ω : Config, passageTimeIn ω H (stairVertex a b 0) (stairVertex a b (4 * a + 4 * b)) < ⊤) ∧
      Integrable (fun ω => (passageTimeIn ω H (stairVertex a b 0) (stairVertex a b (4 * a + 4 * b))).toReal) P := by
  obtain ⟨γ, hγH, hγd⟩ := exists_disjoint_walks_mem_stairSide a b hb hH
  have hle : ∀ ω : Config, ∀ i, passageTimeIn ω H (stairVertex a b 0) (stairVertex a b (4 * a + 4 * b)) ≤
      (walkCost ω (γ i) : ℝ≥0∞) := fun ω i => passageTimeIn_le_walkCost ω (γ i) (hγH i)
  refine ⟨fun ω => (hle ω 0).trans_lt ENNReal.coe_lt_top, ?_⟩
  have hmeas : Measurable fun ω : Config =>
      passageTimeIn ω H (stairVertex a b 0) (stairVertex a b (4 * a + 4 * b)) := by
    have : Countable (grid.Walk (stairVertex a b 0) (stairVertex a b (4 * a + 4 * b))) :=
      SimpleGraph.Walk.support_injective.countable
    unfold passageTimeIn
    refine Measurable.iInf fun p => Measurable.iInf_Prop _ ?_
    exact (Shape.measurable_walkCost p).coe_nnreal_ennreal
  refine (integrable_min_walkCost_of_disjoint_edges P hP γ hγd).mono' hmeas.ennreal_toReal.aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have hmin : passageTimeIn ω H (stairVertex a b 0) (stairVertex a b (4 * a + 4 * b)) ≤
      ((min (walkCost ω (γ 0)) (min (walkCost ω (γ 1)) (walkCost ω (γ 2))) : ℝ≥0) : ℝ≥0∞) := by
    rcases min_choice (walkCost ω (γ 0)) (min (walkCost ω (γ 1)) (walkCost ω (γ 2))) with h | h <;>
      rw [h]
    · exact hle ω 0
    · rcases min_choice (walkCost ω (γ 1)) (walkCost ω (γ 2)) with h' | h' <;> rw [h']
      · exact hle ω 1
      · exact hle ω 2
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (by simpa using hmin)

end AhlbergHoffman.Ordinary
