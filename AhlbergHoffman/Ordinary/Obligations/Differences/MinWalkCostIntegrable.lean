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
public import AhlbergHoffman.Ordinary.Obligations.Differences.MinWalkCostIntegrableAuxTail

/-!
# The minimum of three independent walk costs is integrable

Source: Part I, Section 7 (P(D_j > t) ≤ k0³ P(t_e > t/k0)³ = k0³ P(Y > t/k0)^{3/4} = O(t^{-3/2}), so D_j is integrable).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The minimum of three independent walk costs is integrable** (Part I, Section 7). Under the broader law, if three
walks between the same two sites have pairwise disjoint edge sets, the minimum of their costs is integrable. -/
theorem integrable_min_walkCost_of_disjoint_edges (P : Measure Config) [IsProbabilityMeasure P]
    (hP : BroaderLaw P) {x y : ℤ × ℤ} (γ : Fin 3 → grid.Walk x y)
    (hγ : ∀ i j, i ≠ j → ∀ e ∈ (γ i).edges, e ∉ (γ j).edges) :
    Integrable (fun ω => ((min (walkCost ω (γ 0)) (min (walkCost ω (γ 1)) (walkCost ω (γ 2))) : ℝ≥0) : ℝ)) P := by
  obtain ⟨F, -, hiid, -, hmom⟩ := hP
  have hdisj : ∀ i j, i ≠ j → Disjoint (Shape.walkEdgeSet (γ i)) (Shape.walkEdgeSet (γ j)) :=
    fun i j hij => Set.disjoint_left.2 fun e he he' => hγ i j hij e.1 he he'
  exact MinWalkCostIntegrableAux.integrable_minCost3 hiid hmom γ hdisj

end AhlbergHoffman.Ordinary
