/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Output.Selection
import Mathlib.Tactic
import Mathlib.Data.Set.Finite.List

/-! # The link minimum is attained

The link value is an attained minimum over vertex-ended
competitors: with nonnegative weights, loop deletion does not increase
cost, and band and drawdown constraints survive loop deletion because it retains a
subsequence of the traversal order.

The admissibility of a link route (`RouteGood`) can be read on the list of darts of the
walk: band and strip bounds on every dart, the drawdown bound within each dart
and between every ordered pair of darts. These conditions pass to every sublist of darts. The
loop-erased walk `bypass` has a sublist of the darts (`darts_bypass_sublist_darts`), costs no
more, and is self-avoiding. Hence every admissible code reduces to an admissible
self-avoiding code of no larger value with the same wall occurrences. When the vertices of
admissible routes lie in a finite set and only finitely many wall occurrences occur, the
reduced codes form a finite set, which contains a minimizer: the link minimum is attained,
and the selected link realizes it. This file defines the point at a fraction of a dart
(`dartPoint`) and identifies the points of a finite walk with those of its darts
(`finiteWalkPoint_eq_dartPoint`).
-/

@[expose] public noncomputable section

open Set
open scoped Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Output

open Deterministic.Slots Recipes.Primary

/-- The point at fraction `θ` of a dart. -/
def dartPoint (d : grid.Dart) (θ : unitInterval) : Plane :=
  (1 - (θ : ℝ)) • toPlane d.fst + (θ : ℝ) • toPlane d.snd

theorem finiteWalkPoint_eq_dartPoint {x y : ℤ × ℤ} (p : grid.Walk x y) (k : Fin p.length)
    (θ : unitInterval) :
    finiteWalkPoint p k θ =
      dartPoint (p.darts[(k : ℕ)]'(by rw [SimpleGraph.Walk.length_darts]; exact k.2)) θ := by
  rw [SimpleGraph.Walk.darts_getElem_eq_getVert]
  rfl

section Darts

variable (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (n row L U band back : ℝ)

variable {frame n row L U band back}

end Darts

/-! ### Loop erasure -/

variable {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {n row L U band back : ℝ}

/-! ### Sufficient conditions: the band and strip, and wall tracking -/

end AhlbergHoffman.Strict.R415.Recipes.Output
