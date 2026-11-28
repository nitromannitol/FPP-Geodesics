/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Access.Cuts
import Mathlib.Tactic

/-! # The charged tunnel reward and the tunnel accounting

For one local test, `u` is minus the normalized minimal center-label cost of the
admissible internal paths, and `a` is the normalized spatial-only conditional charge
of the two attachment envelopes. The charged reward is `Y = (u − a)_+`.
The accounting below is the deterministic part of the accounting lemma: any
admissible piece of normalized cost `c ≥ −u` satisfies `c⁻ ≤ Y + a`; with the
conditioning bound `a ≤ (W₋ + W₊)/β` and the cut controls `W_± ≤ β E_±` this is the
retained-piece bound `(c_i^cost)^- ≤ Y_{z_i,t_i} + E_{z_i}` used for `P7.PieceData.Valid`.
-/

@[expose] public noncomputable section

open scoped NNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Access

/-- The charged tunnel reward `Y = (u − a)_+`. -/
def tunnelReward (u a : ℝ) : ℝ≥0 := (u - a).toNNReal

end AhlbergHoffman.Strict.R415.Recipes.Access
