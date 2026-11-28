/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.Statements.WalkCost

/-!
# Lattice half-planes and the restricted passage time

Definitions for the finite-edit defect lemma and for the restricted-drift estimate in the proof of
the fixed-ray theorem.

* `halfPlane n c = {x ∈ ℤ² : n · x ≥ c}`, the lattice half-plane with integer normal `n` (the
  forward half-plane of an axial or diagonal normal and its translates);
* `passageTimeIn ω H x y = T_H(x, y)`, the infimum of the costs of the walks from `x` to `y` inside `H`
  (`⊤` when there is none), the restricted metric `T_H`.

The restricted Busemann function between boundary sites is `IsSiteBusemann` (`Core/Defect.lean`).
-/

@[expose] public section

open Filter
open scoped ENNReal NNReal Topology

namespace AhlbergHoffman.A2.PartD

/-- The lattice half-plane `H = {x ∈ ℤ² : n · x ≥ c}` with integer normal `n`. -/
def halfPlane (n : ℤ × ℤ) (c : ℤ) : Set (ℤ × ℤ) :=
  {x | c ≤ n.1 * x.1 + n.2 * x.2}

/-- The restricted passage time `T_H(x, y)`: the infimum of the costs of the walks from `x` to `y` all of
whose vertices lie in `H`, `⊤` when there is none. -/
noncomputable def passageTimeIn (ω : Config) (H : Set (ℤ × ℤ)) (x y : ℤ × ℤ) : ℝ≥0∞ :=
  ⨅ (p : grid.Walk x y) (_ : ∀ z ∈ p.support, z ∈ H), (walkCost ω p : ℝ≥0∞)

theorem mem_halfPlane {n : ℤ × ℤ} {c : ℤ} {x : ℤ × ℤ} : x ∈ halfPlane n c ↔ c ≤ n.1 * x.1 + n.2 * x.2 :=
  Iff.rfl

theorem passageTimeIn_le_walkCost {ω : Config} {H : Set (ℤ × ℤ)} {x y : ℤ × ℤ} (p : grid.Walk x y)
    (hp : ∀ z ∈ p.support, z ∈ H) : passageTimeIn ω H x y ≤ walkCost ω p :=
  iInf₂_le p hp

theorem passageTime_le_passageTimeIn (ω : Config) (H : Set (ℤ × ℤ)) (x y : ℤ × ℤ) :
    (passageTime ω x y : ℝ≥0∞) ≤ passageTimeIn ω H x y := by
  refine le_iInf₂ fun p _ => ?_
  exact_mod_cast (ciInf_le (OrderBot.bddBelow _) p : passageTime ω x y ≤ walkCost ω p)

end AhlbergHoffman.A2.PartD
