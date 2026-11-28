/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.A2.Core.Gaps
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap

/-!
# Sparse and active corners

A corner `p = w/μ(w) ∈ ∂B` (`r_w^- < r_w^+`) is *sparse* if `D ∩ int I_p` is finite and `𝒪_J = ∅` for
every component `J` of `I_p \ D`, and *active* otherwise (i.e. `|D ∩ int I_p| = ∞` or `𝒪_J ≠ ∅` for some
component `J ⊂ int I_p`).

A component `J = (a, b)` of `I_p \ D` is a component of `𝒮 \ D` (`IsGap D a b`) whose open arc lies in
`I_p` (every supporting functional strictly counterclockwise between `a` and `b` is in `I_p`); `𝒪_J = ∅`
is `GapEmpty P a b`.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2

/-- `p` is a *sparse corner*: a corner such that `D ∩ int I_p` is finite and `𝒪_J = ∅`
for every component `J = (a, b)` of `I_p \ D`. -/
def IsSparseCorner (P : Measure Config) (μ : PlaneNorm) (p : Plane) : Prop :=
  IsCorner μ p ∧ (slopeSet P ∩ supportInterior μ p).Finite ∧
    ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
      (∀ r : Plane →L[ℝ] ℝ, IsSupporting μ r → SlopeCCW a r b → r ∈ supportSet μ p) → GapEmpty P a b

/-- `p` is an *active corner*: a corner that is not sparse. -/
def IsActiveCorner (P : Measure Config) (μ : PlaneNorm) (p : Plane) : Prop :=
  IsCorner μ p ∧ ¬ IsSparseCorner P μ p

end AhlbergHoffman.A2
