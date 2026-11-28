/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.Surface.Coalesce

/-!
# Environmental coalescing families

A2 frozen surface definition. Source: A2-final (`sources/a2/combined.tex`) line 124: "An
*environmental coalescing family* is a measurable map `ω ↦ (G_ω(x))_{x∈ℤ²}` of the weights alone
assigning a ray `G_ω(x)` from `x` to every `x ∈ ℤ²`, translation-covariant in the sense
`G_{θ_z ω}(x) = G_ω(x+z) - z`, such that `P`-almost surely all rays `{G_ω(x) : x ∈ ℤ²}`
coalesce." Rays (line 114) are the frozen A1 `rays`; `θ_z` is the shape-layer `latticeShift`
(line 74). See `docs/LEAN-STATEMENTS.md` for the reading of each clause.

The ray property and the covariance are required almost surely: rays exist on the metric event
(line 288), and covariance is read as for the stationary cocycles of line 296. Measurability is
for the product σ-algebras; a family measurable for the completion agrees almost surely with a
Borel one, which has the same slope.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2

/-- An *environmental coalescing family* (A2-final 124): a measurable map `ω ↦ (G ω x)_{x ∈ ℤ²}`
of the weights alone such that, almost surely, `G ω x` is a geodesic ray from `x` for every `x`,
the family is translation covariant (`G (θ_z ω) x = G ω (x + z) - z`), and all the rays `G ω x`
coalesce. -/
def IsCoalescingFamily (P : Measure Config) (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) : Prop :=
  Measurable G ∧
    (∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, G ω x ∈ rays ω x) ∧
    (∀ᵐ ω ∂P, ∀ x z : ℤ × ℤ, G (latticeShift z ω) x = fun k => G ω (x + z) k - z) ∧
    ∀ᵐ ω ∂P, ∀ x y : ℤ × ℤ, Coalesce (G ω x) (G ω y)

end AhlbergHoffman.A2
