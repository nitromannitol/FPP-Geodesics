/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Config

/-!
# The two independent full-plane completions

Source: Part I, Section 11: "In the signed frame for `J`, keep the physical weights on
all edges wholly in `H⁺ = {x₂ ≥ 0}` and fill every other edge with fresh independent weights. Call this full-plane
environment `ω⁺`. Do the same in `H⁻ = {x₂ ≤ −1}` with a separate independent filling to obtain `ω⁻`."
The completions are written here in the standard frame; other frames are reached by a lattice symmetry of the
configuration.
-/

@[expose] public section

namespace AhlbergHoffman.Ordinary

/-- **Upper completion** (Part I, Section 11): the physical weight `ω e` on every edge with both endpoints in
`H⁺ = {x₂ ≥ 0}`, and the filling weight `ξ e` on every other edge. -/
noncomputable def upperCompletion (ω ξ : Config) : Config := fun e =>
  haveI := Classical.dec (∀ v ∈ (e : Sym2 (ℤ × ℤ)), 0 ≤ v.2)
  if ∀ v ∈ (e : Sym2 (ℤ × ℤ)), 0 ≤ v.2 then ω e else ξ e

/-- **Lower completion** (Part I, Section 11): the physical weight `ω e` on every edge with both endpoints in
`H⁻ = {x₂ ≤ −1}`, and the filling weight `ξ e` on every other edge. -/
noncomputable def lowerCompletion (ω ξ : Config) : Config := fun e =>
  haveI := Classical.dec (∀ v ∈ (e : Sym2 (ℤ × ℤ)), v.2 ≤ -1)
  if ∀ v ∈ (e : Sym2 (ℤ × ℤ)), v.2 ≤ -1 then ω e else ξ e

/-- On an edge with both endpoints in `{x₂ ≥ 0}` the upper completion keeps the physical weight. -/
theorem upperCompletion_apply_of (ω ξ : Config) {e : Edge} (h : ∀ v ∈ (e : Sym2 (ℤ × ℤ)), 0 ≤ v.2) :
    upperCompletion ω ξ e = ω e := by
  simp only [upperCompletion, eq_true h, ↓reduceIte]

/-- On an edge with an endpoint below `{x₂ ≥ 0}` the upper completion uses the filling weight. -/
theorem upperCompletion_apply_of_not (ω ξ : Config) {e : Edge} (h : ¬∀ v ∈ (e : Sym2 (ℤ × ℤ)), 0 ≤ v.2) :
    upperCompletion ω ξ e = ξ e := by
  simp only [upperCompletion, eq_false h, ↓reduceIte]

/-- On an edge with both endpoints in `{x₂ ≤ -1}` the lower completion keeps the physical weight. -/
theorem lowerCompletion_apply_of (ω ξ : Config) {e : Edge} (h : ∀ v ∈ (e : Sym2 (ℤ × ℤ)), v.2 ≤ -1) :
    lowerCompletion ω ξ e = ω e := by
  simp only [lowerCompletion, eq_true h, ↓reduceIte]

/-- On an edge with an endpoint above `{x₂ ≤ -1}` the lower completion uses the filling weight. -/
theorem lowerCompletion_apply_of_not (ω ξ : Config) {e : Edge} (h : ¬∀ v ∈ (e : Sym2 (ℤ × ℤ)), v.2 ≤ -1) :
    lowerCompletion ω ξ e = ξ e := by
  simp only [lowerCompletion, eq_false h, ↓reduceIte]

/-- The upper completion is measurable as a function of the pair (physical, filling) of configurations. -/
theorem measurable_upperCompletion : Measurable fun p : Config × Config => upperCompletion p.1 p.2 := by
  refine measurable_pi_iff.2 fun e => ?_
  by_cases h : ∀ v ∈ (e : Sym2 (ℤ × ℤ)), 0 ≤ v.2
  · simp only [upperCompletion_apply_of _ _ h]
    exact (measurable_pi_apply e).comp measurable_fst
  · simp only [upperCompletion_apply_of_not _ _ h]
    exact (measurable_pi_apply e).comp measurable_snd

/-- The lower completion is measurable as a function of the pair (physical, filling) of configurations. -/
theorem measurable_lowerCompletion : Measurable fun p : Config × Config => lowerCompletion p.1 p.2 := by
  refine measurable_pi_iff.2 fun e => ?_
  by_cases h : ∀ v ∈ (e : Sym2 (ℤ × ℤ)), v.2 ≤ -1
  · simp only [lowerCompletion_apply_of _ _ h]
    exact (measurable_pi_apply e).comp measurable_fst
  · simp only [lowerCompletion_apply_of_not _ _ h]
    exact (measurable_pi_apply e).comp measurable_snd

end AhlbergHoffman.Ordinary
