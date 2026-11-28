/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core

/-!
# Statements of `Obligations/DetourCost.lean` as propositions

Each `Stmt.Fnnn` below is the statement of the theorem `Fnnn` of `AhlbergHoffman/A2/PartF/Obligations/DetourCost.lean`,
written as a proposition (its binders become a `∀`), with the same imports and scope lines, so that it
elaborates to the theorem's type. A route theorem `Route.Fnnn : Stmt.Fa → … → Stmt.Fnnn` takes the statements of
the theorems it uses as hypotheses; `AhlbergHoffman/A2/PartF/Wired.lean` chains the routes and the theorems
are closed from it. Generated automatically; do not edit by hand.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-- Statement: the detour cost `Δ_{m,k₀}(q; ω)` of a bigeodesic `q` is nonnegative for `m > k₀`. -/
abbrev Stmt.F400 : Prop :=
  ∀ (ω : Config) (q : ℤ → Vertex) (hq : IsBigeodesic ω q) (k₀ m : ℕ)
    (hm : k₀ < m),
    0 ≤ detourCost ω q hq k₀ m hm

/-- Statement: `Δ_∞^{+,k₀}(q; ω) ∈ [0, ∞]` for every bigeodesic `q`, and
`D_max^{+,k₀}(x; I₀, P_*; ω) ∈ {-∞} ∪ [0, ∞]`. -/
abbrev Stmt.F401 : Prop :=
  ∀ (ω : Config),
    (∀ (q : ℤ → Vertex) (hq : IsBigeodesic ω q) (k₀ : ℕ), 0 ≤ detourInfty ω q hq k₀) ∧
      ∀ (x : Vertex) (I : Set Slope) (P : List Vertex),
        detourMax ω x I P = ⊥ ∨ 0 ≤ detourMax ω x I P

/-- Statement: `m ↦ Δ_{m,k₀}(q; ω)` is nondecreasing for `m > k₀` and tends to
`Δ_∞^{+,k₀}(q; ω)`. -/
abbrev Stmt.F402 : Prop :=
  ∀ (ω : Config) (q : ℤ → Vertex) (hq : IsBigeodesic ω q) (k₀ : ℕ),
    (∀ (m m' : ℕ) (hm : k₀ < m) (hmm' : m ≤ m'),
        detourCost ω q hq k₀ m hm ≤ detourCost ω q hq k₀ m' (lt_of_lt_of_le hm hmm')) ∧
      Tendsto (fun n : ℕ => detourCost ω q hq k₀ (k₀ + 1 + n) (by omega)) atTop
        (𝓝 (detourInfty ω q hq k₀))

/-- Statement: the maximal detour cost is covariant under the lattice shifts:
`D_max(0; I, P_* - x; θ_x ω) = D_max(x; I, P_*; ω)`. -/
abbrev Stmt.F403 : Prop :=
  ∀ (ω : Config) (x : Vertex) (I : Set Slope) (P : List Vertex),
    detourMax (latticeShift x ω) 0 I (P.map fun v => v - x) = detourMax ω x I P

/-- Statement: the detour costs `Δ_{m,k₀}(q; ω)` and `Δ_∞^{+,k₀}(q; ω)` are Borel in `(ω, q)` on the
pairs where `q` is a bigeodesic from `x`. -/
abbrev Stmt.F404 : Prop :=
  ∀ (x : Vertex) (k₀ : ℕ),
    (∀ (m : ℕ) (hm : k₀ < m),
        Measurable (fun p : {p : Config × (ℤ → Vertex) //
            p.2 0 = x ∧ Function.Injective p.2 ∧ IsBigeodesic p.1 p.2} =>
          detourCost p.1.1 p.1.2 p.2.2.2 k₀ m hm)) ∧
      Measurable (fun p : {p : Config × (ℤ → Vertex) //
            p.2 0 = x ∧ Function.Injective p.2 ∧ IsBigeodesic p.1 p.2} =>
          detourInfty p.1.1 p.1.2 p.2.2.2 k₀)

end AhlbergHoffman.A2.PartF
