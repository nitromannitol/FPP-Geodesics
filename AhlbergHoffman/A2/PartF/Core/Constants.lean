/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.DownwardFiniteEnergy

/-!
# The constants of the finite-energy clause of Assumption A2

The finite-energy clause of Assumption A2 fixes constants `t₀, δ₀, γ > 0`; the A2
statement `HasDownwardFiniteEnergy P` quantifies them existentially. They are used by name in definitions and
statements (heavy edges `ω_e > t₀` in the later arguments, `M_* = max(t₀, 4A₀/γ) + 1`, the threshold `δ₀` of
the redraws), so the statements take them as binders with the hypothesis `IsA2Constants P t₀ δ₀ γ`: the body of
`HasDownwardFiniteEnergy P` at these constants (`hasDownwardFiniteEnergy_iff`).

* `IsA2Constants P t₀ δ₀ γ` — `t₀, δ₀, γ > 0` satisfy parts (a) and (b) of that clause.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

/-- **The constants of the finite-energy clause of A2**: `t₀, δ₀, γ > 0`; (a) for every edge `e`, almost
surely `P(ω_e < t₀ - δ₀ | ω_f, f ≠ e) > δ₀`; (b) with probability `1 - o(1)` as `n → ∞`, every geodesic path from
`∂[-n, n]²` to `∂[-2n, 2n]²` has more than `γ` times its length edges with `ω_e > t₀`. This is the body of
`HasDownwardFiniteEnergy P` at the given constants. -/
def IsA2Constants (P : Measure Config) (t₀ δ₀ γ : ℝ) : Prop :=
  0 < t₀ ∧ 0 < δ₀ ∧ 0 < γ ∧
    (∀ e : Edge, ∀ᵐ ω ∂P, δ₀ < condExp (otherEdges e) P
      ({ω' : Config | (ω' e : ℝ) < t₀ - δ₀}.indicator fun _ => (1 : ℝ)) ω) ∧
    Tendsto (fun n : ℕ => P {ω | ∀ x y : ℤ × ℤ, max |x.1| |x.2| = n →
      max |y.1| |y.2| = 2 * n → ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p →
        γ * p.length < (p.darts.countP fun d => t₀ < (ω ⟨d.edge, d.edge_mem⟩ : ℝ) : ℕ)})
      atTop (𝓝 1)

/-- Clause (vii) of A2 is the existence of its constants. -/
theorem hasDownwardFiniteEnergy_iff (P : Measure Config) :
    HasDownwardFiniteEnergy P ↔ ∃ t₀ δ₀ γ : ℝ, IsA2Constants P t₀ δ₀ γ :=
  Iff.rfl

end AhlbergHoffman.A2.PartF
