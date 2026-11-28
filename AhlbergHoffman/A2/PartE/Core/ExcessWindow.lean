/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core.Excess

/-!
# The event `A` in the proof of divergence of the excess

Definition for the proof that the excess over the canonical ray diverges.

* `excessWindow G P₁ r₀ r₁` — the event `A = E_{0,P₁} ∩ {r₀ ≤ Φ_{0,P₁} ≤ c}` of the contradiction argument
  (`c = r₀ + δ/2`) with the lower and upper bound `r₀, r₁` as parameters, and with `E_{0,P₁}` replaced by the larger
  event `{P₁ ≠ G(0)[0, |P₁|]}`: the proof uses of `E_{0,P₁}` only that `P₁` is not the prefix of the canonical ray
  `g = G_a(0; ω)`, that `ω ∈ Ω_*` (an almost sure property) and, through `r₀ ≤ Φ` with `r₀` real, that
  the cylinder is nonempty (`Φ = -∞` on the empty cylinder).
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartD

/-- The event `A = {P₁ ≠ G(0)[0, |P₁|], r₀ ≤ Φ_{0,P₁} ≤ r₁}` of the proof that the excess over the canonical ray
diverges, where `G = G_a` is the canonical family and `Φ_{0,P₁} = excessPhi G · 0 P₁` (in `[-∞, ∞]`). -/
def excessWindow (G : Config → Vertex → Ray) (P₁ : List Vertex) (r₀ r₁ : ℝ) : Set Config :=
  {ω | pathPrefix (G ω 0) P₁.length ≠ P₁ ∧ (r₀ : EReal) ≤ excessPhi G ω 0 P₁ ∧
    excessPhi G ω 0 P₁ ≤ (r₁ : EReal)}

theorem mem_excessWindow {G : Config → Vertex → Ray} {P₁ : List Vertex} {r₀ r₁ : ℝ} {ω : Config} :
    ω ∈ excessWindow G P₁ r₀ r₁ ↔ pathPrefix (G ω 0) P₁.length ≠ P₁ ∧
      (r₀ : EReal) ≤ excessPhi G ω 0 P₁ ∧ excessPhi G ω 0 P₁ ≤ (r₁ : EReal) :=
  Iff.rfl

end AhlbergHoffman.A2.PartE
