/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core.Paths
public import Mathlib.Logic.Encodable.Basic

/-!
# The constrained classes of capped connector fusion

Definitions for the proof of the fusion proposition, used by `Obligations/FusionSteps.lean`.
The class `S(ω, v, Q, C)` is the constrained class without caps.
-/

@[expose] public section

open Set
open scoped NNReal

namespace AhlbergHoffman.A2.PartD

/-- A *connector* `(x, π, q)`: a source `x`, the finite path `π = [π₁, …, π_ℓ]` after `x`, and
the index `q` of the ray vertex where the path ends. -/
abbrev Connector : Type := (ℤ × ℤ) × List (ℤ × ℤ) × ℕ

/-- The connector condition: the path `π` from `x` ends at `h q`, and `π` followed by the
suffix of `h` is a geodesic ray from `x`. -/
def ConnectorOK (ω : Config) (h : ℕ → ℤ × ℤ) (c : Connector) : Prop :=
  (c.1 :: c.2.1).getLast (List.cons_ne_nil _ _) = h c.2.2 ∧
    connectorRay c.1 c.2.1 h c.2.2 ∈ rays ω c.1

/-- The constrained class `S(ω, v, Q, C)` of the fusion proposition without caps: the rays from
`v` in the prefix cylinder `Cyl_v(Q)` satisfying every connector condition of `C`. -/
def fusionClass (ω : Config) (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector) : Set (ℕ → ℤ × ℤ) :=
  {h | h ∈ cyl ω v Q ∧ ∀ c ∈ C, ConnectorOK ω h c}

/-- The path `g` traverses the edge `e` (in either direction). -/
def RayUsesEdge (g : ℕ → ℤ × ℤ) (e : Edge) : Prop :=
  ∃ k, s(g k, g (k + 1)) = (e : Sym2 (ℤ × ℤ))

open Classical in
/-- The configuration `ω` with the weight of the edge `e` replaced by `s` (the lowering of the edge weight in the fusion argument). -/
noncomputable def lowerEdge (ω : Config) (e : Edge) (s : ℝ≥0) : Config := Function.update ω e s

/-- Lexicographic order on paths, comparing at the first differing index the codes of the vertices in a fixed
enumeration of `ℤ²` (the "least member in the lexicographic order of prefix codes"). -/
def LexLE (f g : ℕ → ℤ × ℤ) : Prop :=
  f = g ∨ ∃ k, (∀ i < k, f i = g i) ∧ Encodable.encode (f k) < Encodable.encode (g k)

/-- The failure of coalescence for one source `x` (the bad event of the fusion argument): the class is nonempty but
no member has a coalescing geodesic ray from `x`. -/
def FusionFailure (ω : Config) (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector) (x : ℤ × ℤ) : Prop :=
  (fusionClass ω v Q C).Nonempty ∧ ∀ g ∈ fusionClass ω v Q C, ∀ ρ ∈ rays ω x, ¬ Coalesce ρ g

/-- The bad event of the fusion argument for the gap `J = (a, b)` with canonical families `Ga, Gb`: the cylinder lies
in `𝒪_J(v)` and `FusionFailure` holds. -/
def gapFailureSet (Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (v : ℤ × ℤ) (Q : List (ℤ × ℤ))
    (C : List Connector) (x : ℤ × ℤ) : Set Config :=
  {ω | (∀ g ∈ cyl ω v Q, EndsCCW (Ga ω v) g (Gb ω v)) ∧ FusionFailure ω v Q C x}

end AhlbergHoffman.A2.PartD
