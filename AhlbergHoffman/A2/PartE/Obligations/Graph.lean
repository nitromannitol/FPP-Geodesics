/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.PartE.Core
import AhlbergHoffman.A2.PartE.Route.FusionCollectionFinal
import AhlbergHoffman.A2.PartE.Route.T2GraphTop

/-!
# Interior tight graphs

The arrow fields `𝒢_u(ω)` are a `ContourField` with the specification `IsContourGraph`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-- **Interior tight graphs.** Assume A2, let `J = (a, b)` be a component of `𝒮 \ D` with canonical families `G_a`, `G_b`, and let `D` be variation data for `J` (`IsVarParam`). Then there are arrow fields `𝒢_u(ω)` (`G : ContourField`) that are Borel in `(ω, u)`, almost surely `b_u`-tight with rays in `𝒪_J(x)` for every `u ∈ K(ω) ∩ (0, 𝔏(ω))` and every root `x`, and `(θ_z, r_z)`-covariant (`IsContourGraph`). The argument: the nonempty compact sets `𝓘_u^*(x; ω)` of `b_u`-tight rays between the applicable all-root coalescent ends of `𝒜_J^cnt(ω)` (prefix cluster points of the approximants of the fusion proposition), the first-neighbour rule, the Arsenin–Kunugui theorem for Borel measurability, and concatenation for membership of the trajectories in `𝓘_u^*`. -/
theorem exists_isContourGraph (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) :
    ∃ G : ContourField, IsContourGraph P Ga Gb D G := by
  exact exists_isContourGraph_route P hP hab hGa hGb hD

/-- **The countable Borel covariant collection `𝒜_J^cnt(ω)`.**
Assume A2 and let `J = (a, b)` be a component of `𝒮 \ D` with canonical families `G_a`, `G_b`. There is a
sequence `(F_i(ω))_{i ∈ ℕ}` of families of rays, Borel in `ω` at every index and vertex, such that (1) the
collection is covariant: for every `z` a fixed bijection `π_z` of the indices gives `F_i(θ_z ω)(x) = F_{π_z i}(ω)(x + z) - z`
for every `ω`, `i`, `x`; (2) almost surely, if `𝒪_J ≠ ∅`, every `F_i(ω)` is an all-root coalescent end with every
representative in `𝒪_J`, and (3) almost surely, every interior ray `h ∈ 𝒪_J(v)` is approximated by members: for every
prefix length `n`, finite set `Fs` and `ε > 0` some `F_i(ω)(v)` shares the first `n + 1` vertices of `h` and has
Busemann values `B(v, z)` within `ε` of those of `h` on `Fs`. The argument: the selection by the cut-order least member
is intrinsic; in Lean the collection of all lattice translates
`x ↦ H_k(θ_z ω)(x - z) + z` (`k ∈ ℕ`, `z ∈ ℤ²`) of the non-covariant capped fusion collection `H` is covariant
as a set (index `(k, z) ↦ (k, z + w)`), consists of all-root ends in `𝒪_J` by the covariance of `G_a`, `G_b` and of
the rays, and inherits the approximation from its members with `z = 0`. The conclusion is the specification
`IsFusionCollection`, which spells out (1)–(3). -/
theorem exists_covariant_fusionCollection (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b) {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) :
    ∃ F : Config → ℕ → Vertex → Ray, IsFusionCollection P Ga Gb F := by
  exact exists_covariant_fusionCollection_route P hP hGa hGb

end AhlbergHoffman.A2.PartE
