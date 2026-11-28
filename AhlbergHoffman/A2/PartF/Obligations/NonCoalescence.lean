/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.Infra.Planar.TreeOrder
public import AhlbergHoffman.Infra.Planar.Line
import AhlbergHoffman.A2.PartF.Wired

/-!
# The deterministic non-coalescence defect and detour bound

Conventions. The one-sided objects are the data `O : OneSided` with `IsOneSided P μ Q J C O` (`G_{ρ+}(x; ω)` is
`O.Gp ρ ω x`, `B_{ρ+}(x, y; ω)` is `O.Bp ρ ω x y`), and `Q`, `J`, `C` are the net, the chart and the canonical data.
The hypothesis `end(G_{ρ+}(x₂)) ≺ end(G_{ρ+}(x₁))` is `cutLT C J ω x₂ (G_{ρ+}(x₂)) (G_{ρ+}(x₁))` (the
cut order is cut at `Γ⋆ = end(G_{r⋆})`; the root of the reference ray is irrelevant since the end is global). The
statements are almost sure, for all `ρ ∈ D ∩ int(J)` (`slopeSet P ∩ J.int μ`)
and all `x₁, x₂`. The Busemann function `B_{g₂}` of the ray `g₂` is a universally quantified function with
`IsBusemann ω g₂ B₂` (it exists, `R418.exists_isBusemann`, and is unique). The defect is `bDefect ω B₂ x₁ z =
T(x₁, z) - B₂(x₁, z)`. The unique geodesic `G_ω(x₂, x₁)` is any geodesic path (`G.IsPath`, `IsGeodesic ω G`) from `x₂` to
`x₁`; `k₀ = i + 1` for `i` the largest index with `(g₂)_i ∈ V(G_ω(x₂, x₁))` is the index of
the detour bound (the existence of `i` is `exists_last_index_mem_support`). The line `Υ` is `Planar.lineOfRays (G_{-ρ_ℓ}(x₂)) g₂`: the line that comes
in along `G_{-ρ_ℓ}(x₂)` from infinity to the last common vertex `y_fork` and goes out along `g₂`; `L(Υ)` and `R(Υ)` are
`Planar.IsLeftOf`, `Planar.IsRightOf` (the side to the left, right of the direction of travel), and "remote tail" is
"eventually along the ray".

The planar facts used for the sides of `Υ` (that `Υ` is a proper simple curve, and that the order of the ends puts the
remote tails on the stated sides) are proved here for the lattice line `Planar.lineOfRays` (`tails_on_sides_of_curve`).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-- The two rays are disjoint and `G_{ρ+}` follows `g₁`. If
`ρ ∈ D ∩ int(J)` and `end(G_{ρ+}(x₂)) ≺ end(G_{ρ+}(x₁))`, then `V(g₁) ∩ V(g₂) = ∅`, and for every vertex `z = (g₁)_k` of
`g₁`, `G_{ρ+}(z) = g₁[z, ∞)` and `end(G_{ρ+}(z)) = end(g₁) ≻ end(g₂)`. Uses: the definition of the one-sided graphs
(`G_{ρ+}` is a compatible out-degree-1 geodesic graph), the definition of the cut order. Proof: compatibility of the out-degree-1
graph gives `G_{ρ+}(G_{ρ+}(x) k) = G_{ρ+}(x)[k, ∞)`, hence `G_{ρ+}(z) = g₁[z, ∞)`, which coalesces with `g₁` (same end). A common
vertex of `g₁, g₂` would give `g₁[v, ∞) = G_{ρ+}(v) = g₂[v, ∞)`, so the two rays would coalesce and
`end(g₂) = end(g₁)`, contradicting `end(g₂) ≺ end(g₁)` (`cutLT` is irreflexive on equal ends). -/
theorem disjoint_rays_of_cutLT (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x₁ x₂ : Vertex,
      cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁) →
        Disjoint (Set.range (O.Gp ρ ω x₁)) (Set.range (O.Gp ρ ω x₂)) ∧
        ∀ k : ℕ, O.Gp ρ ω (O.Gp ρ ω x₁ k) = (fun n => O.Gp ρ ω x₁ (k + n)) ∧
          cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω (O.Gp ρ ω x₁ k)) := by
  exact Wired.F445 P hP hμ hQ hC hJ hO

/-- The slope is smooth and accumulated from the right. If
`ρ ∈ D ∩ int(J)` and `end(G_{ρ+}(x₂)) ≺ end(G_{ρ+}(x₁))`, then `ρ ∈ D_sm ∩ int(J)` and `ρ ∈ D_acc^+`, so there is a sequence
`q_n ∈ Q ∩ J` with `r(q_n) ↓ r(ρ)`. Uses: the definition of the one-sided objects (`G_{r±} = G_r` for `r ∈ D_bad ∩ int(J)`; the
isolated sides lie in `Q`), the canonical families (`G_r` globally coalescent for `r ∈ D_bad`, all rays of the family
coalesce a.s.), the definition of `D_bad`. Proof: if `ρ ∈ D_bad ∩ int(J)` then `G_{ρ+} = G_ρ` and the rays `G_ρ(x₁), G_ρ(x₂)` coalesce
(`IsCoalescingFamily`), so `end(g₂) = end(g₁)`, contradicting `cutLT`; hence `ρ ∈ D_sm = D ∖ D_bad` (`D ⊇ ρ`). For
`ρ ∈ D_sm ∩ int(J)`, `D_sm ∩ int(J) ⊆ D_acc^- ∩ D_acc^+` (the isolated sides of `D` in `int(J)` are gap endpoints, which lie in `Q ⊆ D_bad`:
`IsSlopeNet`, `IsGap`), which is the definition of `accRight`. -/
theorem smooth_accRight_of_cutLT (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x₁ x₂ : Vertex,
      cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁) →
        ρ ∈ smoothSlopes μ (slopeSet P) Q ∧ ρ ∈ accRight μ (slopeSet P) Q J := by
  exact Wired.F446 P hP hμ hQ hC hJ hO

/-- The line `Υ` and the sides of a remote tail, from the end order. Almost
surely (on the metric configuration, `ae_isMetricConfig`), for any two distinct geodesic rays `a ≠ b` from a common root `v` and any geodesic ray `k`
from any root whose end differs from the ends of `a` and `b` (`¬ Coalesce k a`, `¬ Coalesce k b`): the lattice curve `Planar.lineOfRays a b` (in along
`a` from infinity to the last common vertex, out along `b`) is a simple line (`Planar.IsLine`, a proper bi-infinite simple path), and `k` lies eventually
on the right of it iff the ends of `a, k, b` are in strict counterclockwise cyclic order, and eventually on its left iff the ends of `a, b, k` are
(`EndsCCW`; the side of a remote tail is decided by the end order). In the application `a = G_{-ρ_ℓ}(x₂)`, `b = g₂`, `Υ = lineOfRays a b`. Uses:
`AhlbergHoffman.A2.ae_isMetricConfig`, `AhlbergHoffman.A2.PartB.Transfer.endsCCW_iff_eventually_isRightOf_lineOfRays` (the right-hand equivalence at any root of `k`),
`AhlbergHoffman.Planar.isLine_lineOfRays`, `AhlbergHoffman.Glue.isRay_planar`, `AhlbergHoffman.Glue.treeLike_of_mem_rays`. Proof: on the metric
configuration the rays are planar rays (`isRay_planar`), distinct rays from a common root are tree-like (unique geodesics, `treeLike_of_mem_rays`), so
`lineOfRays a b` is a line (`isLine_lineOfRays`); the second clause is `endsCCW_iff_eventually_isRightOf_lineOfRays`. For the third, apply the second
clause to `(b, a)`: `EndsCCW b k a ↔ ∀ᶠ j, IsRightOf (lineOfRays b a) (k j)`, `EndsCCW b k a ↔ EndsCCW a b k` (cyclic rotation), and the line `lineOfRays b a` is
`lineOfRays a b` traversed backwards (`lineOfRays b a n = lineOfRays a b (-n)`), which exchanges the left and the right neighbours (`IsLeftNeighbor`,
`IsRightNeighbor` are exchanged by reversing the parametrization: `AhlbergHoffman.Planar.isRightOf_neg_iff`), so `IsRightOf (lineOfRays b a) z ↔ IsLeftOf (lineOfRays a b) z`. -/
theorem lineOfRays_isLine_and_eventually_sides (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    ∀ᵐ ω ∂P, ∀ (v x : Vertex) (a b k : Ray), a ∈ rays ω v → b ∈ rays ω v → a ≠ b → k ∈ rays ω x →
      ¬ Coalesce k a → ¬ Coalesce k b →
        Planar.IsLine Planar.squareLattice (Planar.lineOfRays a b) ∧
          (EndsCCW a k b ↔ ∀ᶠ j in atTop, Planar.IsRightOf (Planar.lineOfRays a b) (k j)) ∧
          (EndsCCW a b k ↔ ∀ᶠ j in atTop, Planar.IsLeftOf (Planar.lineOfRays a b) (k j)) := by
  exact Wired.F465 P hP

/-- The end order of the approximating geodesics against `Υ`. If `ρ ∈ D ∩ int(J)` and
`end(G_{ρ+}(x₂)) ≺ end(G_{ρ+}(x₁))`, then `end(G_{-ρ_ℓ}(x₂)) ≠ end(g₂)` (in particular `G_{-ρ_ℓ}(x₂) ≠ g₂`), and for every vertex `z` of `g₁` and every
`q ∈ Q ∩ J` with `r(q) > r(ρ)`, the ends of `G_{-ρ_ℓ}(x₂), G_q(z), g₂` are in strict counterclockwise cyclic order and `G_q(z)` coalesces with neither
`G_{-ρ_ℓ}(x₂)` nor `g₂`. Uses: the canonical families (`G_q(z)` coalesces with `G_q(x₂)`; the order of the canonical families),
the cut order (the chain `Γ⋆ ≺ G_q ≺ g₂ ≺ g₁ ≺ G_{-ρ_ℓ}`), the characterization of ends (`G_β(x) ⪯ g ⪯ G_α(x) ⇔ ρ(g) ∈ D ∩ [α, β]_J`),
the definition of the one-sided rays (`ρ(G_{ρ+}(x)) = ρ`), the ccw circular order of ends, `AhlbergHoffman.A2.PartD.EndsLE.trans`,
`EndsLE.trans_endsLT`, `endsLE_congr` (transitivity of the cut order and its invariance under coalescence), `AhlbergHoffman.A2.PartA.endsCCW_or_endsCCW`. Proof: in the cut order at `Γ⋆ = end(G_{r⋆})`
(`cutLT`, `EndsLT`; an end `≻ Γ⋆` and strict ccw order from `Γ⋆`), `G_q(x₂) ≺ G_{ρ+}(x₂)` for `r(q) > r(ρ)` (since `ρ(G_{ρ+}) = ρ ∈ D ∩ [ρ_ℓ, q]_J` and the slopes differ,
the two rays have different ends: Busemann linearity to different slopes excludes coalescence), `G_{ρ+}(x₂) ≺ G_{ρ_ℓ}(x₂) ≺ G_{-ρ_r}(x₂) ⪯ G_{-ρ_ℓ}(x₂)` (the order of the canonical families and
`ρ(G_{ρ+}) ∈ D ∩ [ρ_ℓ, ρ_r]_J`), and `G_q(z) ≈ G_q(x₂)` (same end: coalescence of the family). By transitivity of the cut order `Γ⋆ ≺ G_q(z) ≺ g₂ ≺ G_{-ρ_ℓ}(x₂)`, i.e. the ends
of `Γ⋆, G_q(z), g₂, G_{-ρ_ℓ}(x₂)` are in strict ccw cyclic order, so those of `G_{-ρ_ℓ}(x₂), G_q(z), g₂` are (a subsequence of a cyclically ordered
quadruple); strictness excludes coalescence of `G_q(z)` with either ray, and `end(g₂) ≠ end(G_{-ρ_ℓ}(x₂))` follows from `g₂ ≺ G_{-ρ_ℓ}(x₂)`. -/
theorem endsCCW_chain_right_of_approximants (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x₁ x₂ : Vertex,
      cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁) →
        C.G (-J.ρl) ω x₂ ≠ O.Gp ρ ω x₂ ∧
        ∀ z ∈ Set.range (O.Gp ρ ω x₁), ∀ q ∈ Q ∩ J.arc μ, Chart.r ρ < Chart.r q →
          EndsCCW (C.G (-J.ρl) ω x₂) (C.G q ω z) (O.Gp ρ ω x₂) ∧
            ¬ Coalesce (C.G q ω z) (C.G (-J.ρl) ω x₂) ∧ ¬ Coalesce (C.G q ω z) (O.Gp ρ ω x₂) := by
  exact Wired.F466 P hP hμ hQ hC hJ hO

/-- The end order of `G_{ρ+}(z)` against `Υ`. If `ρ ∈ D ∩ int(J)` and
`end(G_{ρ+}(x₂)) ≺ end(G_{ρ+}(x₁))`, then for every vertex `z` of `g₁` the ends of `G_{-ρ_ℓ}(x₂), g₂, G_{ρ+}(z)` are in strict counterclockwise cyclic
order, and `G_{ρ+}(z)` coalesces with neither `G_{-ρ_ℓ}(x₂)` nor `g₂`. Uses: `disjoint_rays_of_cutLT` (`G_{ρ+}(z) = g₁[z, ∞)`, so `end(G_{ρ+}(z)) = end(g₁)`),
the order of the canonical families, the cut order, the characterization of ends,
the definition of the one-sided rays, the ccw circular order of ends, `AhlbergHoffman.A2.PartD.EndsLE.trans`, `EndsLE.trans_endsLT`, `endsLE_congr`. Proof: `G_{ρ+}(z) = g₁[z, ∞)` coalesces with `g₁` (`disjoint_rays_of_cutLT`), so has the end of `g₁`, and
`end(g₂) ≺ end(g₁) ≺ end(G_{-ρ_ℓ}(x₂))` (the hypothesis, and `G_{ρ+}(x₁) ≺ G_{ρ_ℓ}(x₁) ≺ G_{-ρ_r}(x₁) ⪯ G_{-ρ_ℓ}(x₁) ≈ G_{-ρ_ℓ}(x₂)` as in `endsCCW_chain_right_of_approximants`). By
transitivity of the cut order the ends of `Γ⋆, g₂, g₁, G_{-ρ_ℓ}(x₂)` are in strict ccw cyclic order (the case `end(g₂) = Γ⋆` is the first alternative of
`EndsLT`), so those of `G_{-ρ_ℓ}(x₂), g₂, g₁` are; strictness gives the two non-coalescences. -/
theorem endsCCW_chain_left_of_gp (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x₁ x₂ : Vertex,
      cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁) →
        ∀ z ∈ Set.range (O.Gp ρ ω x₁),
          EndsCCW (C.G (-J.ρl) ω x₂) (O.Gp ρ ω x₂) (O.Gp ρ ω z) ∧
            ¬ Coalesce (O.Gp ρ ω z) (C.G (-J.ρl) ω x₂) ∧ ¬ Coalesce (O.Gp ρ ω z) (O.Gp ρ ω x₂) := by
  exact Wired.F467 P hP hμ hQ hC hJ hO

/-- The sides of `Υ`. If `ρ ∈ D ∩ int(J)` and
`end(G_{ρ+}(x₂)) ≺ end(G_{ρ+}(x₁))`, then for every vertex `z` of `g₁`, the remote tail of `G_q(z)` lies in `R(Υ)` for every
`q ∈ Q ∩ J` with `r(q) > r(ρ)`, and the remote tail of `G_{ρ+}(z)` lies in `L(Υ)`, where
`Υ = lineOfRays (G_{-ρ_ℓ}(x₂)) g₂`. Uses: `lineOfRays_isLine_and_eventually_sides`, `endsCCW_chain_right_of_approximants`, `endsCCW_chain_left_of_gp`, `AhlbergHoffman.A2.ae_isMetricConfig`, `hC`, `hO`
(the rays `G_r(x) ∈ rays ω x`, `G_{ρ+}(x) ∈ rays ω x`, and `-ρ_ℓ ∈ D`, `D` being closed under `ρ ↦ ρ ∘ Rot`:
`AhlbergHoffman.A2.PartA.exists_mem_slopeSet_planeRot`). Proof: on the almost sure event on which `ω` is a metric configuration, the
conclusions of these three lemmas hold and the canonical and one-sided rays are rays of `ω` from their roots, fix `ρ, x₁, x₂, z` with the hypothesis. Put
`a = G_{-ρ_ℓ}(x₂)`, `b = g₂ = G_{ρ+}(x₂)`, both in `rays ω x₂`, with `a ≠ b` (`endsCCW_chain_right_of_approximants`). For `q ∈ Q ∩ J` with `r(q) > r(ρ)`, the ray `k = G_q(z) ∈ rays ω z` has
`EndsCCW a k b` and does not coalesce with `a`, `b` (`endsCCW_chain_right_of_approximants`), so by the second clause of `lineOfRays_isLine_and_eventually_sides` its remote tail lies on the right of `Υ = lineOfRays a b`. The ray
`k = G_{ρ+}(z) ∈ rays ω z` has `EndsCCW a b k` and does not coalesce with `a`, `b` (`endsCCW_chain_left_of_gp`), so by the third clause of `lineOfRays_isLine_and_eventually_sides` its remote tail lies on the left. -/
theorem tails_on_sides_of_curve (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x₁ x₂ : Vertex,
      cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁) →
        ∀ z ∈ Set.range (O.Gp ρ ω x₁),
          (∀ q ∈ Q ∩ J.arc μ, Chart.r ρ < Chart.r q →
            ∀ᶠ k in atTop,
              Planar.IsRightOf (Planar.lineOfRays (C.G (-J.ρl) ω x₂) (O.Gp ρ ω x₂)) (C.G q ω z k)) ∧
          ∀ᶠ k in atTop,
            Planar.IsLeftOf (Planar.lineOfRays (C.G (-J.ρl) ω x₂) (O.Gp ρ ω x₂)) (O.Gp ρ ω z k) := by
  exact Wired.F447 P hP hμ hQ hC hJ hO

/-- The intersection of an upward and a downward cone is
finite. For all `z, x ∈ ℤ²` and real `H, H'`, `Q^+(z, H) ∩ Q^-(x, H')` is finite (in particular for
`H = H_J(z)`, `H' = H_J(x)`, which are finite). Uses: none (deterministic, `s_J = 1/3 > 0`). Proof: for
`w` in the intersection, adding `w₂ - z₂ ≥ s_J |w₁ - z₁| - H` and `-(w₂ - x₂) ≥ s_J |w₁ - x₁| - H'` gives
`s_J (|w₁ - z₁| + |w₁ - x₁|) ≤ x₂ - z₂ + H + H'`, which bounds `|w₁|`; then `z₂ - H ≤ w₂ ≤ x₂ + H'` bounds `w₂`; so the set
lies in a finite box of `ℤ²`. -/
theorem finite_Qplus_inter_Qminus (z x : Vertex) (H H' : ℝ) : (Qplus z H ∩ Qminus x H').Finite := by
  exact Wired.F448 z x H H'

/-- A geodesic ray from `z` visits a finite set only at bounded indices. Almost surely (on the
metric configuration), for every vertex `z` and every finite set `F` of vertices there is `L` such that for every geodesic ray `g` from `z` and every
`j > L`, `g_j ∉ F` (for `F = K_R` one can take `L_R := max_{v ∈ K_R} |G_ω(z, v)| < ∞`). Uses:
`AhlbergHoffman.A2.ae_isMetricConfig` (positive weights, unique geodesics `G_ω(z, v)`). Proof: if `g_j = v` then the segment `g[0, j]` is a geodesic walk from `z` to
`v` (`IsRay`: every segment is geodesic), hence the unique geodesic `G_ω(z, v)`, so `j = |G_ω(z, v)|`; take `L = max_{v ∈ F} |G_ω(z, v)|` (the maximum over the finite set `F`,
`0` if `F` is empty). -/
theorem exists_bound_visit_index_of_finite (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    ∀ᵐ ω ∂P, ∀ (z : Vertex) (F : Set Vertex), F.Finite →
      ∃ L : ℕ, ∀ g ∈ rays ω z, ∀ j : ℕ, L < j → g j ∉ F := by
  exact Wired.F468 P hP

/-- The approximating geodesics avoid the box and `Υ`'s incoming ray after a vertex of `L(Υ)`. If
`ρ ∈ D ∩ int(J)` and `end(G_{ρ+}(x₂)) ≺ end(G_{ρ+}(x₁))`, then for every vertex `z` of `g₁` and every `M` there is an index `k` such that `u = G_{ρ+}(z)_k` lies in
`L(Υ)` (`Υ = lineOfRays (G_{-ρ_ℓ}(x₂)) g₂`) and, for all `q ∈ Q ∩ J` with `r(q) ↓ r(ρ)` close enough (eventually along `rightFilter μ Q J ρ`), `G_q(z)_k = u` and the tail
`G_q(z)[u, ∞) = (G_q(z)_j)_{j ≥ k}` meets neither `G_{-ρ_ℓ}(x₂)` nor `g₂[0, M]`. Uses: `disjoint_rays_of_cutLT`, `smooth_accRight_of_cutLT` (`ρ ∈ D_acc^+`, the filter
`rightFilter` is the approach `r(q) ↓ r(ρ)`), `tails_on_sides_of_curve` (the remote tail of `G_{ρ+}(z)` lies in `L(Υ)`), `finite_Qplus_inter_Qminus`,
`exists_bound_visit_index_of_finite`, the chart lemma (`G_q(z) ⊆ Q^+(z, H_J(z))` for `q ∈ J ∩ D`,
`G_{-ρ_ℓ}(x₂) ⊆ Q^-(x₂, H_J(x₂))`, `H_J` finite), the definition of the one-sided rays (prefix convergence `G_q(z) → G_{ρ+}(z)` along `rightFilter`). Proof: let `R` be so large that `K_R`
contains `z`, `x₂`, `g₂[0, M]` and `Q^+(z, H_J(z)) ∩ Q^-(x₂, H_J(x₂))` (finite, `finite_Qplus_inter_Qminus`; `H_J` is finite), and let `L_R` be the bound of `exists_bound_visit_index_of_finite` for `z` and the finite
set `K_R`. The ray `G_{ρ+}(z)` is injective, so it leaves `K_R`, and its remote tail lies in `L(Υ)` (`tails_on_sides_of_curve`): choose `k > L_R` with `u = G_{ρ+}(z)_k ∈ L(Υ)`. Along `rightFilter` the
prefixes `G_q(z)[0, k]` and `G_{ρ+}(z)[0, k]` agree eventually, so `G_q(z)_k = u`; for `j ≥ k > L_R`, `G_q(z)_j ∉ K_R` (`exists_bound_visit_index_of_finite`), hence `G_q(z)_j ∉ g₂[0, M]`, and
`G_q(z)_j ∈ Q^+(z, H_J(z))` while `G_{-ρ_ℓ}(x₂) ⊆ Q^-(x₂, H_J(x₂))`, so a common vertex would lie in `Q^+ ∩ Q^- ⊆ K_R`, impossible. -/
theorem exists_tail_avoiding_curve_of_approximants (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x₁ x₂ : Vertex,
      cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁) →
        ∀ z ∈ Set.range (O.Gp ρ ω x₁), ∀ M : ℕ, ∃ k : ℕ,
          Planar.IsLeftOf (Planar.lineOfRays (C.G (-J.ρl) ω x₂) (O.Gp ρ ω x₂)) (O.Gp ρ ω z k) ∧
          ∀ᶠ q in rightFilter μ Q J ρ, C.G q ω z k = O.Gp ρ ω z k ∧
            ∀ j : ℕ, k ≤ j → C.G q ω z j ∉ Set.range (C.G (-J.ρl) ω x₂) ∧
              ∀ i : ℕ, i ≤ M → C.G q ω z j ≠ O.Gp ρ ω x₂ i := by
  exact Wired.F469 P hP hμ hQ hC hJ hO

/-- Jordan separation across `Υ`. Almost surely (on the metric configuration), for distinct geodesic
rays `a ≠ b` from a common root `v` and `M ∈ ℕ`: every lattice walk `p` from a vertex `u` on the left of `Υ = lineOfRays a b` to a vertex `w` on its right that avoids
`a` and the initial segment `b[0, M]` of `b` has a vertex in `b[M, ∞)` (a vertex `b_n` of `p` with `n ≥ M`). In the application `a = G_{-ρ_ℓ}(x₂)`, `b = g₂`, `p` a
segment of `G_q(z)`. Uses: `AhlbergHoffman.A2.ae_isMetricConfig`, `AhlbergHoffman.A2.PartC.not_isLeftOf_and_isRightOf_lineOfRays` (Jordan separation),
`AhlbergHoffman.Planar.IsLeftOf.of_walk`, `AhlbergHoffman.Planar.range_lineOfRays_subset`. Proof: suppose no vertex of `p` is a vertex `b_n` with `n ≥ M`. Then no vertex of `p` is on `a`, on `b[0, M]` or on
`b[M, ∞)`, so `p` avoids `range a ∪ range b ⊇ range (lineOfRays a b)` (`range_lineOfRays_subset`). Being on the left of `Υ` is constant along a walk
that avoids `Υ` (`IsLeftOf.of_walk`), so `w` is on the left and on the right of `Υ`, contradicting `not_isLeftOf_and_isRightOf_lineOfRays`. -/
theorem exists_mem_tail_of_walk_left_to_right (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    ∀ᵐ ω ∂P, ∀ (v : Vertex) (a b : Ray), a ∈ rays ω v → b ∈ rays ω v → a ≠ b → ∀ (M : ℕ)
      (u w : Vertex) (p : Planar.squareLattice.Walk u w),
      Planar.IsLeftOf (Planar.lineOfRays a b) u → Planar.IsRightOf (Planar.lineOfRays a b) w →
      (∀ y ∈ p.support, y ∉ Set.range a ∧ ∀ i : ℕ, i ≤ M → y ≠ b i) →
        ∃ y ∈ p.support, ∃ n : ℕ, M ≤ n ∧ b n = y := by
  exact Wired.F470 P hP

/-- The approximating geodesics meet `g₂` far out. If
`ρ ∈ D ∩ int(J)` and `end(G_{ρ+}(x₂)) ≺ end(G_{ρ+}(x₁))`, then for every vertex `z` of `g₁` and every `M`, for all `q ∈ Q ∩ J`
with `r(q) ↓ r(ρ)` close enough (eventually along `rightFilter μ Q J ρ`), `G_q(z)` meets `g₂[M, ∞)`: it contains a
vertex `w = (g₂)_k` with `k ≥ M`. Uses: `tails_on_sides_of_curve` (the remote tail of `G_q(z)` lies in `R(Υ)`), `exists_tail_avoiding_curve_of_approximants`,
`exists_mem_tail_of_walk_left_to_right`, `AhlbergHoffman.A2.ae_isMetricConfig`,
`AhlbergHoffman.Glue.isRay_planar`, `AhlbergHoffman.Planar.seqWalk`. Proof:
fix `ρ, x₁, x₂, z, M` as in the statement; `exists_tail_avoiding_curve_of_approximants` gives `k` with `u = G_{ρ+}(z)_k ∈ L(Υ)` and, along `rightFilter`, `G_q(z)_k = u` and
`G_q(z)[u, ∞)` disjoint from `G_{-ρ_ℓ}(x₂) ∪ g₂[0, M]`. The filter `rightFilter μ Q J ρ` is eventually in `{q ∈ Q ∩ J, r(ρ) < r(q)}`, and for such `q` `tails_on_sides_of_curve` gives
`j ≥ k` with `G_q(z)_j ∈ R(Υ)` (the remote tail of `G_q(z)` lies in `R(Υ)`). The segment `(G_q(z)_i)_{k ≤ i ≤ j}` is a lattice walk (`seqWalk`; `G_q(z)` is a planar ray on the
metric configuration) from `u ∈ L(Υ)` to a vertex of `R(Υ)` avoiding `G_{-ρ_ℓ}(x₂) ∪ g₂[0, M]`, so by Jordan separation (`exists_mem_tail_of_walk_left_to_right`, with `a = G_{-ρ_ℓ}(x₂)`, `b = g₂`) it has a vertex `w = (g₂)_n`,
`n ≥ M`, which is a vertex of `G_q(z)`. -/
theorem meets_ray_of_approximating_geodesics (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {O : OneSided} (hO : IsOneSided P μ Q J C O) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x₁ x₂ : Vertex,
      cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁) →
        ∀ z ∈ Set.range (O.Gp ρ ω x₁), ∀ M : ℕ, ∀ᶠ q in rightFilter μ Q J ρ,
          ∃ w ∈ Set.range (C.G q ω z), ∃ k : ℕ, M ≤ k ∧ O.Gp ρ ω x₂ k = w := by
  exact Wired.F449 P hP hμ hQ hC hJ hO

/-- `B_{ρ+}(z, x₂) ≥ B_{g₂}(z, x₂)` for every vertex
`z` of `g₁`. If `ρ ∈ D ∩ int(J)` and `end(G_{ρ+}(x₂)) ≺ end(G_{ρ+}(x₁))`, then for every `B₂` with `IsBusemann ω g₂ B₂` and
every `z ∈ V(g₁)`, `B₂(z, x₂) ≤ B_{ρ+}(z, x₂)`. Uses: `meets_ray_of_approximating_geodesics`, the definition of the one-sided objects (`B_{ρ+} = lim B_{q}` along `rightFilter`,
`B_q = B_{G_q}`), the canonical families (`B_q(z, w) = T(z, w)` for `w ∈ G_q(z)` and `|B_q| ≤ T`), `hO`. Proof: for `q` close to
`ρ` from the right, `meets_ray_of_approximating_geodesics` gives `w_n ∈ V(G_q(z)) ∩ g₂[M_n, ∞)` with `M_n → ∞`; then `B_q(z, w_n) = T(z, w_n)` and
`|B_q(x₂, w_n)| ≤ T(x₂, w_n)`, so `B_q(z, x₂) = B_q(z, w_n) - B_q(x₂, w_n) ≥ T(z, w_n) - T(x₂, w_n)`. Along `q → ρ+` the left side
tends to `B_{ρ+}(z, x₂)` and, along `n → ∞`, `T(z, w_n) - T(x₂, w_n) = T(z, (g₂)_{k_n}) - T(x₂, (g₂)_{k_n}) → B₂(z, x₂)` (the Busemann
limit along `g₂`, `k_n → ∞`). -/
theorem busemann_le_oneSided (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x₁ x₂ : Vertex,
      cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁) →
        ∀ B₂ : Vertex → Vertex → ℝ, IsBusemann ω (O.Gp ρ ω x₂) B₂ →
          ∀ z ∈ Set.range (O.Gp ρ ω x₁), B₂ z x₂ ≤ O.Bp ρ ω z x₂ := by
  exact Wired.F450 P hP hμ hQ hC hJ hO

/-- The defect chain. Under the hypotheses of `busemann_le_oneSided`, for every
`B₂` with `IsBusemann ω g₂ B₂` and every `z ∈ V(g₁)`:
`d_{B_{g₂}}(x₁, z) = (B_{ρ+} - B_{g₂})(x₁, x₂) - (B_{ρ+} - B_{g₂})(z, x₂)` and `(B_{ρ+} - B_{g₂})(x₁, x₂) ≤ 2 T(x₁, x₂)`.
Uses: `disjoint_rays_of_cutLT` (`G_{ρ+}(z) = g₁[z, ∞)`), the definition of the one-sided objects (`B_{ρ+}` an additive cocycle dominated by `T`,
calibrating `G_{ρ+}`: `B_{ρ+}(x₁, z) = T(x₁, z)` for `z ∈ g₁`), the properties of Busemann functions of rays (`B₂` additive and dominated). Proof: calibration and additivity:
`d_{B_{g₂}}(x₁, z) = T(x₁, z) - B₂(x₁, z) = B_{ρ+}(x₁, z) - B₂(x₁, z)` and
`(B_{ρ+} - B₂)(x₁, z) = (B_{ρ+} - B₂)(x₁, x₂) + (B_{ρ+} - B₂)(x₂, z) = (B_{ρ+} - B₂)(x₁, x₂) - (B_{ρ+} - B₂)(z, x₂)`
(the cocycle `B_{ρ+} - B₂` is additive and antisymmetric); the bound `|B_{ρ+}|, |B₂| ≤ T`. -/
theorem defect_eq_sub_and_le (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x₁ x₂ : Vertex,
      cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁) →
        ∀ B₂ : Vertex → Vertex → ℝ, IsBusemann ω (O.Gp ρ ω x₂) B₂ →
          ∀ z ∈ Set.range (O.Gp ρ ω x₁),
            bDefect ω B₂ x₁ z =
              (O.Bp ρ ω x₁ x₂ - B₂ x₁ x₂) - (O.Bp ρ ω z x₂ - B₂ z x₂) ∧
            O.Bp ρ ω x₁ x₂ - B₂ x₁ x₂ ≤ 2 * (passageTime ω x₁ x₂ : ℝ) := by
  exact Wired.F451 P hP hμ hQ hC hJ hO

/-- The non-coalescence
defect bound. Fix `ρ ∈ D ∩ int(J)` and `x₁, x₂` with `end(G_{ρ+}(x₂)) ≺ end(G_{ρ+}(x₁))`; `g₁ = G_{ρ+}(x₁)`, `g₂ = G_{ρ+}(x₂)`.
Then for every `z ∈ V(g₁)`: `d_{B_{g₂}}(x₁, z) = T(x₁, z) - B_{g₂}(x₁, z) ≤ B_{ρ+}(x₁, x₂) - B_{g₂}(x₁, x₂) ≤ 2 T(x₁, x₂)`. Uses:
`busemann_le_oneSided`, `defect_eq_sub_and_le`. Proof: by `defect_eq_sub_and_le` `d_{B_{g₂}}(x₁, z) = (B_{ρ+} - B_{g₂})(x₁, x₂) - (B_{ρ+} - B_{g₂})(z, x₂)` and by `busemann_le_oneSided`
`(B_{ρ+} - B_{g₂})(z, x₂) ≥ 0`, so the first inequality; the second is `defect_eq_sub_and_le`. -/
theorem defect_le_busemann_diff (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x₁ x₂ : Vertex,
      cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁) →
        ∀ B₂ : Vertex → Vertex → ℝ, IsBusemann ω (O.Gp ρ ω x₂) B₂ →
          ∀ z ∈ Set.range (O.Gp ρ ω x₁),
            bDefect ω B₂ x₁ z ≤ O.Bp ρ ω x₁ x₂ - B₂ x₁ x₂ ∧
            O.Bp ρ ω x₁ x₂ - B₂ x₁ x₂ ≤ 2 * (passageTime ω x₁ x₂ : ℝ) := by
  exact Wired.F452 P hP hμ hQ hC hJ hO

/-- `k₀` is finite and `≥ 1`. Almost surely, for all
`x₁, x₂`, every geodesic ray `g` from `x₂` and every walk `G` from `x₂` to `x₁`, there is a largest index `i` with `g_i ∈ V(G)`
(`g_j ∉ V(G)` for `j > i`); so `k₀ = i + 1` is finite and `≥ 1`. Uses: only the a.s. positivity of the weights
(a geodesic ray of a configuration with `ω_e > 0` is injective: a repeated vertex closes a loop of positive weight).
Proof: `g 0 = x₂ ∈ V(G)` (the start of `G`), so the set of indices is nonempty; `g` is injective and `V(G)` is finite, so
the set of indices is finite, and has a maximum. -/
theorem exists_last_index_mem_support (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    ∀ᵐ ω ∂P, ∀ (x₁ x₂ : Vertex) (g : ℕ → Vertex), g ∈ rays ω x₂ → ∀ G : grid.Walk x₂ x₁,
      ∃ i : ℕ, g i ∈ G.support ∧ ∀ j : ℕ, i < j → g j ∉ G.support := by
  exact Wired.F453 P hP

/-- The choice of `z`. Under the hypotheses of `busemann_le_oneSided`, for every
`B₂` with `IsBusemann ω g₂ B₂`, every `m` and every real `C_m` bounding `T(x₂, (g₂)_k)` for `k ≤ m` (for example
`C_m = max_{u ∈ V(g₂[0, m])} T(x₂, u)`), there is `z ∈ V(g₁)` with `T(x₁, z) > C_m + 3 T(x₁, x₂) + 1` and
`T(x₁, z) - B₂(x₂, z) ≤ 3 T(x₁, x₂)`. Uses: `defect_le_busemann_diff`, `IsMetricConfig` (finite balls). Proof: `g₁` is an infinite simple
path, so `T(x₁, (g₁)_k) → ∞` (balls are finite), giving `z` with the first inequality; for every `z ∈ V(g₁)`, additivity of
`B₂` gives `T(x₁, z) - B₂(x₂, z) = d_{B_{g₂}}(x₁, z) - B₂(x₂, x₁) ≤ 2 T(x₁, x₂) + T(x₁, x₂)` by `defect_le_busemann_diff` and `|B₂| ≤ T`. -/
theorem exists_far_vertex_defect_le (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x₁ x₂ : Vertex,
      cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁) →
        ∀ B₂ : Vertex → Vertex → ℝ, IsBusemann ω (O.Gp ρ ω x₂) B₂ →
          ∀ (m : ℕ) (Cm : ℝ), (∀ k : ℕ, k ≤ m → (passageTime ω x₂ (O.Gp ρ ω x₂ k) : ℝ) ≤ Cm) →
            ∃ z ∈ Set.range (O.Gp ρ ω x₁),
              Cm + 3 * (passageTime ω x₁ x₂ : ℝ) + 1 < (passageTime ω x₁ z : ℝ) ∧
              (passageTime ω x₁ z : ℝ) - B₂ x₂ z ≤ 3 * (passageTime ω x₁ x₂ : ℝ) := by
  exact Wired.F454 P hP hμ hQ hC hJ hO

/-- The geodesics to far vertices of `g₂` avoid its initial
segment. Let `g` be a geodesic ray from `x₂` with Busemann function `B₂`, `m ∈ ℕ`, `C_m` a bound for `T(x₂, g_k)`, `k ≤ m`, and
`x₁, z` vertices with `C_m + 3 T(x₁, x₂) + 1 < T(x₁, z)` and `T(x₁, z) - B₂(x₂, z) ≤ 3 T(x₁, x₂)`. Then there is `R` such
that for all `r ≥ R` every geodesic path `p` from `z` to `g_r` avoids `g_0, …, g_m`. Uses: none (deterministic). Proof:
otherwise, for infinitely many `r_j → ∞` some geodesic path `p_{r_j}` contains a vertex `g_k`, `k ≤ m`; by pigeonhole a fixed
`u* = g_k` occurs for infinitely many `r_j > m`. Since `p_{r_j}` and `g[0, r_j]` are geodesics through `u*`,
`T(z, g_{r_j}) - T(x₂, g_{r_j}) = (T(z, u*) + T(u*, g_{r_j})) - (T(x₂, u*) + T(u*, g_{r_j})) = T(z, u*) - T(x₂, u*)`; letting
`j → ∞` along the Busemann limit gives `B₂(z, x₂) = T(z, u*) - T(x₂, u*)`, i.e. `T(z, u*) = T(x₂, u*) - B₂(x₂, z)`. Then
`T(x₁, z) ≤ T(x₁, z) + T(z, u*) = T(x₂, u*) + (T(x₁, z) - B₂(x₂, z)) ≤ C_m + 3 T(x₁, x₂)`, contradicting the choice of `z`. -/
theorem geodesic_avoids_prefix_of_far_vertex (ω : Config) {x₂ : Vertex} {g : ℕ → Vertex}
    (hg : g ∈ rays ω x₂) {B₂ : Vertex → Vertex → ℝ} (hB : IsBusemann ω g B₂) (m : ℕ) (Cm : ℝ)
    (hCm : ∀ k : ℕ, k ≤ m → (passageTime ω x₂ (g k) : ℝ) ≤ Cm) (x₁ z : Vertex)
    (hz₁ : Cm + 3 * (passageTime ω x₁ x₂ : ℝ) + 1 < (passageTime ω x₁ z : ℝ))
    (hz₂ : (passageTime ω x₁ z : ℝ) - B₂ x₂ z ≤ 3 * (passageTime ω x₁ x₂ : ℝ)) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r → ∀ p : grid.Walk z (g r), p.IsPath → IsGeodesic ω p →
      ∀ k : ℕ, k ≤ m → g k ∉ p.support := by
  exact Wired.F455 ω hg hB m Cm hCm x₁ z hz₁ hz₂

/-- The competitor path. Let `g₁, g₂` be geodesic rays from
`x₁, x₂` with disjoint vertex sets, `1 ≤ k₀ < m < r`, `G₂₁` a geodesic path from `x₂` to `x₁` avoiding `g₂[k₀, ∞)`, `z = (g₁)_{kz}`
and `G_z` a geodesic path from `z` to `(g₂)_r` avoiding `g₂[0, m]`. Then there is a simple path `π` from `x₂` to `(g₂)_r` with
`E(π) ∩ E(g₂[k₀, m]) = ∅` and `T(π) ≤ T(x₂, x₁) + T(x₁, z) + T(z, (g₂)_r)`. Uses: none (deterministic). Proof:
`π` is the loop erasure (`SimpleGraph.Walk.bypass`) of `G₂₁ ++ g₁[x₁, z] ++ G_z`: `T(π) ≤` the cost of the concatenation (weights
`≥ 0`, `edges_bypass_subset_edges`), which is `T(x₂, x₁) + T(x₁, z) + T(z, (g₂)_r)` (each piece is a geodesic, `g₁` a geodesic ray).
The vertices of `π` lie among those of `G₂₁` (avoid `g₂[k₀, ∞)`), `g₁[x₁, z]` (disjoint from `g₂`), `G_z` (avoid `g₂[0, m]`), plus the
endpoints `x₂ = g₂(0)` and `(g₂)_r`, neither in `g₂[k₀, m]` (`k₀ ≥ 1`, `r > m`); so no edge of `π` has both endpoints in `V(g₂[k₀, m])`. -/
theorem exists_competitor_path (ω : Config) {x₁ x₂ : Vertex} {g₁ g₂ : ℕ → Vertex} (hg₁ : g₁ ∈ rays ω x₁)
    (hg₂ : g₂ ∈ rays ω x₂) (hdisj : Disjoint (Set.range g₁) (Set.range g₂)) {k₀ m r kz : ℕ} (hk₀ : 1 ≤ k₀)
    (hkm : k₀ < m) (hmr : m < r) (G₂₁ : grid.Walk x₂ x₁) (hG₂₁ : G₂₁.IsPath ∧ IsGeodesic ω G₂₁)
    (hG₂₁avoid : ∀ j : ℕ, k₀ ≤ j → g₂ j ∉ G₂₁.support) (Gz : grid.Walk (g₁ kz) (g₂ r))
    (hGz : Gz.IsPath ∧ IsGeodesic ω Gz) (hGzavoid : ∀ k : ℕ, k ≤ m → g₂ k ∉ Gz.support) :
    ∃ π : grid.Walk x₂ (g₂ r), π.IsPath ∧ Disjoint {e | e ∈ π.edges} (segEdges g₂ k₀ m) ∧
      (walkCost ω π : ℝ) ≤
        (passageTime ω x₂ x₁ : ℝ) + passageTime ω x₁ (g₁ kz) + passageTime ω (g₁ kz) (g₂ r) := by
  exact Wired.F456 ω hg₁ hg₂ hdisj hk₀ hkm hmr G₂₁ hG₂₁ hG₂₁avoid Gz hGz hGzavoid

/-- The non-coalescence detour bound.
Fix `ρ ∈ D ∩ int(J)` and `x₁, x₂` with `end(G_{ρ+}(x₂)) ≺ end(G_{ρ+}(x₁))`, let `G` be the geodesic path from `x₂` to `x₁` and
`k₀ = i + 1` with `i` the largest index with `(g₂)_i ∈ V(G)` (finite, `exists_last_index_mem_support`). Then every bigeodesic `q` through `x₂` with
`q⁺ = g₂ = G_{ρ+}(x₂)` satisfies `Δ_∞^{+,k₀}(q; ω) ≤ 4 T(x₁, x₂)`. Uses: `disjoint_rays_of_cutLT`, `defect_le_busemann_diff`, `exists_last_index_mem_support`, `exists_far_vertex_defect_le`,
`geodesic_avoids_prefix_of_far_vertex`, `exists_competitor_path`, the monotone convergence of `Δ_{m,k₀}` to `Δ_∞`. Proof:
fix `m > k₀`, `ε > 0`, `B₂` the Busemann function of `g₂` (`exists_isBusemann`), `C_m = max_{k ≤ m} T(x₂, g_k)`. `exists_far_vertex_defect_le` gives `z ∈ V(g₁)`
with `T(x₁, z) - B₂(x₂, z) ≤ 3 T(x₁, x₂)`; `geodesic_avoids_prefix_of_far_vertex` gives `R`; as `T(z, g_r) - T(x₂, g_r) → B₂(z, x₂) = -B₂(x₂, z)` choose `r > max(m, R)`
with `T(z, g_r) - T(x₂, g_r) < -B₂(x₂, z) + ε`. `exists_competitor_path` (with `G_z` a geodesic from `z` to `g_r`, `V(g₁) ∩ V(g₂) = ∅` from `disjoint_rays_of_cutLT`,
`G` avoiding `g₂[k₀, ∞)` by the choice of `k₀`) gives a competitor `π` with `E(π) ∩ E(g₂[k₀, m]) = ∅`, admissible in `Δ_{m,k₀}` with
`r' = 0`, `s = r` and `T(q[0, r]) = T(x₂, g_r)`. Hence
`Δ_{m,k₀}(q; ω) ≤ T(π) - T(q[0, r]) ≤ T(x₂, x₁) + T(x₁, z) + T(z, g_r) - T(x₂, g_r) < T(x₁, x₂) + 3 T(x₁, x₂) + ε` (the middle term is
`T(x₁, z) + [T(z, g_r) - T(x₂, g_r)] < T(x₁, z) - B₂(x₂, z) + ε ≤ 3 T + ε`). Let `ε ↓ 0` and take the supremum over `m > k₀`
(`Δ_∞ = sup_m`). -/
theorem detourInfty_le_four_mul_passageTime (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {O : OneSided} (hO : IsOneSided P μ Q J C O) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x₁ x₂ : Vertex,
      cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁) →
        ∀ G : grid.Walk x₂ x₁, G.IsPath → IsGeodesic ω G →
          ∀ k₀ i : ℕ, k₀ = i + 1 → O.Gp ρ ω x₂ i ∈ G.support →
            (∀ j : ℕ, i < j → O.Gp ρ ω x₂ j ∉ G.support) →
            ∀ (q : ℤ → Vertex) (hq : IsBigeodesic ω q), Function.Injective q → q 0 = x₂ →
              (fun n : ℕ => q n) = O.Gp ρ ω x₂ →
                detourInfty ω q hq k₀ ≤ ((4 * (passageTime ω x₁ x₂ : ℝ) : ℝ) : EReal) := by
  exact Wired.F457 P hP hμ hQ hC hJ hO

end AhlbergHoffman.A2.PartF
