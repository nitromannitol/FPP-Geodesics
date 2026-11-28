/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.Infra.Planar.TreeOrder
import AhlbergHoffman.A2.PartF.Wired

/-!
# Cone-separated monotonicity and the jump lower defect

Cone separation, cone-separated monotonicity of the Busemann values with an identity for their difference, and the jump
lower defect.

Conventions. The hypotheses are `H₀ ≥ 1`, `y₂ = x₂`, `y₁ - x₁ ≥ ℓ(H₀)` (`ell H₀`, a natural number) and
`H_J(x; ω), H_J(y; ω) ≤ H₀` (`coneHeight … ≤ H₀` in `EReal`); `H₀` is quantified inside the almost sure event
(the event `Ω₁` does not depend on `H₀`). The curve `Υ` of the proof of cone-separated monotonicity is `Planar.lineOfRays a b`, the line in along
the ray `a = G_{-ρ_ℓ}(x)` and out along `b = G_{q₂}(x)` from the vertex where they part (`PartF` uses the lattice forms of the sides:
`Planar.IsRightOf`, `Planar.IsLeftOf`, with the lattice Jordan separation `Planar.not_isLeftOf_and_isRightOf`). The vertices
`z^±(x, y)` of the jump lower defect are the vertices with `IsFirstVertexAbove` at height `c = ½ s_J (y₁ - x₁) - H₀`; their existence is part of the statement
(`ae_jumpLowerDefect`). The defect `d_b(x, y) = T(x, y) - b(x, y)` is `bDefect`.

The monotonicity of the defect has no separate statement: `d_{B}(x, ·)` is nondecreasing along a geodesic ray from `x` for
a dominated additive cocycle `B`, and the proof of `ae_jumpLowerDefect` uses it: for consecutive vertices `d_B(x, g_{n+1}) - d_B(x, g_n) =
T(g_n, g_{n+1}) - B(g_n, g_{n+1}) ≥ 0`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-- **Cone separation.** If `H₀ ≥ 1`, `y₂ = x₂` and `y₁ - x₁ ≥ ℓ(H₀)`, then `Q⁺(y, H₀) ∩ Q⁻(x, H₀) = ∅` and
`(Q⁺(y, H₀) ∪ Q⁻(y, H₀)) ∩ K₁(x) = ∅` (no hypothesis on `ω` or on `H_J(x), H_J(y)` is needed: the proof is arithmetic
only). Proof: for `w` in the first intersection, adding `w₂ - x₂ ≥ s_J |w₁ - y₁| - H₀` and
`-(w₂ - x₂) ≥ s_J |w₁ - x₁| - H₀` gives `0 ≥ s_J (|w₁ - y₁| + |w₁ - x₁|) - 2 H₀ ≥ s_J (y₁ - x₁) - 2 H₀ ≥ 10` (as
`s_J ℓ(H₀) ≥ 2 H₀ + 10`), impossible; for `w ∈ K₁(x)`, `|w₂ - y₂| ≤ 1 < H₀ + 9 < s_J (ℓ(H₀) - 1) - H₀ ≤ s_J |w₁ - y₁| - H₀`, so
`w ∉ Q^±(y, H₀)`. -/
theorem coneSeparation {H₀ : ℝ} (hH₀ : 1 ≤ H₀) {x y : Vertex} (hy : y.2 = x.2)
    (hℓ : (ell H₀ : ℤ) ≤ y.1 - x.1) :
    Qplus y H₀ ∩ Qminus x H₀ = ∅ ∧ (Qplus y H₀ ∪ Qminus y H₀) ∩ boxK 1 x = ∅ := by
  exact Wired.F250 hH₀ hy hℓ

/-- **The curve `Υ`.** Almost surely, for every `x`, every `H` with
`H_J(x; ω) ≤ H` and every `q₂ ∈ Q ∩ J`, the rays `a = G_{-ρ_ℓ}(x)` and `b = G_{q₂}(x)` from `x` are distinct and tree-like (once they part they
never meet again), the line `Υ = a[y_fork, ∞)⁻¹ ∪ b[y_fork, ∞)` (`lineOfRays a b`, with `y_fork` the last common vertex) is a bi-infinite simple lattice
path, and its vertices lie in `Q⁻(x, H) ∪ Q⁺(x, H)`. Uses: `ae_ray_mem_Qplus_of_label_mem_arc`, `ae_ray_mem_Qminus_of_neg_label_mem_arc` (`G_{q₂}(x) ⊂ Q⁺(x, H)`, `G_{-ρ_ℓ}(x) ⊂ Q⁻(x, H)`),
unique finite geodesics (rays from a common root share only a finite prefix: `AhlbergHoffman.A2.PartC.WedgeAux` tree-likeness),
`AhlbergHoffman.Planar.isLine_lineOfRays`, `cutOrder_chain` (`G_{-ρ_ℓ}(x) ≠ G_{q₂}(x)`: distinct slopes). Proof: both rays are geodesic rays from `x` with distinct
slopes (`-ρ_ℓ ∈ -J`, `q₂ ∈ J`, so they have distinct ends), hence distinct; by uniqueness of finite geodesics `g_i = h_j` forces `i = j` and a common prefix
(`TreeLike`); `isLine_lineOfRays` gives the simple line; its vertices are vertices of `a` or `b`, hence in the two cones by `ae_ray_mem_Qplus_of_label_mem_arc`, `ae_ray_mem_Qminus_of_neg_label_mem_arc`. -/
theorem ae_upsilon_isLine_and_confined (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) :
    ∀ᵐ ω ∂P, ∀ x : Vertex, ∀ H : ℝ, coneHeight C J ω x ≤ (H : EReal) → ∀ q₂ ∈ Q ∩ J.arc μ,
      C.G (-J.ρl) ω x ≠ C.G q₂ ω x ∧ Planar.TreeLike (C.G (-J.ρl) ω x) (C.G q₂ ω x) ∧
      Planar.IsLine Planar.squareLattice (Planar.lineOfRays (C.G (-J.ρl) ω x) (C.G q₂ ω x)) ∧
      range (Planar.lineOfRays (C.G (-J.ρl) ω x) (C.G q₂ ω x)) ⊆ Qminus x H ∪ Qplus x H := by
  exact Wired.F251 P hP hμ hQ hC hJ

/-- **The two sides of `Υ`.** Almost surely, for `H₀ ≥ 1` and `x, y` with `y₂ = x₂`,
`y₁ - x₁ ≥ ℓ(H₀)`, `H_J(x; ω), H_J(y; ω) ≤ H₀`, and `q₁, q₂ ∈ Q ∩ J` with `r(q₁) < r(q₂)`: `y` lies strictly to the right of `Υ = lineOfRays
(G_{-ρ_ℓ}(x)) (G_{q₂}(x))`, the remote tail of `G_{q₁}(y)` lies strictly to the left of `Υ`, and `G_{q₁}(y)` misses `Q⁻(x, H₀)`. Uses:
`coneSeparation` (`y ∉ Q^±(x, H₀)`, `G_{q₁}(y) ⊂ Q⁺(y, H₀)` misses `Q⁻(x, H₀)`), `ae_ray_mem_Qplus_of_label_mem_arc`, `ae_upsilon_isLine_and_confined`, `cutOrder_chain` (`(G_{-ρ_ℓ}, G_{q₂}, G_{q₁})` strictly counterclockwise),
`AhlbergHoffman.Planar.eventually_isRightOf_iff` (end order and sides), `AhlbergHoffman.Planar.not_isLeftOf_and_isRightOf`, the side criterion for ends in its lattice form
(`AhlbergHoffman.A2.PartB.Late.endsCCW_iff_eventually_isRightOf_of_eventually_disjoint`). Proof: `y` has `y₂ = x₂`, `y₁ > x₁` and lies outside the double cone `Q⁻(x, H₀) ∪ Q⁺(x, H₀)` containing `Υ`
(`coneSeparation`), in the region to the right of the cone; the horizontal walk from `y` to the right avoids `Υ` and ends right of it; the tail of `G_{q₁}(y)` avoids `Υ`
eventually (it lies in `Q⁺(y, H₀)`, disjoint from `Q⁻(x, H₀) ∋ G_{-ρ_ℓ}(x)`, and tree-likeness handles `G_{q₂}(x)`) and its end position, `end(G_{q₂}) ≺ end(G_{q₁})`, is on the left by the
end-order/side criterion. -/
theorem ae_upsilon_sides (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) :
    ∀ᵐ ω ∂P, ∀ H₀ : ℝ, 1 ≤ H₀ → ∀ x y : Vertex, y.2 = x.2 → (ell H₀ : ℤ) ≤ y.1 - x.1 →
      coneHeight C J ω x ≤ (H₀ : EReal) → coneHeight C J ω y ≤ (H₀ : EReal) →
      ∀ q₁ ∈ Q ∩ J.arc μ, ∀ q₂ ∈ Q ∩ J.arc μ, Chart.r q₁ < Chart.r q₂ →
        Planar.IsRightOf (Planar.lineOfRays (C.G (-J.ρl) ω x) (C.G q₂ ω x)) y ∧
        (∀ᶠ n in atTop,
          Planar.IsLeftOf (Planar.lineOfRays (C.G (-J.ρl) ω x) (C.G q₂ ω x)) (C.G q₁ ω y n)) ∧
        Disjoint (range (C.G q₁ ω y)) (Qminus x H₀) := by
  exact Wired.F252 P hP hμ hQ hC hJ

/-- **The fork vertex.** Under the same
hypotheses (`H₀ ≥ 1`, `y₂ = x₂`, `y₁ - x₁ ≥ ℓ(H₀)`, `H_J(x; ω), H_J(y; ω) ≤ H₀`, `q₁, q₂ ∈ Q ∩ J`, `r(q₁) < r(q₂)`), almost surely the rays `G_{q₁}(y)` and
`G_{q₂}(x)` meet at a lattice vertex `v ∈ Q⁺(x, H₀) ∩ Q⁺(y, H₀)` with `v₂ - x₂ ≥ ½ s_J (y₁ - x₁) - H₀`. Uses: `ae_upsilon_sides`, `ae_upsilon_isLine_and_confined`, `ae_ray_mem_Qplus_of_label_mem_arc`, `coneSeparation`,
`AhlbergHoffman.Planar.not_isLeftOf_and_isRightOf` and `AhlbergHoffman.Planar.IsLeftOf.of_walk`, `IsRightOf.of_walk` (lattice Jordan separation). Proof: if `G_{q₁}(y)`
avoided `Υ` entirely, every vertex of the ray would be on the side of `y` (a walk along the ray avoids `Υ`), the right side, contradicting that its tail is on the left
(`ae_upsilon_sides`) and that no vertex is on both sides; so the ray meets `Υ`, and as it misses `Q⁻(x, H₀) ⊇ G_{-ρ_ℓ}(x)` it meets `G_{q₂}(x)` at a vertex `v`; `v ∈ Q⁺(y, H₀)` since
`G_{q₁}(y) ⊂ Q⁺(y, H₀)` and `v ∈ Q⁺(x, H₀)` since `G_{q₂}(x) ⊂ Q⁺(x, H₀)` (`ae_ray_mem_Qplus_of_label_mem_arc`); adding `v₂ - x₂ ≥ s_J |v₁ - x₁| - H₀` and `v₂ - x₂ ≥ s_J |v₁ - y₁| - H₀`
gives `2 (v₂ - x₂) ≥ s_J (y₁ - x₁) - 2 H₀`. -/
theorem ae_exists_fork_vertex (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) :
    ∀ᵐ ω ∂P, ∀ H₀ : ℝ, 1 ≤ H₀ → ∀ x y : Vertex, y.2 = x.2 → (ell H₀ : ℤ) ≤ y.1 - x.1 →
      coneHeight C J ω x ≤ (H₀ : EReal) → coneHeight C J ω y ≤ (H₀ : EReal) →
      ∀ q₁ ∈ Q ∩ J.arc μ, ∀ q₂ ∈ Q ∩ J.arc μ, Chart.r q₁ < Chart.r q₂ →
        ∃ v : Vertex, v ∈ range (C.G q₁ ω y) ∧ v ∈ range (C.G q₂ ω x) ∧
          v ∈ Qplus x H₀ ∧ v ∈ Qplus y H₀ ∧
          (1 / 2 : ℝ) * sJ * ((y.1 : ℝ) - x.1) - H₀ ≤ (v.2 : ℝ) - x.2 := by
  exact Wired.F253 P hP hμ hQ hC hJ

/-- **The algebraic identity behind cone-separated monotonicity.** Let `g` be a geodesic ray
from `x` with Busemann function `b₂`, `h` a geodesic ray from `y` with Busemann function `b₁`, and `v` a vertex of both rays. Then
`b₂(x, y) - b₁(x, y) = d_{b₁}(x, v) + d_{b₂}(y, v)` and both defects are nonnegative (deterministic: no probability, no chart). Uses:
`AhlbergHoffman.R418.isBusemann_add` (additivity of Busemann functions), `AhlbergHoffman.R418.isBusemann_abs_le` (domination `|b(x, y)| ≤ T(x, y)`), additivity of the passage
metric along a geodesic ray. Proof: `b₂(x, v) = T(x, v)` and `b₁(y, v) = T(y, v)` (the Busemann function of a ray, evaluated between two of its own vertices, is the
passage time: `T(x, g_k) - T(v, g_k) = T(x, v)` for large `k` by the geodesic property); additivity gives
`b₂(x, y) - b₁(x, y) = (T(x, v) - b₂(y, v)) - (b₁(x, v) - T(y, v)) = d_{b₁}(x, v) + d_{b₂}(y, v)`, and `d_b(x, v) = T(x, v) - b(x, v) ≥ 0` by domination. -/
theorem busemann_sub_eq_bDefect_add {ω : Config} {g h : Ray} {b₂ b₁ : Vertex → Vertex → ℝ} {x y v : Vertex}
    (hg : g ∈ rays ω x) (hh : h ∈ rays ω y) (hb₂ : IsBusemann ω g b₂) (hb₁ : IsBusemann ω h b₁)
    (hvg : v ∈ range g) (hvh : v ∈ range h) :
    b₂ x y - b₁ x y = bDefect ω b₁ x v + bDefect ω b₂ y v ∧ 0 ≤ bDefect ω b₁ x v ∧
      0 ≤ bDefect ω b₂ y v := by
  exact Wired.F254 hg hh hb₂ hb₁ hvg hvh

/-- **Cone-separated monotonicity.** Almost surely, for `H₀ ≥ 1` and
`x, y` with `y₂ = x₂`, `y₁ - x₁ ≥ ℓ(H₀)`, `H_J(x; ω), H_J(y; ω) ≤ H₀`, and every `q₁, q₂ ∈ Q ∩ J` with `r(q₁) < r(q₂)`, the rays `G_{q₁}(y)` and `G_{q₂}(x)` intersect at a lattice
vertex `v ∈ Q⁺(x, H₀) ∩ Q⁺(y, H₀)` with `v₂ - x₂ ≥ ½ s_J (y₁ - x₁) - H₀` and `B_{q₂}(x, y) - B_{q₁}(x, y) = d_{B_{q₁}}(x, v) + d_{B_{q₂}}(y, v) ≥ 0`. Uses:
`ae_exists_fork_vertex`, `busemann_sub_eq_bDefect_add`, `IsCanon` (`hC`: the Busemann functions `C.B q ω` of the rays `G_q(x)`, almost surely). Proof: `ae_exists_fork_vertex` gives `v`; the canonical rays `G_{q₂}(x)`, `G_{q₁}(y)` are
geodesic rays with Busemann functions `C.B q₂ ω`, `C.B q₁ ω` (`IsCanon`), so `busemann_sub_eq_bDefect_add` gives the identity and the signs; the nonnegativity of the difference is that of the right side. -/
theorem ae_coneSeparated_monotone (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) :
    ∀ᵐ ω ∂P, ∀ H₀ : ℝ, 1 ≤ H₀ → ∀ x y : Vertex, y.2 = x.2 → (ell H₀ : ℤ) ≤ y.1 - x.1 →
      coneHeight C J ω x ≤ (H₀ : EReal) → coneHeight C J ω y ≤ (H₀ : EReal) →
      ∀ q₁ ∈ Q ∩ J.arc μ, ∀ q₂ ∈ Q ∩ J.arc μ, Chart.r q₁ < Chart.r q₂ →
        ∃ v : Vertex, v ∈ range (C.G q₁ ω y) ∧ v ∈ range (C.G q₂ ω x) ∧
          v ∈ Qplus x H₀ ∧ v ∈ Qplus y H₀ ∧
          (1 / 2 : ℝ) * sJ * ((y.1 : ℝ) - x.1) - H₀ ≤ (v.2 : ℝ) - x.2 ∧
          C.B q₂ ω x y - C.B q₁ ω x y =
            bDefect ω (C.B q₁ ω) x v + bDefect ω (C.B q₂ ω) y v ∧
          0 ≤ C.B q₂ ω x y - C.B q₁ ω x y := by
  exact Wired.F255 P hP hμ hQ hC hJ

/-- **The bad-slope case of the jump lower defect.** Almost surely, for
every `r ∈ D_bad ∩ int(J)` and all `x, y`: `B_{r+}(x, y) = B_{r-}(x, y)`, and every defect `d_{B_{r-}}(x, G_{r+}(x)_k)` and `d_{B_{r+}}(y, G_{r-}(y)_k)` vanishes
(so the right side of the jump lower defect inequality is `0` at every vertex `z^±`). Uses: `oneSided_eq_canonical_of_mem_badSlopes` (`G_{r±} = G_r`, `B_{r±} = B_r`), `IsCanon` (`G_r(x)` is a geodesic ray
calibrated by `B_r`), the ingredient `B_r(x, G_r(x)_k) = T(x, G_r(x)_k)` of `busemann_sub_eq_bDefect_add`. Proof: by `oneSided_eq_canonical_of_mem_badSlopes` the one-sided objects are the canonical ones, so the
difference of the cocycles is `B_r - B_r = 0`; `G_r(x)` is a geodesic ray from `x` with Busemann function `B_r`, hence `B_r(x, G_r(x)_k) = T(x, G_r(x)_k)` and the defect
`d_{B_r}(x, G_r(x)_k) = 0`; likewise for `G_r(y)`. -/
theorem ae_bDefect_eq_zero_of_mem_badSlopes (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) :
    ∀ᵐ ω ∂P, ∀ r ∈ badSlopes μ (slopeSet P) Q ∩ J.int μ, ∀ x y : Vertex,
      O.Bp r ω x y = O.Bm r ω x y ∧ (∀ k, bDefect ω (O.Bm r ω) x (O.Gp r ω x k) = 0) ∧
        ∀ k, bDefect ω (O.Bp r ω) y (O.Gm r ω y k) = 0 := by
  exact Wired.F256 P hP hμ hQ hC hJ hO

/-- **Stabilization of the first vertex above a height.** Let `ρ ∈ D ∩ int(J)`. Almost
surely, for every root `x`, height `c` and vertex `z`: if `ρ ∈ D_acc^+` and `z` is the first vertex of `G_{ρ+}(x)` at height `≥ c` above `x`, then for every net slope
`q ∈ Q ∩ J` with `r(ρ) < r(q) < r(ρ) + δ` (some `δ > 0`) `z` is the first vertex of `G_q(x)` at height `≥ c`; if `ρ ∈ D_acc^-` and `z` is the first vertex of `G_{ρ-}(x)`
at height `≥ c`, the same for `q ∈ Q ∩ J`, `r(ρ) - δ < r(q) < r(ρ)`. (So `z^+(x, y)` lies on `G_{q₂}(x)` at or before any vertex `v` of `G_{q₂}(x)` at height `≥ c`, and
`z^-(x, y)` on `G_{q₁}(y)` at or before any such `v`.) Uses: `hO` (`IsOneSided`: prefix convergence of `G_q(x)` to `G_{ρ±}(x)` on the accumulated side),
`accumulation_sets` (`D_sm ∩ int J ⊆ D_acc^- ∩ D_acc^+`). Proof: prefix convergence in the product topology over the discrete lattice means that for every `K`, `G_q(x)` and `G_{ρ±}(x)` agree on
the first `K` vertices along the approach filter, i.e. for `r(q)` within some `δ` of `r(ρ)` on the right side; take `K` to be the index of `z` in `G_{ρ±}(x)`: the condition
`IsFirstVertexAbove` depends only on the first `K + 1` vertices. -/
theorem ae_isFirstVertexAbove_of_oneSided (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ (x : Vertex) (c : ℝ) (z : Vertex),
      (ρ ∈ accRight μ (slopeSet P) Q J → IsFirstVertexAbove (O.Gp ρ ω x) x c z →
        ∃ δ > 0, ∀ q ∈ Q ∩ J.arc μ, Chart.r ρ < Chart.r q → Chart.r q < Chart.r ρ + δ →
          IsFirstVertexAbove (C.G q ω x) x c z) ∧
      (ρ ∈ accLeft μ (slopeSet P) Q J → IsFirstVertexAbove (O.Gm ρ ω x) x c z →
        ∃ δ > 0, ∀ q ∈ Q ∩ J.arc μ, Chart.r ρ - δ < Chart.r q → Chart.r q < Chart.r ρ →
          IsFirstVertexAbove (C.G q ω x) x c z) := by
  exact Wired.F257 P hP hμ hQ hC hJ hO

/-- **The jump lower defect.** Almost
surely, for `H₀ ≥ 1` and `x, y` with `y₂ = x₂`, `y₁ - x₁ ≥ ℓ(H₀)`, `H_J(x; ω), H_J(y; ω) ≤ H₀`, and every `ρ ∈ D ∩ int(J)`, with `c = ½ s_J (y₁ - x₁) - H₀`: `G_{ρ+}(x)` has a
first vertex `z⁺ = z^+(x, y)` at height `≥ c` above `x`, `G_{ρ-}(y)` has a first vertex `z⁻ = z^-(x, y)` at height `≥ c` above `y`, and
`B_{ρ+}(x, y) - B_{ρ-}(x, y) ≥ max(d_{B_{ρ-}}(x, z⁺), d_{B_{ρ+}}(y, z⁻)) ≥ 0`. Uses: `ae_coneSeparated_monotone` (cone-separated monotonicity for net slopes `q₁ < ρ < q₂`),
`ae_isFirstVertexAbove_of_oneSided` (the first vertices stabilize), `ae_bDefect_eq_zero_of_mem_badSlopes` (the case `ρ ∈ D_bad`), `accumulation_sets` (`D_sm ∩ int J ⊆ D_acc^- ∩ D_acc^+`, so `ρ ∈ D_bad ∪ (D_acc^- ∩ D_acc^+)`),
`ae_tendsto_canonicalRays_oneSided`, `ae_tendsto_canonicalCocycles_oneSided` (the limits `B_{q₂} → B_{ρ+}`, `B_{q₁} → B_{ρ-}`), `ae_ray_mem_Qplus_of_label_mem_arc` (the rays `G_{ρ±}` rise to infinity inside `Q⁺`, so the first vertices exist), `oneSided_eq_min_max_labelRays` (`G_{ρ±}(x) ∈ 𝓘_ρ(x)`),
`oneSided_isCalibratedGraph`. Proof: for `ρ ∈ D_bad` the claim is `ae_bDefect_eq_zero_of_mem_badSlopes` (both sides `0`, with the first vertices of the ray `G_ρ`);
for `ρ ∈ D_sm`, `G_{ρ+}(x)` and `G_{ρ-}(y)` are rays of slope `ρ ∈ J` (`oneSided_eq_min_max_labelRays`), hence in the upper cones (`ae_ray_mem_Qplus_of_label_mem_arc`), so they rise to infinity and the first vertices exist; for
`q₁ < ρ < q₂` close to `ρ`, `z⁺` is on `G_{q₂}(x)` at or before the vertex `v` of `ae_coneSeparated_monotone` (which has height `≥ c`) and `z⁻` on `G_{q₁}(y)` at or before `v` (`ae_isFirstVertexAbove_of_oneSided`); since
`d_{B_{q₁}}(x, ·)` is nondecreasing along `G_{q₂}(x)` and `d_{B_{q₂}}(y, ·)` along `G_{q₁}(y)` (for consecutive vertices `d_B(x, g_{n+1}) - d_B(x, g_n) = T(g_n, g_{n+1}) - B(g_n, g_{n+1}) ≥ 0`),
`ae_coneSeparated_monotone` gives `B_{q₂}(x, y) - B_{q₁}(x, y) ≥ max(d_{B_{q₁}}(x, z⁺), d_{B_{q₂}}(y, z⁻))`; let `r(q₁) ↑ r(ρ)` and `r(q₂) ↓ r(ρ)` (`ae_tendsto_canonicalRays_oneSided`, `ae_tendsto_canonicalCocycles_oneSided`, with `z^±` fixed vertices, so `d_{B_q}(x, z⁺) = T - B_q(x, z⁺)`
converges to `d_{B_{ρ-}}(x, z⁺)`). -/
theorem ae_jumpLowerDefect (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) :
    ∀ᵐ ω ∂P, ∀ H₀ : ℝ, 1 ≤ H₀ → ∀ x y : Vertex, y.2 = x.2 → (ell H₀ : ℤ) ≤ y.1 - x.1 →
      coneHeight C J ω x ≤ (H₀ : EReal) → coneHeight C J ω y ≤ (H₀ : EReal) →
      ∀ ρ ∈ slopeSet P ∩ J.int μ, ∃ z₁ z₂ : Vertex,
        IsFirstVertexAbove (O.Gp ρ ω x) x ((1 / 2 : ℝ) * sJ * ((y.1 : ℝ) - x.1) - H₀) z₁ ∧
        IsFirstVertexAbove (O.Gm ρ ω y) y ((1 / 2 : ℝ) * sJ * ((y.1 : ℝ) - x.1) - H₀) z₂ ∧
        max (bDefect ω (O.Bm ρ ω) x z₁) (bDefect ω (O.Bp ρ ω) y z₂) ≤
          O.Bp ρ ω x y - O.Bm ρ ω x y ∧
        0 ≤ max (bDefect ω (O.Bm ρ ω) x z₁) (bDefect ω (O.Bp ρ ω) y z₂) := by
  exact Wired.F258 P hP hμ hQ hC hJ hO

end AhlbergHoffman.A2.PartF
