/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.RaySegment
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.OtherEdges
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.DefectBasics
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL1.BoundarySums
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL1.HalfPlane
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL1.LinearRay
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL2.Localization
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL2.Routing
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL3.GoodIndices
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL3.Rays
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL4.Redraw
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL5.Final
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL5.Strict
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL6.GoodPairsProof
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFMAP.Basic
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFMAP.Competing
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFMAP.Lowering
public import AhlbergHoffman.A2.PartD.Route.DefectX3.Defect
public import AhlbergHoffman.A2.PartD.Route.ExactForms.Forms4
public import AhlbergHoffman.A2.PartD.Route.ExactForms.Forms5
public import AhlbergHoffman.A2.PartD.Route.StrictCompare

/-!
# The finite-edit defect lemma and the two estimates it uses

Statements for the finite-edit defect lemma, the restricted-drift estimate in the proof of the
fixed-ray theorem and the strict comparison of Busemann differences in the proof of the comparison
lemma.

Conventions. A forward half-plane is `H = {x : n · x ≥ n · t}` for an axial or diagonal integer normal `n` and a
translation vector `t`; its boundary sites are `p_j = t + b(n) + j τ` with `τ = (-n₂, n₁)` and `b(n) = 0` (axial)
or `(n₁, 0)` (diagonal, the staircase peaks); `p_j` always lies on the line `n · x = n · t` (axial) or
`n · x = n · t + 1` (diagonal), and every vertex of that line is some `p_j`.

Only the divergence part of the defect lemma is stated; the "consequently ... finite random
set `F`" sentence is not used: the fusion proposition uses only the divergence along a non-canonical ray.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartD

/-! ### The strict comparison of Busemann differences in the comparison lemma -/

/-- **Strict comparison of Busemann differences**: on a metric configuration,
let `A(x), A(y)` and `H(x), H(y)` be rays from `x` and `y` with common tails (`A(x)_i = A(y)_j` beyond `z`, and
`H(x)`, `H(y)` likewise), `z = A(x)_{iz} = H(y)_{jz}`, `v` a vertex of the common `A`-tail and `w` of the common
`H`-tail beyond `z`; let `B_A, B_H` be the limits of `T(x, ·) - T(y, ·)` along `A(x)` and `H(x)`. Then
`B_A - B_H = (T(y,z)+T(z,v)-T(y,v)) + (T(x,z)+T(z,w)-T(x,w))`, both groups are nonnegative, and
`B_A - B_H > 0` unless `z` lies on all four rays. The argument is the algebra of the display plus uniqueness of
finite geodesics for the vanishing case. -/
theorem strict_compare_display {ω : Config} (hω : IsMetricConfig ω) {x y : ℤ × ℤ}
    {Ax Ay Hx Hy : ℕ → ℤ × ℤ} (hAx : Ax ∈ rays ω x) (hAy : Ay ∈ rays ω y) (hHx : Hx ∈ rays ω x)
    (hHy : Hy ∈ rays ω y) {BA BH : ℝ}
    (hBA : Tendsto (fun k => (passageTime ω x (Ax k) : ℝ) - passageTime ω y (Ax k)) atTop (𝓝 BA))
    (hBH : Tendsto (fun k => (passageTime ω x (Hx k) : ℝ) - passageTime ω y (Hx k)) atTop (𝓝 BH))
    {iz jz i j i' j' : ℕ} (hz : Ax iz = Hy jz) (hiz : iz ≤ i) (hjz : jz ≤ j')
    (hAtail : ∀ m, Ax (i + m) = Ay (j + m)) (hHtail : ∀ m, Hx (i' + m) = Hy (j' + m)) :
    BA - BH =
        ((passageTime ω y (Ax iz) : ℝ) + passageTime ω (Ax iz) (Ax i) - passageTime ω y (Ax i)) +
          ((passageTime ω x (Ax iz) : ℝ) + passageTime ω (Ax iz) (Hy j') - passageTime ω x (Hy j')) ∧
      0 ≤ (passageTime ω y (Ax iz) : ℝ) + passageTime ω (Ax iz) (Ax i) - passageTime ω y (Ax i) ∧
      0 ≤ (passageTime ω x (Ax iz) : ℝ) + passageTime ω (Ax iz) (Hy j') - passageTime ω x (Hy j') ∧
      (0 < BA - BH ∨ ((∃ a, Ay a = Ax iz) ∧ ∃ b, Hx b = Ax iz)) := by
  exact strict_compare_display_proof hω hAx hAy hHx hHy hBA hBH hz hiz hjz hAtail hHtail

/-! ### Choice of the half-plane in the defect lemma -/

/-- **Choice of the half-plane**: for `r` with a canonical family, there are an
axial or diagonal integer normal `n`, strictly positive on the contact sector `S_r` (which has angular width at
most `π/2` by quarter-turn symmetry of the shape norm), and a translation `t` such that the forward
half-plane `{n · x ≥ n · t}` contains no edge of the finite edit set `F`. Translating the half-plane far
enough along `n` avoids `F`; the normal is the nearest of the eight multiples of `π/4`. -/
theorem exists_halfPlane_avoiding (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : IsCanonicalFamily P G r) {μ : PlaneNorm}
    (hμ : IsShapeNorm P μ) (F : Finset Edge) :
    ∃ n t : ℤ × ℤ, IsAxialOrDiagonal n ∧
      (∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1) ∧
      ∀ e ∈ F, e ∉ edgesIn (fwdHalfPlane n t) := by
  exact exists_halfPlane_avoiding_proof P hP hG hμ F

/-! ### The restricted-drift estimate in the proof of the fixed-slope uniqueness theorem -/

/-- **Restricted passage times along the boundary**: for the boundary sites of a forward half-plane,
`W_j = T_H(p_j, p_{j+1}) ∈ L¹` has conditional Birkhoff two-sided partial sums `S_j = m j + o(|j|)`, hence
`|S_k - S_j| = o(|j|)` whenever `|k - j| = o(|j|)`. Stated as: almost surely, for every `ε > 0` there are `δ > 0`
and `C` with `∑_{l ∈ [min j k, max j k)} W_l ≤ ε |j| + C` whenever `|k - j| ≤ δ |j|` (the `W_l` are values in
`[0, ∞]`, so the bound also asserts their finiteness). The argument is `θ_τ`-stationarity, `W_j ≤` the cost of at
most two edges (one boundary edge for an axial normal; two edges through the vertex between consecutive staircase
peaks, which lies in `H`, for a diagonal one; moment clause of A2) and the conditional Birkhoff theorem in
both directions. -/
theorem ae_boundary_sums_sublinear (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n) (t : ℤ × ℤ) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∃ δ C : ℝ, 0 < δ ∧ ∀ j k : ℤ, |(k : ℝ) - j| ≤ δ * |(j : ℝ)| →
      ∑ l ∈ Finset.Ico (min j k) (max j k), siteTime ω n t l ≤ ENNReal.ofReal (ε * |(j : ℝ)| + C) := by
  exact ae_boundary_sums_sublinear_proof P hP hn t

/-- **Boundary localization, first part**: almost surely every
ray `g` linear to `r` has `Dir(g) ⊂ S_r`, so after deleting a finite prefix it lies in the forward half-plane
of a normal strictly positive on `S_r` (compactness of `S_r` and `‖g_k‖ → ∞`). -/
theorem ae_linear_ray_eventually_in_halfPlane (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {r : Plane →L[ℝ] ℝ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (_hG : IsCanonicalFamily P G r) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {n : ℤ × ℤ}
    (_hn : IsAxialOrDiagonal n) (hpos : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1)
    (t : ℤ × ℤ) :
    ∀ᵐ ω ∂P, ∀ g : ℕ → ℤ × ℤ, IsRay ω g → BusemannLinearTo ω g r →
      ∀ᶠ k in atTop, g k ∈ fwdHalfPlane n t := by
  exact ae_linear_ray_eventually_in_halfPlane_proof P hP hμ hpos t

/-- **Boundary localization, second part**: visits of finite geodesics
from `p_j` to `g_k` (`k ≥ N(j)`) to boundary sites `p_i` satisfy `|i - j| = o(|j|)` uniformly: with
`q_k(x) = T(x, g_k) - T(g_0, g_k) ↓ q(x) = -r(x) + o(|x|)`, any visit satisfies
`T(p_j, p_i) ≤ q(p_j) + 1 - q(p_i)`, which by the shape estimate and `μ(sτ) - r(sτ) ≥ κ|s|` forces the claim.
Stated: almost surely, for each ray `g` linear to `r` and `ε > 0` there is `C` such that for every `j`, eventually
in `k`, every finite geodesic from `p_j` to `g_k` visits only sites `p_i` with `|i - j| ≤ ε |j| + C`. -/
theorem ae_geodesic_site_visits_localized (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {r : Plane →L[ℝ] ℝ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (_hG : IsCanonicalFamily P G r) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {n : ℤ × ℤ}
    (hn : IsAxialOrDiagonal n) (hpos : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1)
    (t : ℤ × ℤ) :
    ∀ᵐ ω ∂P, ∀ g : ℕ → ℤ × ℤ, IsRay ω g → BusemannLinearTo ω g r → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, ∀ j : ℤ, ∀ᶠ k in atTop, ∀ w : grid.Walk (bdrySite n t j) (g k), IsGeodesic ω w →
        ∀ i : ℤ, bdrySite n t i ∈ w.support → |(i : ℝ) - j| ≤ ε * |(j : ℝ)| + C := by
  exact ae_geodesic_site_visits_localized_proof P hP hμ hn hpos t

/-- **Routing along the boundary of the half-plane**: pathwise, for a finite
geodesic `w` from the site `p_j` to a vertex `y` with `n · y ≥ n · t + 1`, there is a site `p_i` on `w` with
`T_H(p_j, y) ≤ T(p_j, y) + ∑_{l ∈ [min j i, max j i)} W_l` (in `[0, ∞]`): after its last vertex outside `H` the walk
stays in `H` and reaches a site (for an axial normal its next vertex lies on the boundary line, for a diagonal one
the vertex after that is a staircase peak), and `T_H(p_j, p_i)` is at most the boundary sum by the triangle
inequality. -/
theorem restricted_routing_via_last_site (ω : Config) {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n) (t : ℤ × ℤ)
    (j : ℤ) {y : ℤ × ℤ} (hy : n.1 * t.1 + n.2 * t.2 + 1 ≤ n.1 * y.1 + n.2 * y.2)
    (w : grid.Walk (bdrySite n t j) y) (hw : IsGeodesic ω w) :
    ∃ i : ℤ, bdrySite n t i ∈ w.support ∧
      passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t j) y ≤
        (passageTime ω (bdrySite n t j) y : ℝ≥0∞) +
          ∑ l ∈ Finset.Ico (min j i) (max j i), siteTime ω n t l := by
  exact restricted_routing_via_last_site_proof ω hn t j hy w hw

/-- **Restricted drift**: almost surely, for every ray `g`
linear to `r` (in particular for the canonical rays `G(ω)(x)`, which are linear to `r`), the restricted Busemann
increments along the boundary are asymptotically linear: for every `ε > 0` there is `C` such that for all `j`,
eventually in `k`, `|T_H(p_0, g_k) - T_H(p_j, g_k) - r(jτ)| ≤ ε |j| + C`. This is `B_g^H(p_0, p_j) = r(jτ) + o(|j|)`
(stated without asserting existence of the limit, which is proved below for `g = G`); the argument combines the three
preceding statements with `B_g(0, z) = r(z) + o(|z|)` (`0 ≤ T_H - T ≤ o(|j|)`, then take `k → ∞`). -/
theorem ae_restricted_drift (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (_hG : IsCanonicalFamily P G r) {μ : PlaneNorm}
    (hμ : IsShapeNorm P μ) {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n)
    (hpos : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1) (t : ℤ × ℤ) :
    ∀ᵐ ω ∂P, ∀ g : ℕ → ℤ × ℤ, IsRay ω g → BusemannLinearTo ω g r → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, ∀ j : ℤ, ∀ᶠ k in atTop,
        |((passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t 0) (g k)).toReal -
            (passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t j) (g k)).toReal) -
          r (toPlane (j • tangent n))| ≤ ε * |(j : ℝ)| + C := by
  exact ae_restricted_drift_proof P hP hμ hn hpos t

/-- **Good boundary indices**: almost surely the good boundary indices `j`
(those with `G(p_j) ⊂ H`) are unbounded in both directions: the last boundary visit of `G(p_0)` is a good index,
and by `θ_τ`-stationarity and the conditional Birkhoff theorem the set of good indices has positive density
in both directions. (The compatibility `G(y) = G(x)[y, ∞)` for `y ∈ G(x)` of the canonical family is used.) -/
theorem ae_good_indices_unbounded (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : IsCanonicalFamily P G r) {μ : PlaneNorm}
    (hμ : IsShapeNorm P μ) {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n)
    (hpos : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1) (t : ℤ × ℤ) :
    ∀ᵐ ω ∂P, ∀ N : ℕ,
      (∃ j : ℤ, (N : ℤ) ≤ j ∧ ∀ k, G ω (bdrySite n t j) k ∈ fwdHalfPlane n t) ∧
      ∃ j : ℤ, j ≤ -(N : ℤ) ∧ ∀ k, G ω (bdrySite n t j) k ∈ fwdHalfPlane n t := by
  exact ae_good_indices_unbounded_proof P hP hG hμ hn hpos t

/-- **Restricted rays and the restricted Busemann function**: there is a measurable, `τ`-covariant family
`R` of restricted rays (`T_H`-rays from the sites coalescing with `G`, equal to `G(p_a)` for good `a`), and
almost surely the restricted Busemann function `B_G^H` of `G(0)` between the sites exists (`IsSiteBusemann`: the
restricted passage times to the tail of `G(0)` are finite, since that tail lies on the `T_H`-rays `R_i`, and the
increments `lim_k [T_H(p_i, G_k) - T_H(p_j, G_k)]` exist): enclosing `p_a` between good `i < a < j`, the
`T_H(p_a, ·)`-paths to the `G`-tail stabilize (planar enclosure by `G(p_i) ∪ G(p_j)` and the boundary line,
restricted geodesics unique by the no-ties condition in A2). -/
theorem exists_restrictedRays_and_busemann (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {r : Plane →L[ℝ] ℝ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hG : IsCanonicalFamily P G r) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {n : ℤ × ℤ}
    (hn : IsAxialOrDiagonal n) (hpos : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1)
    (t : ℤ × ℤ) :
    ∃ R : Config → ℤ → ℕ → ℤ × ℤ, IsRestrictedRayFamily P n t G R ∧
      ∀ᵐ ω ∂P, ∃ b : ℤ → ℤ → ℝ, IsSiteBusemann ω n t (G ω 0) b := by
  exact exists_restrictedRays_and_busemann_proof P hP hG hμ hn hpos t

/-! ### The joining of the defect lemma, its stationarity and transitivity -/

/-- **The conditional joining**: for the forward half-plane `H`, the
conditionally independent joining of two copies of `P` given the coordinates in `H` exists as a kernel
`κ` with the properties of `IsRedrawKernel`: it depends only on `ω|_H`, agrees with `ω` on `H`, both marginals of
`P ⊗ κ` are `P`, it is symmetric and invariant under joint translation by `τ`. (Regular conditional
distribution of the coordinates outside `H` given those in `H`; `θ_τ`-invariance of `P` and of `H`.) -/
theorem exists_redrawKernel (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {n : ℤ × ℤ} (_hn : IsAxialOrDiagonal n) (t : ℤ × ℤ) : ∃ κ : Kernel Config Config, IsRedrawKernel P n t κ := by
  exact exists_redrawKernel_proof P hP t

/-- **Transitivity through a third copy**: if the canonical tails coalesce almost
surely on the joining `P ⊗ κ`, then they coalesce almost surely in every coupling `π` with both marginals `P` and
`π`-a.s. agreement on the coordinates in `H`. Glue a third copy `ω''` drawn from `κ(ω) = κ(ω')`: the pairs
`(ω, ω'')` and `(ω', ω'')` both have law `P ⊗ κ`, and sharing a tail is transitive and symmetric. -/
theorem ae_coalesce_of_joining (P : Measure Config) [IsProbabilityMeasure P] {n : ℤ × ℤ} {t : ℤ × ℤ}
    {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (_hGm : Measurable G) {κ : Kernel Config Config}
    (hκ : IsRedrawKernel P n t κ)
    (hQ : ∀ᵐ q ∂(P.compProd κ), Coalesce (G q.1 0) (G q.2 0)) (π : Measure (Config × Config))
    (h1 : π.map Prod.fst = P) (h2 : π.map Prod.snd = P)
    (hagree : ∀ᵐ p ∂π, ∀ e ∈ edgesIn (fwdHalfPlane n t), p.1 e = p.2 e) :
    ∀ᵐ p ∂π, Coalesce (G p.1 0) (G p.2 0) := by
  exact ae_coalesce_of_joining_proof P hκ hQ π h1 h2 hagree

/-! ### Strict separation in the restricted metric and the contradiction (line 645) -/

/-- **Ordering of the forward ends**: in any coupling `π` with marginals `P` agreeing on `H` (so that the restricted metrics coincide),
the restricted Busemann increments of the two canonical ends are weakly ordered along the boundary: almost surely
either `B^H_{G(ω)}(p_i, p_j) ≤ B^H_{G(ω')}(p_i, p_j)` for all `i ≤ j`, or the reverse for all `i ≤ j`
(planar crossing of `T_H`-geodesics; equality when the ends coincide). -/
theorem ae_restricted_busemann_weakly_ordered (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {r : Plane →L[ℝ] ℝ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hG : IsCanonicalFamily P G r) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {n : ℤ × ℤ}
    (hn : IsAxialOrDiagonal n) (hpos : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1)
    (t : ℤ × ℤ) (π : Measure (Config × Config)) (h1 : π.map Prod.fst = P) (h2 : π.map Prod.snd = P)
    (hagree : ∀ᵐ p ∂π, ∀ e ∈ edgesIn (fwdHalfPlane n t), p.1 e = p.2 e) :
    ∀ᵐ p ∂π, ∀ b b' : ℤ → ℤ → ℝ, IsSiteBusemann p.1 n t (G p.1 0) b →
      IsSiteBusemann p.2 n t (G p.2 0) b' →
      (∀ i j : ℤ, i ≤ j → b i j ≤ b' i j) ∨ (∀ i j : ℤ, i ≤ j → b' i j ≤ b i j) := by
  exact ae_restricted_busemann_weakly_ordered_proof P hP hG hμ hn hpos t π h1 h2 hagree

/-- **Crossing step**: under A2, for
`r` with a canonical family `G`, the shape norm `μ`, an axial or diagonal normal `n` strictly positive on the
contact arc `S_r` and restricted rays `R`, in a coupling `π` agreeing on `H` (so that the restricted metrics `T_H` of
the two copies coincide), if the canonical ends of `ω, ω'` differ there is a side `σ` such that for all sites
`i, j` in the order `σ` the restricted rays `R_i(ω)` and `R_j(ω')` meet. The proof has to establish, almost surely:
the `T_H`-rays `R_i` are injective, hence leave every finite set (positive weights, A2); two `T_H`-rays that do not
coalesce meet in a finite set (finite `T_H`-geodesics are unique: no ties, by the no-ties condition in A2), so the tails of `G(ω)` and
`G(ω')`, which the rays `R_i(ω)`, `R_j(ω')` follow, are eventually disjoint; and the planar crossing in the
half-plane (`R_i(ω)` runs from `p_i` to the tail of `G(ω)`, `R_j(ω')` from the other side of `p_i` to the tail of
`G(ω')`, which lies on the other side of `R_i(ω)`). Without A2 the statement is false (zero weights allow
non-coalescing restricted rays that never meet). -/
theorem ae_restricted_rays_cross (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : IsCanonicalFamily P G r) {μ : PlaneNorm}
    (hμ : IsShapeNorm P μ) {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n)
    (hpos : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1) (t : ℤ × ℤ)
    {R : Config → ℤ → ℕ → ℤ × ℤ} (hR : IsRestrictedRayFamily P n t G R) (π : Measure (Config × Config))
    (h1 : π.map Prod.fst = P) (h2 : π.map Prod.snd = P)
    (hagree : ∀ᵐ p ∂π, ∀ e ∈ edgesIn (fwdHalfPlane n t), p.1 e = p.2 e) :
    ∀ᵐ p ∂π, ¬ Coalesce (G p.1 0) (G p.2 0) → ∃ σ : Bool, ∀ i j : ℤ, (if σ then i < j else j < i) →
      ∃ a b, R p.1 i a = R p.2 j b := by
  exact ae_restricted_rays_cross_proof P hP hG hμ hn hpos t hR π h1 h2 hagree

/-- **Strict comparison in the restricted metric**: in a coupling `π` agreeing on `H`, for sites `i, j` such that `R_i(ω)` meets `R_j(ω')`, the difference of
restricted Busemann increments `B^H_{G(ω)}(p_i, p_j) - B^H_{G(ω')}(p_i, p_j)` is strictly positive unless the
meeting point lies on all four restricted rays `R_i(ω), R_j(ω), R_i(ω'), R_j(ω')`. This is the strict comparison of Busemann differences
in the metric `T_H` (the restricted rays are `T_H`-geodesic and coalesce; restricted geodesics are unique by the no-ties condition in A2). -/
theorem ae_restricted_strict_compare (P : Measure Config) [IsProbabilityMeasure P] {n : ℤ × ℤ}
    (_hn : IsAxialOrDiagonal n) (t : ℤ × ℤ) (hP : AssumptionA2 P) {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {R : Config → ℤ → ℕ → ℤ × ℤ} (hR : IsRestrictedRayFamily P n t G R) (π : Measure (Config × Config))
    (h1 : π.map Prod.fst = P) (h2 : π.map Prod.snd = P)
    (hagree : ∀ᵐ p ∂π, ∀ e ∈ edgesIn (fwdHalfPlane n t), p.1 e = p.2 e) :
    ∀ᵐ p ∂π, ∀ b b' : ℤ → ℤ → ℝ, IsSiteBusemann p.1 n t (G p.1 0) b →
      IsSiteBusemann p.2 n t (G p.2 0) b' → ∀ i j : ℤ, (∃ a c, R p.1 i a = R p.2 j c) →
      0 < b i j - b' i j ∨
        ∃ z, z ∈ range (R p.1 i) ∧ z ∈ range (R p.1 j) ∧ z ∈ range (R p.2 i) ∧ z ∈ range (R p.2 j) := by
  exact ae_restricted_strict_compare_proof P t hP hR π h1 h2 hagree

/-- **Good roots**: on the
stationary joining `P ⊗ κ`, if the canonical ends differ then for each side `σ` there are sites `i, j` in the
order `σ` such that no vertex lies on all four restricted rays `R_i, R_j` of both copies. (`R_i(ω) ∩ R_i(ω')` is
finite for distinct ends, so the radius `ρ_i` of this intersection around `p_i` is a stationary finite sequence;
by `θ_τ`-stationarity and conditional Birkhoff, `ρ_i ≤ ρ` for a positive density of `i` in both directions, and
two such `i, j` with `|i - j|` large have disjoint intersections.) -/
theorem ae_good_site_pairs (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n) (t : ℤ × ℤ) {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {R : Config → ℤ → ℕ → ℤ × ℤ} (hR : IsRestrictedRayFamily P n t G R) {κ : Kernel Config Config}
    (hκ : IsRedrawKernel P n t κ) :
    ∀ᵐ q ∂(P.compProd κ), ¬ Coalesce (G q.1 0) (G q.2 0) → ∀ σ : Bool, ∃ i j : ℤ,
      (if σ then i < j else j < i) ∧
        ¬ ∃ z, z ∈ range (R q.1 i) ∧ z ∈ range (R q.1 j) ∧ z ∈ range (R q.2 i) ∧ z ∈ range (R q.2 j) := by
  exact ae_good_site_pairs_proof P hP hn t hR hκ

/-- **Equal restricted Busemann increments on the joining**: on the stationary joining `P ⊗ κ` the restricted
Busemann increments of the two canonical ends coincide along the boundary. By the ordering of the forward ends the increments
`d_i = |B^H_{G(ω)}(p_i, p_{i+1}) - B^H_{G(ω')}(p_i, p_{i+1})|` have a common sign, hence `∑_{i<N} d_i = |D(0, N)|`,
which is `o(N)` by the restricted drift estimate for both marginals (`B^H_G(p_0, p_N) = r(Nτ) + o(N)` for both); the stationary sequence
`d_i ≥ 0` has conditional mean `0`, so `d_0 = 0`, and `D(i, j) = 0` for all sites. -/
theorem ae_restricted_busemann_eq_on_joining (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {r : Plane →L[ℝ] ℝ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hG : IsCanonicalFamily P G r) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {n : ℤ × ℤ}
    (hn : IsAxialOrDiagonal n) (hpos : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1)
    (t : ℤ × ℤ) {κ : Kernel Config Config} (hκ : IsRedrawKernel P n t κ) :
    ∀ᵐ q ∂(P.compProd κ), ∀ b b' : ℤ → ℤ → ℝ, IsSiteBusemann q.1 n t (G q.1 0) b →
      IsSiteBusemann q.2 n t (G q.2 0) b' → b = b' := by
  exact ae_restricted_busemann_eq_on_joining_proof P hP hG hμ hn hpos t hκ

/-- **Coalescence of the canonical tails on the joining**: on the joining `P ⊗ κ` the canonical tails coalesce almost surely.
If the ends differ, the crossing step gives a side `σ` and meeting restricted rays, the statement on good roots gives a good pair
on that side, the strict comparison then forces a strictly positive difference of restricted Busemann increments,
contradicting the equality of the increments. -/
theorem ae_coalesce_on_joining (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : IsCanonicalFamily P G r) {μ : PlaneNorm}
    (hμ : IsShapeNorm P μ) {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n)
    (hpos : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1) (t : ℤ × ℤ)
    {R : Config → ℤ → ℕ → ℤ × ℤ} (hR : IsRestrictedRayFamily P n t G R) {κ : Kernel Config Config}
    (hκ : IsRedrawKernel P n t κ) :
    ∀ᵐ q ∂(P.compProd κ), Coalesce (G q.1 0) (G q.2 0) := by
  exact ae_coalesce_on_joining_proof P hP hG hμ hn hpos t hR hκ

/-- **The finite-edit defect lemma, coupling part**: for `r` with a canonical family `G`, a
finite edge set `F` and any probability measure `π` on `Config × Config` with both marginals `P` and
`π`-almost surely `p.1 e = p.2 e` for `e ∉ F`, almost surely the canonical rays `G p.1 0` and `G p.2 0` share a
common tail. Choose the half-plane, the joining, conclude coalescence on the joining (using the restricted
Busemann function of `G`) and transfer to `π` by the third-copy argument. -/
theorem ae_coalesce_of_finite_edit (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : IsCanonicalFamily P G r) (F : Finset Edge)
    (π : Measure (Config × Config)) (h1 : π.map Prod.fst = P) (h2 : π.map Prod.snd = P)
    (hF : ∀ᵐ p ∂π, ∀ e, e ∉ F → p.1 e = p.2 e) :
    ∀ᵐ p ∂π, Coalesce (G p.1 0) (G p.2 0) := by
  exact ae_coalesce_of_finite_edit_proof P hP hG F π h1 h2 hF

/-! ### Part (ii): divergence of the defect along non-canonical rays (line 647–648) -/

/-- **Monotone defects**: pathwise, along a ray `g` from `v` the defect
`j ↦ d(v, g_j)` for any Busemann function `B` is nonnegative and nondecreasing (`d(v, g_j) - d(v, g_i) =
T(g_i, g_j) - B(g_i, g_j) ≥ 0` by additivity of `B` and `B ≤ T`). -/
theorem defect_nonneg_monotone {ω : Config} {G0 : ℕ → ℤ × ℤ} {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    (hB : IsBusemann ω G0 B) {v : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω v) :
    (∀ j, 0 ≤ defect ω B v g j) ∧ Monotone (defect ω B v g) := by
  exact defect_nonneg_monotone_proof hB hg

/-- **Rays with a common tail from the same vertex are equal**: on a metric configuration two
rays from the same vertex that share a tail are equal (the unique finite geodesic to a common vertex). -/
theorem eq_of_coalesce_rays {ω : Config} (hω : IsMetricConfig ω) {v : ℤ × ℤ} {g h : ℕ → ℤ × ℤ}
    (hg : g ∈ rays ω v) (hh : h ∈ rays ω v) (hgh : Coalesce g h) : g = h := by
  exact eq_of_coalesce_rays_proof hω hg hh hgh

/-- **Reduction to a suffix**: for a canonical (coalescing)
family and any `δ > 0`, almost surely if some ray `g ≠ G(v)` from some `v` has bounded defect, then the event
`A(v', P, Q, δ)` occurs for some root `v'` and some prefixes `P ≠ Q` of equal length. (A suffix of `g` has defect
increments `≤ δ/2` since the nondecreasing bounded defect converges; `g[i, ∞) = G(g_i)` for all large `i` would make
`g` share a tail with `G(v)` hence equal it, so for suitable large `i` the first `|P|` steps of `g[i, ∞)`
and `G(g_i)` differ.) -/
theorem ae_failure_in_competingEvents (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : IsCoalescingFamily P G) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, (∃ B, IsBusemann ω (G ω 0) B ∧ ∃ v g, g ∈ rays ω v ∧ g ≠ G ω v ∧
        BddAbove (Set.range (defect ω B v g))) →
      ∃ (v' : ℤ × ℤ) (P' Q : List (ℤ × ℤ)), P'.length = Q.length ∧ P' ≠ Q ∧
        ω ∈ competingEvent G δ v' P' Q := by
  exact ae_failure_in_competingEvents_proof P hP hG hδ

/-- **Measurability of the competing event**: the competing event `A(v', P, Q, δ)` is
measurable for a measurable family `G` (existence of a ray with the prefix and the defect bound is a closed condition
on finitely many vertices at a time, by compactness of the finitely branching path space, and the Busemann function
is a limit of measurable functions). -/
theorem measurableSet_competingEvent {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : Measurable G) (δ : ℝ)
    (v' : ℤ × ℤ) (P Q : List (ℤ × ℤ)) : MeasurableSet (competingEvent G δ v' P Q) := by
  exact measurableSet_competingEvent_proof hG δ v' P Q

/-- **Measurable witness**: there is a measurable selector `w` of a ray with the prefix `P` and defects
`≤ δ/2` on `A(v', P, Q, δ)` (the first extendible children select one measurable witness `g` on this failure event). -/
theorem exists_measurable_witness {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : Measurable G) (δ : ℝ)
    (v' : ℤ × ℤ) (P Q : List (ℤ × ℤ)) :
    ∃ w : Config → ℕ → ℤ × ℤ, (∀ k, Measurable fun ω => w ω k) ∧
      ∀ ω ∈ competingEvent G δ v' P Q, ∃ B, IsBusemann ω (G ω 0) B ∧ w ω ∈ cyl ω v' P ∧
        ∀ j, defect ω B v' (w ω) j ≤ δ / 2 := by
  exact exists_measurable_witness_proof hG δ v' P Q

/-- **Lowering a heavy edge forces the ray**: pathwise. On a metric configuration
let `g ∈ Cyl_{v'}(P)` have defects `≤ δ/2` for the Busemann function `B` of `G0`, let `e` be the edge `(g_a, g_{a+1})`
with `|P| ≤ a`, and lower `e` to a weight `c` with `c + δ < ω_e`. Then every ray `g''` from `v'` in the lowered
configuration sharing a tail with `G0` starts with `P` and traverses `e` forward (every path avoiding `e` has the
old cost `≥ T(v', u)` to a far vertex `u` of the tail, while the path along `g` through `e` costs `≤ T(v', u) + δ/2 +
o(1) - (ω_e - c) < T(v', u)`; the part of the new geodesic before `e` avoids `e`, so it is the unique old geodesic
`g[0, a]`, and traversal against `e` is strictly worse). -/
theorem lowering_forces_prefix_and_edge {ω : Config} (hω : IsMetricConfig ω) {G0 : ℕ → ℤ × ℤ}
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω G0 B) {v' : ℤ × ℤ} {P : List (ℤ × ℤ)} {g : ℕ → ℤ × ℤ}
    (hg : g ∈ cyl ω v' P) {δ : ℝ} (hδ : 0 < δ) (hd : ∀ j, defect ω B v' g j ≤ δ / 2) {a : ℕ}
    (ha : P.length ≤ a) {e : Edge} (he : (e : Sym2 (ℤ × ℤ)) = s(g a, g (a + 1))) {c : ℝ≥0}
    (hc : (c : ℝ) + δ < ω e) {g'' : ℕ → ℤ × ℤ} (hg'' : g'' ∈ rays (Function.update ω e c) v')
    (hco : Coalesce g'' G0) :
    g'' ∈ cyl (Function.update ω e c) v' P ∧ ∃ k, g'' k = g a ∧ g'' (k + 1) = g (a + 1) := by
  exact lowering_forces_prefix_and_edge_proof hω hB hg hδ hd ha he hc hg'' hco

/-- **Conditional lowering through the redraw coupling**. Let `G` be canonical, `Gfull` a measurable event of full
probability, `e` an edge whose conditional probability of `ω_e < c` given the other edges exceeds `δ'`, and `I, R`
measurable such that for `ω ∈ I` and every lowering `s < c` landing in `Gfull` with `G(ω)` and `G(update ω e s)`
sharing a tail, the lowered configuration lies in `R`. Then `δ' P(I | ω_f, f ≠ e) ≤ P(R | ω_f, f ≠ e)` almost surely.
(Apply the finite-edit defect lemma, coupling part, with `F = {e}` to the coupling of two conditionally independent
redraws of `ω_e`, which has both marginals `P` and agrees off `{e}`.) -/
theorem condExp_lowering_of_coalescence (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : IsCanonicalFamily P G r) (e : Edge)
    {c δ' : ℝ} (hlow : ∀ᵐ ω ∂P, δ' < condExp (otherEdges e) P
      ({ω' : Config | (ω' e : ℝ) < c}.indicator fun _ => (1 : ℝ)) ω)
    {Gfull : Set Config} (hGfull : MeasurableSet Gfull) (hGae : ∀ᵐ ω ∂P, ω ∈ Gfull)
    {I R : Set Config} (hI : MeasurableSet I) (hR : MeasurableSet R)
    (hIR : ∀ ω ∈ I, ∀ s : ℝ≥0, (s : ℝ) < c → Function.update ω e s ∈ Gfull →
      Coalesce (G ω 0) (G (Function.update ω e s) 0) → Function.update ω e s ∈ R) :
    (fun ω => δ' * P[I.indicator (fun _ => (1 : ℝ)) | otherEdges e] ω) ≤ᵐ[P]
      P[R.indicator (fun _ => (1 : ℝ)) | otherEdges e] := by
  exact condExp_lowering_of_coalescence_proof P hP hG e hlow hGfull hGae hI hR hIR

/-- **Data for the resampling count**: the data of the resampling count for the competing event `A`, in the shape
of `PartB.Transfer.exists_resampling_data_of_selected_minimum_failure` with the forcing clause stated through coalescence
(charging the single fixed output selection `G'(v')` of `K_{2n}`-prefix length `≤ 4Ln + 1`):
`t, δ, γ` of the heavy-edge condition in A2, constants `a, b > 0`, a full-measure measurable set `Gfull`, events `C n` of probability `→ 1`
(inside `Gfull`: heavy-edge and geodesic-length events with input cutoffs), eligible edges (heavy edges `ω_e > t` on
the measurable witness in the annulus `K_{2n} ∖ K_n`, at index `≥ |P|`), and output sets `R n e ⊆ Aᶜ` (the canonical ray from
`v'` starts with `P` and traverses `e` within its first `⌈4L+1⌉ n` steps), such that on `A ∩ C n` at least
`a n` non-box edges are eligible, at most `b n` non-box edges lie in output sets at any configuration, and
lowering an eligible edge below `t - δ` into `Gfull` with a shared canonical tail lands in the output set
(this clause follows from the lowering statement together with the length bounds). -/
theorem exists_resampling_data_of_competing (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {r : Plane →L[ℝ] ℝ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hG : IsCanonicalFamily P G r) {t δ γ : ℝ} (_ht : 0 < t) (_hδ : 0 < δ) (_hγ : 0 < γ)
    (_hlow : ∀ e : Edge, ∀ᵐ ω ∂P, δ < condExp (otherEdges e) P
      ({ω' : Config | (ω' e : ℝ) < t - δ}.indicator fun _ => (1 : ℝ)) ω)
    (v' : ℤ × ℤ) (P' Q : List (ℤ × ℤ)) (hlen : P'.length = Q.length) (hne : P' ≠ Q) :
    ∃ (a b : ℝ) (Gfull : Set Config) (C : ℕ → Set Config) (elig R : ℕ → Edge → Set Config),
      0 < a ∧ 0 < b ∧ MeasurableSet Gfull ∧ (∀ᵐ ω ∂P, ω ∈ Gfull) ∧
      (∀ n, MeasurableSet (C n)) ∧ Tendsto (fun n => P (C n)) atTop (𝓝 1) ∧
      (∀ n e, MeasurableSet (elig n e)) ∧ (∀ n e, MeasurableSet (R n e)) ∧
      (∀ n e, R n e ⊆ (competingEvent G δ v' P' Q)ᶜ) ∧
      (∀ n, ∀ ω ∈ competingEvent G δ v' P' Q ∩ C n, ∃ F : Finset Edge,
        (∀ e ∈ F, ¬ PartB.IsBoxEdge n e ∧ ω ∈ elig n e) ∧ a * n ≤ F.card) ∧
      (∀ n ω, ∀ F : Finset Edge,
        (∀ e ∈ F, ¬ PartB.IsBoxEdge n e ∧ ω ∈ R n e) → (F.card : ℝ) ≤ b * n) ∧
      ∀ n e, ¬ PartB.IsBoxEdge n e → ∀ ω ∈ competingEvent G δ v' P' Q ∩ C n ∩ elig n e,
        ∀ s : ℝ≥0, (s : ℝ) < t - δ → Function.update ω e s ∈ Gfull →
          Coalesce (G ω 0) (G (Function.update ω e s) 0) → Function.update ω e s ∈ R n e := by
  exact exists_resampling_data_of_competing_proof P hP hG v' P' Q hlen hne

/-- **The competing event is null** (assembly): for the heavy-edge data
`t, δ, γ` of the heavy-edge condition in A2, the competing event `A(v', P, Q, δ)` with `|P| = |Q|`, `P ≠ Q` has probability `0`. Apply
the resampling count lemma (`PartB.measure_eq_zero_of_resampling_count`, hypotheses `hA hC hClim ha hb hp elig helig R hR hRA hcount hsum
hcond`) to the data above, with `hcond` from the conditional lowering statement (`I = A ∩ C n ∩ elig n e`, `R = R n e`, `c = t - δ`). -/
theorem measure_competingEvent_eq_zero (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : IsCanonicalFamily P G r) {t δ γ : ℝ}
    (_ht : 0 < t) (_hδ : 0 < δ) (_hγ : 0 < γ)
    (_hlow : ∀ e : Edge, ∀ᵐ ω ∂P, δ < condExp (otherEdges e) P
      ({ω' : Config | (ω' e : ℝ) < t - δ}.indicator fun _ => (1 : ℝ)) ω)
    (v' : ℤ × ℤ) (P' Q : List (ℤ × ℤ)) (hlen : P'.length = Q.length) (hne : P' ≠ Q) :
    P (competingEvent G δ v' P' Q) = 0 := by
  exact measure_competingEvent_eq_zero_proof P hP hG v' P' Q hlen hne

/-- **The finite-edit defect lemma, divergence part**: for `r` with a canonical family `G`,
almost surely there is a Busemann function `B` of `G(ω)(0)` such that for every root `v` and every ray `g ∈ rays ω v`
with `g ≠ G(ω)(v)` the defect `j ↦ T(v, g_j) - B(v, g_j)` is monotone and tends to `+∞`. (Existence of `B` from
`BusemannLinearTo`; monotone by the monotonicity of defects; if the defect were bounded, the reduction to a suffix gives
a competing event, which is null for the countably many parameters; a monotone unbounded sequence tends to `+∞`.)
Only the divergence is stated: the "consequently ... finite random set `F`" sentence is not used by the fusion
proposition, which uses only the divergence along a non-canonical ray. -/
theorem ae_defect_tendsto_atTop (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : IsCanonicalFamily P G r) :
    ∀ᵐ ω ∂P, ∃ B, IsBusemann ω (G ω 0) B ∧ ∀ v : ℤ × ℤ, ∀ g ∈ rays ω v, g ≠ G ω v →
      Monotone (fun j => (passageTime ω v (g j) : ℝ) - B v (g j)) ∧
        Tendsto (fun j => (passageTime ω v (g j) : ℝ) - B v (g j)) atTop atTop := by
  exact ae_defect_tendsto_atTop_proof P hP hG

end AhlbergHoffman.A2.PartD
