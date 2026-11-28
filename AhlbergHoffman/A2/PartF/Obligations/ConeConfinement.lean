/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.Core.Wedge
public import AhlbergHoffman.A2.Core.Metric
import AhlbergHoffman.A2.PartF.Wired

/-!
# The horizontal chart and cone confinement

The order coordinate `r(ρ) = ρ(e₁)` is a strictly increasing homeomorphism of `J`, the cone height `H_J(z; ω)` is
finite, covariant and Borel, and every ray with label in `J` (resp. `-J`) lies in `Q⁺(z, H_J(z; ω))` (resp. `Q⁻`).

Conventions. `H_J(z; ω)` is `coneHeight C J ω z : EReal` (defined in `AhlbergHoffman.A2.PartF.Core.Cones`); the cones take a real
height, so the containment statements are stated for every real `H` with `coneHeight C J ω z ≤ H` (which contains
`H = H_J(z; ω)` once `coneHeight` is finite, `ae_coneHeight_nonneg_lt_top`). A ray `g` has its slope in `J` when it is
Busemann-linear to some `ρ ∈ D` with `ρ ∈ J` (the label `ρ(g)` is the relation `BusemannLinearTo`), in `-J` when `-ρ ∈ J`.
The wedge `W_z(R⁻, R⁺)` needs an exterior reference ray and the proofs of its hypotheses; the statements quantify
over these proofs (domain proofs as arguments), the exterior reference being `G_{-ρ_ℓ}(z)` (for `J`) and `G_{ρ_ℓ}(z)` (for `-J`).
`chartR_strictMonoOn` and `chartR_homeomorph` are deterministic statements about the chart `J` and `(C1)` alone.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-- **Strict monotonicity of the order coordinate.** Under `(C1)`, if
`ρ₁, ρ₂ ∈ J` and `ρ₁` is strictly clockwise before `ρ₂` along `J` (`ρ₁ = ρ_ℓ ≠ ρ₂`, or `(ρ₂, ρ₁, ρ_ℓ)` strictly
counterclockwise), then `r(ρ₁) < r(ρ₂)` where `r(ρ) = ρ(e₁)`. Uses: planar convex geometry (the
supporting functionals `ρ_i` satisfy `ρ_i(p_i) = 1`, `ρ_1(p_2), ρ_2(p_1) ≤ 1`, and the clockwise order of contact points of `∂B`
follows that of the normals), `(C1)`. Proof (three cases): choose `u_i ∈ S_{ρ_i}` and `p_i = u_i / μ(u_i) = (x_i, y_i)`, so
`y_i > 0` by `(C1)`; write `ρ_i = (r_i, t_i)`; if `r_1 = r_2` then `t_1 ≠ t_2`, and `t_2 > t_1` gives `1 ≥ ρ_2(p_1) = 1 + (t_2 - t_1) y_1 > 1`,
symmetrically for `t_1 > t_2`, impossible; if `p_1 ≠ p_2` the clockwise order gives `x_1/y_1 < x_2/y_2` and subtracting
`0 ≥ (ρ_2 - ρ_1)(p_1)/y_1` from `0 ≤ (ρ_2 - ρ_1)(p_2)/y_2` gives `(r_2 - r_1)(x_2/y_2 - x_1/y_1) ≥ 0`, forcing `r_2 > r_1`; if
`p_1 = p_2 = (x, y)` then `ρ_2 - ρ_1 = λ (y, -x)` with `λ > 0` and `r_2 - r_1 = λ y > 0`. -/
theorem chartR_strictMonoOn {μ : PlaneNorm} {J : Chart} (hC1 : J.C1 μ) :
    ∀ ρ₁ ∈ J.arc μ, ∀ ρ₂ ∈ J.arc μ,
      ((ρ₁ = J.ρl ∧ ρ₂ ≠ J.ρl) ∨ SlopeCCW ρ₂ ρ₁ J.ρl) → Chart.r ρ₁ < Chart.r ρ₂ := by
  exact Wired.F230 hC1

/-- **The order coordinate is a homeomorphism.** Under
`(C1)` and `ρ_ℓ, ρ_r` supporting, `r(ρ) = ρ(e₁)` is a homeomorphism of the arc `J` (a subspace of the functionals) onto the interval
`[r(ρ_ℓ), r(ρ_r)] ⊂ ℝ`; together with `chartR_strictMonoOn` it is a strictly increasing homeomorphism for the clockwise order from `ρ_ℓ` to `ρ_r`.
Uses: `chartR_strictMonoOn`, compactness of the dual circle (`AhlbergHoffman.Convex.isCompact_setOf_isSupporting`), connectedness of the arc
of supporting functionals between two of them. Proof: `r` is continuous and injective on `J` by `chartR_strictMonoOn`; `J` is compact (closed arc of the
compact dual circle) and connected (an arc), so `r` maps it homeomorphically onto its image, which is an interval with endpoints
`r(ρ_ℓ) < r(ρ_r)` (the extreme values by monotonicity), i.e. `[r(ρ_ℓ), r(ρ_r)]` (for `ρ_ℓ = ρ_r` both sides are a point). -/
theorem chartR_homeomorph {μ : PlaneNorm} {J : Chart} (hsl : IsSupporting μ J.ρl)
    (hsr : IsSupporting μ J.ρr) (hC1 : J.C1 μ) :
    ∃ h : J.arc μ ≃ₜ Set.Icc (Chart.r J.ρl) (Chart.r J.ρr),
      ∀ ρ : J.arc μ, ((h ρ : Set.Icc (Chart.r J.ρl) (Chart.r J.ρr)) : ℝ) = Chart.r (ρ : Slope) := by
  exact Wired.F231 hsl hsr hC1

/-- **The cone height is finite and nonnegative.** Almost surely, for
every `z`, `0 ≤ H_J(z; ω) < ∞`. Uses: `IsCanon` (`Dir(G_r(z)) ⊆ S_r`, `G_r(z) ∈ Tree_z`), `(C1)`
(contact directions in `{d₂ > 2 s_J |d₁|}`; `-S_ρ` in `{d₂ < -2 s_J |d₁|}`), `hQ` (`ρ_ℓ, ρ_r, -ρ_ℓ, -ρ_r ∈ Q ⊆ D`). Proof: `H_J ≥ 0` because
`w = z` is a vertex of each of the four rays and contributes `0`; along `G_{ρ_ℓ}(z)`, `G_{ρ_r}(z)` the quantity
`s_J |w₁ - z₁| - (w₂ - z₂)` tends to `-∞` since all asymptotic directions lie in `{d₂ > 2 s_J |d₁|}` (a ray tends to infinity, so
`|w - z| → ∞` and `(w - z)/|w - z|` accumulates only on `S_ρ`); the same for `-J` with `s_J |w₁ - z₁| + (w₂ - z₂)`; so each of the four suprema is
a supremum of a sequence tending to `-∞` or with finite max, hence finite. -/
theorem ae_coneHeight_nonneg_lt_top (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) :
    ∀ᵐ ω ∂P, ∀ z : Vertex, 0 ≤ coneHeight C J ω z ∧ coneHeight C J ω z < ⊤ := by
  exact Wired.F232 P hP hμ hQ hC hJ

/-- **Covariance and measurability of the cone height.** Almost surely,
`H_J(z; ω) = H_J(0; θ_z ω)` for every `z`, and for every `z` the map `ω ↦ H_J(z; ω) ∈ [-∞, ∞]` is Borel (for every `ω`).
Uses: covariance of the canonical families (`IsCanon`, `IsCoalescingFamily`: `G (θ_z ω) x = G ω (x + z) - z`, almost surely for the
four slopes `ρ_ℓ, ρ_r, -ρ_ℓ, -ρ_r ∈ Q ⊆ D`), measurability of `C.G r` for `r ∈ D`. Proof: `G_r(θ_z ω)(0) = G_r(ω)(z) - z`, so the vertices
`w` of the rays from `0` in `θ_z ω` are the `v - z` for the vertices `v` of the rays from `z` in `ω`, and the expressions
`s_J |w₁| ∓ w₂` and `s_J |v₁ - z₁| ∓ (v₂ - z₂)` agree; measurability: each supremum is over the countable index set of the vertices, of
`ω ↦ s_J |G_r(ω)(z)_k.1 - z₁| ∓ (G_r(ω)(z)_k.2 - z₂)`, which is measurable because `G_r` is. -/
theorem coneHeight_covariant_measurable (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) :
    (∀ᵐ ω ∂P, ∀ z : Vertex, coneHeight C J ω z = coneHeight C J (latticeShift z ω) 0) ∧
      ∀ z : Vertex, Measurable fun ω => coneHeight C J ω z := by
  exact Wired.F233 P hP hμ hQ hC hJ

/-- **Rays with slope in `J` lie between the end rays and in the
wedge.** Almost surely, for every `z` and every ray `g ∈ Tree_z(ω)` that is Busemann-linear to some `ρ ∈ D ∩ J`:
`G_{ρ_r}(z) ⪯ g ⪯ G_{ρ_ℓ}(z)` in the cut order, and `g` lies in the wedge `W_z(G_{ρ_r}(z), G_{ρ_ℓ}(z))` (exterior reference
ray `G_{-ρ_ℓ}(z)`, on the event where the wedge hypotheses hold). Uses: `cutLE_iff_label_mem_closedBin` with `α = ρ_ℓ`, `β = ρ_r` (or
`g = G_{ρ_ℓ}(z), G_{ρ_r}(z)` when `ρ ∈ {ρ_ℓ, ρ_r}`), `cutOrder_chain` (`EndsCCW (G_{ρ_ℓ}) (G_{-ρ_ℓ}) (G_{ρ_r})`),
`AhlbergHoffman.A2.PartC.range_middle_subset_wedge`, `AhlbergHoffman.A2.PartC.treeSBtw_of_endsCCW`,
`AhlbergHoffman.A2.PartC.range_left_subset_wedge`, `range_right_subset_wedge` (the wedge API). Proof: the sandwich is the order
characterization with `α = ρ_ℓ`, `β = ρ_r ∈ Q ∩ J`; a ray whose end lies between the ends of `G_{ρ_r}(z)` and `G_{ρ_ℓ}(z)` (with
`G_{-ρ_ℓ}(z)` outside the interval) lies in the wedge by the wedge API (`TreeSBtw` from the strict `EndsCCW`, the boundary rays by the
left/right lemmas). -/
theorem ae_ray_mem_wedge_of_label_mem_arc (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) :
    ∀ᵐ ω ∂P, ∀ z : Vertex, ∀ g ∈ rays ω z, ∀ ρ ∈ slopeSet P ∩ J.arc μ, BusemannLinearTo ω g ρ →
      (cutLE C J ω z (C.G J.ρr ω z) g ∧ cutLE C J ω z g (C.G J.ρl ω z)) ∧
      ∀ (hω : IsMetricConfig ω) (hRm : C.G J.ρr ω z ∈ rays ω z) (hRp : C.G J.ρl ω z ∈ rays ω z)
        (hE : C.G (-J.ρl) ω z ∈ rays ω z)
        (hext : C.G J.ρr ω z = C.G J.ρl ω z ∨
          EndsCCW (C.G J.ρl ω z) (C.G (-J.ρl) ω z) (C.G J.ρr ω z)),
        ∀ k, g k ∈ wedge (C.G J.ρr ω z) (C.G J.ρl ω z) (C.G (-J.ρl) ω z) hω hRm hRp hE hext := by
  exact Wired.F234 P hP hμ hQ hC hJ

/-- **Rays with slope in `-J` lie between the end rays
of `-J` and in the wedge.** Almost surely, for every `z` and every ray `g ∈ Tree_z(ω)` Busemann-linear to some `ρ ∈ D` with `-ρ ∈ J`:
`G_{-ρ_r}(z) ⪯ g ⪯ G_{-ρ_ℓ}(z)`, and `g` lies in the wedge `W_z(G_{-ρ_r}(z), G_{-ρ_ℓ}(z))` (exterior reference ray `G_{ρ_ℓ}(z)`, on the
event where the wedge hypotheses hold). Uses: `cutLE_iff_neg_label_mem_closedBin` with `α = ρ_ℓ`, `β = ρ_r`, `cutOrder_chain` (`EndsCCW (G_{-ρ_ℓ}) (G_{ρ_ℓ})
(G_{-ρ_r})`), the wedge API of `ae_ray_mem_wedge_of_label_mem_arc`. Proof: as `ae_ray_mem_wedge_of_label_mem_arc`, with the argument re-run for `-J` (no covariance of the objects is used). -/
theorem ae_ray_mem_wedge_of_neg_label_mem_arc (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) :
    ∀ᵐ ω ∂P, ∀ z : Vertex, ∀ g ∈ rays ω z, ∀ ρ ∈ slopeSet P, -ρ ∈ J.arc μ → BusemannLinearTo ω g ρ →
      (cutLE C J ω z (C.G (-J.ρr) ω z) g ∧ cutLE C J ω z g (C.G (-J.ρl) ω z)) ∧
      ∀ (hω : IsMetricConfig ω) (hRm : C.G (-J.ρr) ω z ∈ rays ω z) (hRp : C.G (-J.ρl) ω z ∈ rays ω z)
        (hE : C.G J.ρl ω z ∈ rays ω z)
        (hext : C.G (-J.ρr) ω z = C.G (-J.ρl) ω z ∨
          EndsCCW (C.G (-J.ρl) ω z) (C.G J.ρl ω z) (C.G (-J.ρr) ω z)),
        ∀ k, g k ∈ wedge (C.G (-J.ρr) ω z) (C.G (-J.ρl) ω z) (C.G J.ρl ω z) hω hRm hRp hE hext := by
  exact Wired.F235 P hP hμ hQ hC hJ

/-- **The wedge lies in the upper cone.** Almost surely, for every `z`,
every `H ∈ ℝ` with `H_J(z; ω) ≤ H`, and on the event where the wedge hypotheses hold, `W_z(G_{ρ_r}(z), G_{ρ_ℓ}(z)) ∩ ℤ² ⊆ Q⁺(z, H)`.
Uses: `ae_coneHeight_nonneg_lt_top` (finite height), `(C1)`, `cutOrder_chain` (the end of `G_{-ρ_ℓ}` lies outside `[end G_{ρ_r}, end G_{ρ_ℓ}]`), polygonal Jordan
separation and convexity, the wedge API (`AhlbergHoffman.A2.PartC.mem_wedge_iff_of_endsCCW`,
`AhlbergHoffman.Planar.eventually_isRightOf_iff`, `AhlbergHoffman.A2.PartE.exists_isLeftOf_of_slopeCone_of_ref`). Proof: the planar cone
`Q_ℝ⁺(z, H) = {p₂ - z₂ ≥ s_J |p₁ - z₁| - H}` is closed and convex and contains both boundary rays (by the choice of `H ≥ H_J` and convexity on lattice unit
edges); its complement is connected, disjoint from the boundary rays, and contains the remote tail of `G_{-ρ_ℓ}(z)` (its direction lies in
`{d₂ < -2 s_J |d₁|}`); as `end(G_{-ρ_ℓ}) ∉ [end G_{ρ_r}, end G_{ρ_ℓ}]` that tail lies in the exterior component of the wedge (the side-location criterion for ends
relative to a wedge, in the lattice form of `PartC`), so the complement of the cone lies in the exterior component and the lattice points of the wedge lie in `Q⁺(z, H)`. -/
theorem ae_wedge_subset_Qplus (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) :
    ∀ᵐ ω ∂P, ∀ z : Vertex, ∀ H : ℝ, coneHeight C J ω z ≤ (H : EReal) →
      ∀ (hω : IsMetricConfig ω) (hRm : C.G J.ρr ω z ∈ rays ω z) (hRp : C.G J.ρl ω z ∈ rays ω z)
        (hE : C.G (-J.ρl) ω z ∈ rays ω z)
        (hext : C.G J.ρr ω z = C.G J.ρl ω z ∨
          EndsCCW (C.G J.ρl ω z) (C.G (-J.ρl) ω z) (C.G J.ρr ω z)),
        wedge (C.G J.ρr ω z) (C.G J.ρl ω z) (C.G (-J.ρl) ω z) hω hRm hRp hE hext ⊆ Qplus z H := by
  exact Wired.F236 P hP hμ hQ hC hJ

/-- **The opposite wedge lies in the lower cone.** Almost
surely, for every `z`, every `H ∈ ℝ` with `H_J(z; ω) ≤ H`, and on the event where the wedge hypotheses hold,
`W_z(G_{-ρ_r}(z), G_{-ρ_ℓ}(z)) ∩ ℤ² ⊆ Q⁻(z, H)`. Uses: as `ae_wedge_subset_Qplus`, using the remote tail of `G_{ρ_ℓ}(z)` (direction in `{d₂ > 2 s_J |d₁|}`) in the
complement of `Q_ℝ⁻(z, H)` and `end(G_{ρ_ℓ}) ∉ [end G_{-ρ_r}, end G_{-ρ_ℓ}]` (`cutOrder_chain`). Proof: the argument of `ae_wedge_subset_Qplus` with the roles of `J` and
`-J` exchanged (no covariance is used). -/
theorem ae_wedge_subset_Qminus (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) :
    ∀ᵐ ω ∂P, ∀ z : Vertex, ∀ H : ℝ, coneHeight C J ω z ≤ (H : EReal) →
      ∀ (hω : IsMetricConfig ω) (hRm : C.G (-J.ρr) ω z ∈ rays ω z) (hRp : C.G (-J.ρl) ω z ∈ rays ω z)
        (hE : C.G J.ρl ω z ∈ rays ω z)
        (hext : C.G (-J.ρr) ω z = C.G (-J.ρl) ω z ∨
          EndsCCW (C.G (-J.ρl) ω z) (C.G J.ρl ω z) (C.G (-J.ρr) ω z)),
        wedge (C.G (-J.ρr) ω z) (C.G (-J.ρl) ω z) (C.G J.ρl ω z) hω hRm hRp hE hext ⊆ Qminus z H := by
  exact Wired.F237 P hP hμ hQ hC hJ

/-- **Cone confinement of the rays with slope in `J`.** Almost surely, for every
`z`, every `H ∈ ℝ` with `H_J(z; ω) ≤ H` (in particular `H = H_J(z; ω)`, finite by `ae_coneHeight_nonneg_lt_top`), and every ray `g ∈ Tree_z(ω)` Busemann-linear to some
`ρ ∈ D ∩ J`, the ray lies in `Q⁺(z, H)`: `g k ∈ Q⁺(z, H)` for all `k`. Uses: `ae_ray_mem_wedge_of_label_mem_arc`, `ae_wedge_subset_Qplus`, `cutOrder_chain`,
`cutLE_iff_label_mem_closedBin`. Proof: by `ae_ray_mem_wedge_of_label_mem_arc`
`g` lies in the wedge `W_z(G_{ρ_r}(z), G_{ρ_ℓ}(z))` (the wedge hypotheses hold almost surely: the rays are geodesic rays from `z`, and
`EndsCCW (G_{ρ_ℓ}) (G_{-ρ_ℓ}) (G_{ρ_r})` by `cutOrder_chain`), and the wedge lies in `Q⁺(z, H)` by `ae_wedge_subset_Qplus`. -/
theorem ae_ray_mem_Qplus_of_label_mem_arc (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) :
    ∀ᵐ ω ∂P, ∀ z : Vertex, ∀ H : ℝ, coneHeight C J ω z ≤ (H : EReal) →
      ∀ g ∈ rays ω z, ∀ ρ ∈ slopeSet P ∩ J.arc μ, BusemannLinearTo ω g ρ → ∀ k, g k ∈ Qplus z H := by
  exact Wired.F238 P hP hμ hQ hC hJ

/-- **Cone confinement of the rays with slope in `-J`.** Almost surely, for every
`z`, every `H ∈ ℝ` with `H_J(z; ω) ≤ H`, and every ray `g ∈ Tree_z(ω)` Busemann-linear to some `ρ ∈ D` with `-ρ ∈ J`, the ray lies in
`Q⁻(z, H)`. Uses: `ae_ray_mem_wedge_of_neg_label_mem_arc`, `ae_wedge_subset_Qminus`, `cutOrder_chain`, `cutLE_iff_neg_label_mem_closedBin`.
Proof: as `ae_ray_mem_Qplus_of_label_mem_arc`, with `ae_ray_mem_wedge_of_neg_label_mem_arc` and `ae_wedge_subset_Qminus`. -/
theorem ae_ray_mem_Qminus_of_neg_label_mem_arc (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) :
    ∀ᵐ ω ∂P, ∀ z : Vertex, ∀ H : ℝ, coneHeight C J ω z ≤ (H : EReal) →
      ∀ g ∈ rays ω z, ∀ ρ ∈ slopeSet P, -ρ ∈ J.arc μ → BusemannLinearTo ω g ρ → ∀ k, g k ∈ Qminus z H := by
  exact Wired.F239 P hP hμ hQ hC hJ

end AhlbergHoffman.A2.PartF
