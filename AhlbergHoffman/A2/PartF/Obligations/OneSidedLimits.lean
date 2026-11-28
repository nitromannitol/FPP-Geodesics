/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Surface.IsCoalescingFamily
public import AhlbergHoffman.Statements.Rays
import AhlbergHoffman.A2.PartF.Wired

/-!
# The cut order and the one-sided objects

The cut order `⪯` at `Γ⋆ = end(G_{r⋆})` and its chain of canonical rays, the order characterization of rays, the accumulation
sets `D_acc^±`, the one-sided limits `G_{ρ±}`, `B_{ρ±}` on accumulated sides, the canonical
endpoint families on isolated sides, the bad slopes, the calibration, the min/max characterization, the negative
families and the joint Borel measurability.

Conventions. The cut order `⪯` at the root `x` is `cutLE C J ω x` (`PartD.EndsLE (C.G J.rStar ω x)`); the slope label
`ρ(g)` of a ray `g` is the relation `BusemannLinearTo ω g ρ` (unique on `Ω_all`); `Ω_1` is not a parameter: the
statements read `∀ᵐ ω ∂P, …`. The one-sided data `O : OneSided` with `IsOneSided P μ Q J C O` are the one-sided objects
(the specification contains the limits on accumulated sides and the canonical objects on non-accumulated sides, so the
convention on isolated sides is part of `IsOneSided`).

Two facts have no separate statement: the convention on isolated sides is the `¬ acc` clause of
`OneSideSpec` (that the isolated sides lie in `Q` is the second clause of `accumulation_sets`), and the one-sided objects
are defined by `OneSided`/`IsOneSided`, with the existence `exists_isOneSided`.

The bad-slope equalities hold for `G_{r±}`, `B_{r±}` and also for `G_{(-r)±}`, `B_{(-r)±}` (`D_bad` is `D₄`-invariant);
`oneSided_eq_canonical_of_mem_badSlopes` states both, and the min/max characterization of the negative families
(`oneSided_neg_eq_min_max_labelRays`) needs the second.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-- **The chain of the cut order.** Almost surely, simultaneously for
all roots `x` and all `α, β ∈ Q ∩ J` with `α` strictly clockwise before `β` (`r(α) < r(β)`),
`Γ⋆ ≺ G_{ρ_r} ⪯ G_β ≺ G_α ⪯ G_{ρ_ℓ} ≺ G_{-ρ_r} ⪯ G_{-β} ≺ G_{-α} ⪯ G_{-ρ_ℓ}` (all rays at the root `x`,
`Γ⋆ = end(G_{r⋆}(x))`, `⪯`, `≺` the cut order `cutLE`, `cutLT`). Uses: the choice of `r⋆` (`r⋆ ∈ Q` and the `70°`
separation from `±J`), `chartR_strictMonoOn` (`r` strictly increasing clockwise on `J`),
`AhlbergHoffman.A2.canonicalFamily_cyclic_order` (for the countable family `{r⋆} ∪ ±(Q ∩ J)`),
`AhlbergHoffman.A2.PartD.EndsLE` and its API (`PartD.EndsLE.trans`, `endsLE_or_endsLT`), `IsSlopeNet` (`-q ∈ Q`). Proof: the
order of the normals `r⋆, ρ_r, β, α, ρ_ℓ, -ρ_r, -β, -α, -ρ_ℓ` is counterclockwise cyclic: the contact points of `J` lie in an
arc of width `< 20°`, those of `-J` in the opposite arc, those of `r⋆` at distance `≥ 70°` from both (choice of `r⋆`), and inside
`J` the clockwise order is the `r`-order (`chartR_strictMonoOn`); `canonicalFamily_cyclic_order` turns the strict triples of slopes into `EndsCCW` triples of the
canonical families simultaneously (countably many slopes), and `EndsLE`, `EndsLT` are then read off, the two weak
inequalities holding with equality (`Coalesce`) exactly when `β = ρ_r`, `α = ρ_ℓ` (resp. their negatives). -/
theorem cutOrder_chain (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChartArc μ Q J) :
    ∀ᵐ ω ∂P, ∀ x : Vertex, ∀ α ∈ Q ∩ J.arc μ, ∀ β ∈ Q ∩ J.arc μ, Chart.r α < Chart.r β →
      cutLT C J ω x (C.G J.rStar ω x) (C.G J.ρr ω x) ∧
      cutLE C J ω x (C.G J.ρr ω x) (C.G β ω x) ∧
      cutLT C J ω x (C.G β ω x) (C.G α ω x) ∧
      cutLE C J ω x (C.G α ω x) (C.G J.ρl ω x) ∧
      cutLT C J ω x (C.G J.ρl ω x) (C.G (-J.ρr) ω x) ∧
      cutLE C J ω x (C.G (-J.ρr) ω x) (C.G (-β) ω x) ∧
      cutLT C J ω x (C.G (-β) ω x) (C.G (-α) ω x) ∧
      cutLE C J ω x (C.G (-α) ω x) (C.G (-J.ρl) ω x) := by
  exact Wired.F210 P hP hμ hQ hC hJ

/-- **The order characterization of rays.** Almost surely, for every root `x`, all `α, β ∈ Q ∩ J` with `r(α) < r(β)` and every ray
`g ∈ Tree_x(ω)`: `G_β(x) ⪯ g ⪯ G_α(x)` if and only if the slope of `g` lies in `D ∩ [α, β]_J`, that is, `g` is
Busemann-linear to some `ρ ∈ D` with `r(α) ≤ r(ρ) ≤ r(β)`, `ρ ∈ J`. Uses: `cutOrder_chain`, `chartR_strictMonoOn`, the choice of `r⋆`,
`AhlbergHoffman.A2.retained_busemann_linear` (almost surely every retained ray has exactly one label, which is
its Busemann slope), `AhlbergHoffman.A2.gap_end_intervals_empty` (every ray is retained), `AhlbergHoffman.A2.fixed_slope_uniqueness`
(a ray of slope `α ∈ Q` is `G_α(x)`), `AhlbergHoffman.A2.all_rays_busemann_linear` (every ray has a slope in `D`).
Proof: every ray is retained, so it has a unique label `ρ(g)` in the sense of `IsLabel` for the net `Q` (the net `Q`
is a label skeleton, adding the quarter-turn orbit of a reference slope), and the label is its Busemann slope; for
`ρ(g) ∈ D` and `q₁ < ρ(g) < q₂` in `Q` the label property puts `end(g)` strictly between `G_{q₁}`, `G_{q₂}`; at `ρ(g) = α, β`
fixed-slope uniqueness gives `g = G_α(x), G_β(x)`; for `ρ(g)` outside `[α, β]_J` there are net points on both sides (gap
endpoints where `D` is not accumulated), so `g` is outside `[G_β(x), G_α(x)]`; the cut at `r⋆` does not interfere by `cutOrder_chain`. -/
theorem cutLE_iff_label_mem_closedBin (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChartArc μ Q J) :
    ∀ᵐ ω ∂P, ∀ x : Vertex, ∀ α ∈ Q ∩ J.arc μ, ∀ β ∈ Q ∩ J.arc μ, Chart.r α < Chart.r β →
      ∀ g ∈ rays ω x,
        (cutLE C J ω x (C.G β ω x) g ∧ cutLE C J ω x g (C.G α ω x)) ↔
          ∃ ρ ∈ slopeSet P ∩ J.closedBin μ α β, BusemannLinearTo ω g ρ := by
  exact Wired.F211 P hP hμ hQ hC hJ

/-- **The order characterization of rays on
the opposite arc.** Almost surely, for every root `x`, all `α, β ∈ Q ∩ J` with `r(α) < r(β)` and every ray `g ∈ Tree_x(ω)`:
`G_{-β}(x) ⪯ g ⪯ G_{-α}(x)` if and only if `-ρ(g) ∈ D ∩ [α, β]_J`, that is, `g` is Busemann-linear to some `ρ ∈ D`
with `-ρ ∈ [α, β]_J`. Uses: as `cutLE_iff_label_mem_closedBin`, with `cutOrder_chain` on the chain of `-J` and `IsSlopeNet` (`-Q = Q`). Proof: as `cutLE_iff_label_mem_closedBin`
for the family `G_{-q}`, `q ∈ Q ∩ J`; the label of `g` relative to the net `Q` is `ρ(g)` (the net contains `-Q`), and `ρ(g) ∈ -J`
means `-ρ(g) ∈ J`; the chain `G_{-β} ≺ G_{-α}` of `cutOrder_chain` plays the role of the chain of `J`. -/
theorem cutLE_iff_neg_label_mem_closedBin (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChartArc μ Q J) :
    ∀ᵐ ω ∂P, ∀ x : Vertex, ∀ α ∈ Q ∩ J.arc μ, ∀ β ∈ Q ∩ J.arc μ, Chart.r α < Chart.r β →
      ∀ g ∈ rays ω x,
        (cutLE C J ω x (C.G (-β) ω x) g ∧ cutLE C J ω x g (C.G (-α) ω x)) ↔
          ∃ ρ ∈ slopeSet P, -ρ ∈ J.closedBin μ α β ∧ BusemannLinearTo ω g ρ := by
  exact Wired.F212 P hP hμ hQ hC hJ

/-- **The accumulation sets.** Every smooth slope of `int(J)` is
accumulated from both sides in `Q ∩ J`, `D_sm ∩ int(J) ⊆ D_acc^- ∩ D_acc^+`, and the non-accumulated points of `D ∩ int(J)`
lie in `Q`: `(D ∩ int(J)) \ D_acc^± ⊆ Q ∩ int(J)` (every isolated side of `D` in `int J` is a gap endpoint). Uses:
`chartR_strictMonoOn` (`r` strictly increasing and a homeomorphism on `J`), `IsSlopeNet` (`hQ`: `Q ⊆ D` dense in `D`, contains the gap
endpoints), `AhlbergHoffman.A2.PartA.isCompact_slopeSet`. Proof: `D_sm ∩ Q = ∅`, so a smooth slope `ρ ∈ int J` is not a gap
endpoint, hence a limit of points of `D` from each side, and `Q` is dense in `D` and `int J` is open, giving net points of
`Q ∩ J` with `r(q) ↑ r(ρ)` and `r(q) ↓ r(ρ)` (using `chartR_strictMonoOn` to read the sides in the `r`-coordinate); conversely if no net point of
`Q ∩ J` lies in `(r(ρ) - ε, r(ρ))`, density of `Q` in `D` leaves no point of `D` there, so by compactness of `D` the nearest point
of `D` clockwise of `ρ` bounds a gap with endpoint `ρ`, and gap endpoints lie in `Q`. -/
theorem accumulation_sets (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {J : Chart} (hJ : IsChartArc μ Q J) :
    smoothSlopes μ (slopeSet P) Q ∩ J.int μ ⊆
        accLeft μ (slopeSet P) Q J ∩ accRight μ (slopeSet P) Q J ∧
      (slopeSet P ∩ J.int μ) \ accLeft μ (slopeSet P) Q J ⊆ Q ∩ J.int μ ∧
      (slopeSet P ∩ J.int μ) \ accRight μ (slopeSet P) Q J ⊆ Q ∩ J.int μ := by
  exact Wired.F213 P hP hμ hQ hJ

/-- **The accumulation sets are Borel**: `D_acc^-`, `D_acc^+` are Borel sets of functionals. Uses: `AhlbergHoffman.A2.PartA.isCompact_slopeSet`
(`D` closed), `hQ.2.1` (`Q` countable), continuity of `r`. Proof: `D_acc^∓ = D ∩ int(J) ∩ ⋂_{n ≥ 1} ⋃_{q ∈ Q ∩ J}
{ρ | r(ρ) - 1/n < r(q) < r(ρ)}` (resp. `r(ρ) < r(q) < r(ρ) + 1/n`): `D` is closed, `int J` is Borel (supporting is closed, the cyclic
order `SlopeCCW` is an open condition on the normals), the sets `{ρ | r(ρ) < r(q) + t}` are open, and the union over the countable `Q`
and the intersection over `n` are countable. -/
theorem measurableSet_accLeft_accRight (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {J : Chart} (hJ : IsChart P μ Q J) :
    MeasurableSet (accLeft μ (slopeSet P) Q J) ∧ MeasurableSet (accRight μ (slopeSet P) Q J) := by
  exact Wired.F214 P hP hμ hQ hJ

/-- **Existence of the prefix limits of the canonical rays.**
Almost surely, for every `ρ ∈ D ∩ int(J)`, every root `x`, and on each accumulated side (`ρ ∈ D_acc^+`, approach
`q ∈ Q ∩ J`, `r(q) ↓ r(ρ)`; `ρ ∈ D_acc^-`, approach `r(q) ↑ r(ρ)`), the rays `G_q(x)` converge in the prefix topology (the
topology of `ℕ → ℤ × ℤ` over the discrete lattice), and so do the rays `G_{-q}(x)`. Uses: `cutOrder_chain` (`q ↦ G_q(x)`, `q ↦ G_{-q}(x)` are
monotone in the cut order on `Q ∩ J`), `chartR_strictMonoOn`, `accumulation_sets`, the closed rooted intervals and compact order-convex
cylinders of the cut order (`AhlbergHoffman.A2.PartD.isClosed_rootedInterval`), `AhlbergHoffman.A2.PartA.ae_tendsto_of_monotone`,
`AhlbergHoffman.Planar.rayCode` (lexicographic code of rays). Proof: the cut order restricted to rays from `x` is the lexicographic
order of the prefix codes (order-convex cylinders); a monotone family of rays in it, indexed along the filter by the
`r`-coordinate (`chartR_strictMonoOn`), converges in the prefix topology (monotone sequences of codes in the compact space of rays converge to the sup
or the inf), for the countable filter base given by an enumeration of `Q ∩ J`; the same for `-q`. -/
theorem ae_tendsto_canonicalRays_oneSided (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x : Vertex,
      (ρ ∈ accRight μ (slopeSet P) Q J →
        (∃ g : Ray, Tendsto (fun q => C.G q ω x) (rightFilter μ Q J ρ) (𝓝 g)) ∧
          ∃ g : Ray, Tendsto (fun q => C.G (-q) ω x) (rightFilter μ Q J ρ) (𝓝 g)) ∧
      (ρ ∈ accLeft μ (slopeSet P) Q J →
        (∃ g : Ray, Tendsto (fun q => C.G q ω x) (leftFilter μ Q J ρ) (𝓝 g)) ∧
          ∃ g : Ray, Tendsto (fun q => C.G (-q) ω x) (leftFilter μ Q J ρ) (𝓝 g)) := by
  exact Wired.F215 P hP hμ hQ hC hJ

/-- **Existence of the cocycle limits.** Almost surely, for every
`ρ ∈ D ∩ int(J)`, every pair of vertices `x, y`, and on each accumulated side, the Busemann values `B_{G_q}(x, y) = C.B q ω x y`
converge along the approach (`r(q) ↓ r(ρ)` on `D_acc^+`, `r(q) ↑ r(ρ)` on `D_acc^-`), and so do `C.B (-q) ω x y`. Uses:
`AhlbergHoffman.A2.PartA.sum_abs_busemann_sub_le` (the cyclic variation `Σ |B_{g_{i+1}} - B_{g_i}|(x, y) ≤ 4 T(x, y)`),
`cutOrder_chain` (the families are cyclically ordered), `chartR_strictMonoOn`, `accumulation_sets`, `AhlbergHoffman.A2.PartA.busemann_tendsto_of_ordered`. Proof: along an
`r`-increasing enumeration of finitely many net points of `Q ∩ J` the canonical rays are cyclically ordered (`cutOrder_chain`), so the
total variation of `q ↦ C.B q ω x y` over `Q ∩ J` is at most `4 T(x, y)` (the sum over a cyclically ordered finite list);
a real function of bounded variation along the `r`-order has one-sided limits at every accumulated point; the same for
`q ↦ C.B (-q) ω x y` on the chain of `-J`. -/
theorem ae_tendsto_canonicalCocycles_oneSided (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x y : Vertex,
      (ρ ∈ accRight μ (slopeSet P) Q J →
        (∃ b : ℝ, Tendsto (fun q => C.B q ω x y) (rightFilter μ Q J ρ) (𝓝 b)) ∧
          ∃ b : ℝ, Tendsto (fun q => C.B (-q) ω x y) (rightFilter μ Q J ρ) (𝓝 b)) ∧
      (ρ ∈ accLeft μ (slopeSet P) Q J →
        (∃ b : ℝ, Tendsto (fun q => C.B q ω x y) (leftFilter μ Q J ρ) (𝓝 b)) ∧
          ∃ b : ℝ, Tendsto (fun q => C.B (-q) ω x y) (leftFilter μ Q J ρ) (𝓝 b)) := by
  exact Wired.F216 P hP hμ hQ hC hJ

/-- **Existence of the one-sided objects.** Under the chart hypotheses and the canonical data there is
`O : OneSided` with `IsOneSided P μ Q J C O`: almost surely, for every `ρ ∈ D ∩ int(J)` and all `x, y`, the `+` objects are the
limits along `q ∈ Q ∩ J`, `r(q) ↓ r(ρ)`, when `ρ ∈ D_acc^+` and the canonical objects `G_ρ, B_ρ, G_{-ρ}, B_{-ρ}` otherwise,
and the `-` objects likewise with `r(q) ↑ r(ρ)` and `D_acc^-`. Uses: `ae_tendsto_canonicalRays_oneSided`, `ae_tendsto_canonicalCocycles_oneSided`. Proof: define `O` by the limit
(`limUnder` along the filter, chosen with `Classical.choice`) on the accumulated sides and by the canonical objects elsewhere,
at every `(ρ, ω, x, y)`; on the full event of `ae_tendsto_canonicalRays_oneSided`, `ae_tendsto_canonicalCocycles_oneSided` the limits exist, so the specification holds (it asks no
measurability: that is `measurable_oneSided_joint`). -/
theorem exists_isOneSided (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) :
    ∃ O : OneSided, IsOneSided P μ Q J C O := by
  exact Wired.F217 P hP hμ hQ hC hJ

/-- **The one-sided objects at the bad slopes.** Almost surely, for every
`r ∈ D_bad ∩ int(J)` and all `x, y`, `G_{r+}(x) = G_{r-}(x) = G_r(x)` and `B_{r+}(x, y) = B_{r-}(x, y) = B_r(x, y)` (on accumulated
and isolated sides), and likewise for the opposite families `G_{(-r)±}(x) = G_{-r}(x)`, `B_{(-r)±}(x, y) = B_{-r}(x, y)` (`D_bad`
is `D₄`-invariant, so `-r ∈ D_bad`; `oneSided_neg_eq_min_max_labelRays` needs the second half). Uses:
`AhlbergHoffman.A2.canonicalFamily_monotone_limit` (for fixed `r ∈ D`, almost surely `B_g(x, y) = B_r(x, y)` for all rays `g` with slope
sufficiently close to `r`), `countable_badSlopes` (`D_bad` is
countable), fixed-slope uniqueness (`AhlbergHoffman.A2.fixed_slope_uniqueness`), `accumulation_sets`, `ae_tendsto_canonicalRays_oneSided`, `ae_tendsto_canonicalCocycles_oneSided`, `hO`. Proof: on an isolated side
the equalities are the convention (`hO`). On an accumulated side, for each of the countably many `r ∈ D_bad ∩ int(J)`
(`countable_badSlopes`) take a monotone `s : ℕ → Slope` in `Q ∩ J` tending to `r` from that side; `canonicalFamily_monotone_limit`, applied
with `IsCanonicalFamily P (C.G (s n)) (s n)` and `IsCanonicalFamily P (C.G r) r` from `IsCanon`, gives almost surely
`C.G (s n) ω x → C.G r ω x` and eventual equality of the Busemann values, which are those of `C.B` by `IsCanon` and the
uniqueness of `IsBusemann` limits; compare with the side limits of `ae_tendsto_canonicalRays_oneSided` and `ae_tendsto_canonicalCocycles_oneSided`. In words: on an accumulated side the net slopes `q` near `r` have `B_{G_q} = B_r` at every
fixed pair (by `canonicalFamily_monotone_limit` for the countably many `r ∈ D_bad` and all `(x, y)`), so `G_q(x)` follows `B_r`-tight
edges on longer and longer prefixes, the limit `G_{r±}(x)` is a `B_r`-tight geodesic ray from `x` whose slope is `r`
(it is `G_r(x)` by fixed-slope uniqueness), and the limits of `B_{G_q}` are `B_r`; the same at `-r`. -/
theorem oneSided_eq_canonical_of_mem_badSlopes (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {O : OneSided} (hO : IsOneSided P μ Q J C O) :
    ∀ᵐ ω ∂P, ∀ r ∈ badSlopes μ (slopeSet P) Q ∩ J.int μ, ∀ x y : Vertex,
      O.Gp r ω x = C.G r ω x ∧ O.Gm r ω x = C.G r ω x ∧
      O.Bp r ω x y = C.B r ω x y ∧ O.Bm r ω x y = C.B r ω x y ∧
      O.Gnp r ω x = C.G (-r) ω x ∧ O.Gnm r ω x = C.G (-r) ω x ∧
      O.Bnp r ω x y = C.B (-r) ω x y ∧ O.Bnm r ω x y = C.B (-r) ω x y := by
  exact Wired.F218 P hP hμ hQ hC hJ hO

/-- **Calibration.** Almost surely, for every `ρ ∈ D ∩ int(J)`, each of the
four families `G_{ρ+}`, `G_{ρ-}`, `G_{(-ρ)+}`, `G_{(-ρ)-}` with its cocycle `B_{ρ+}`, `B_{ρ-}`, `B_{(-ρ)+}`, `B_{(-ρ)-}` is a
compatible out-degree-`1` geodesic graph calibrated by a dominated additive cocycle: the cocycle is additive and dominated
by `T`, every `G(x)` is a geodesic ray from `x`, every edge of `G(x)` is tight for the cocycle (`TightFor`), and the rays follow the
arrows (`G(G(x)_k) = G(x)[k, ∞)`, the compatibility). (The opposite families are treated by the same argument as
`G_{ρ±}`.) Uses: `ae_tendsto_canonicalRays_oneSided`, `ae_tendsto_canonicalCocycles_oneSided`, `accumulation_sets`, `oneSided_eq_canonical_of_mem_badSlopes`, the canonical families (the canonical `G_q`, `B_q` are
calibrated and compatible), `AhlbergHoffman.A2.PartA.isRecovering_of_tendsto`, `AhlbergHoffman.A2.PartA.firstTightGraph_geodesic`. Proof: on an
isolated side this is the property of the canonical family (`hO`); on an accumulated side additivity and the
bound `|B(x, y)| ≤ T(x, y)` pass to the pointwise limits of `B_{G_q}`; a prefix limit of `B_q`-tight edges is `B`-tight
(the edge `(G(x)_k, G(x)_{k+1})` is that of `G_q(x)` for `q` close, and `B_q → B` at that pair), tight edges of a dominated
additive cocycle form a geodesic ray (`TightFor` yields the ray property), and compatibility is the agreement of the prefix
limits of `G_q(G_q(x)_k)` and the tail of `G_q(x)` (compatibility of the canonical families). -/
theorem oneSided_isCalibratedGraph (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ,
      ∀ GB ∈ ({(O.Gp ρ ω, O.Bp ρ ω), (O.Gm ρ ω, O.Bm ρ ω), (O.Gnp ρ ω, O.Bnp ρ ω),
          (O.Gnm ρ ω, O.Bnm ρ ω)} : Set ((Vertex → Ray) × (Vertex → Vertex → ℝ))),
        IsCocycle GB.2 ∧ IsDominated ω GB.2 ∧ (∀ x, GB.1 x ∈ rays ω x) ∧
          (∀ x, TightFor ω GB.2 (GB.1 x)) ∧ ∀ x k n, GB.1 (GB.1 x k) n = GB.1 x (k + n) := by
  exact Wired.F219 P hP hμ hQ hC hJ hO

/-- **The min/max characterization.** Almost surely, for every `ρ ∈ D ∩ int(J)` and
every root `x`, with `𝓘_ρ(x) = {g ∈ Tree_x(ω) : ρ(g) = ρ}` (`labelRays ω x ρ`): `G_{ρ+}(x)` is the `⪯`-minimum of `𝓘_ρ(x)`
(`G_{ρ+}(x) ∈ 𝓘_ρ(x)` and `G_{ρ+}(x) ⪯ g` for all `g ∈ 𝓘_ρ(x)`) and `G_{ρ-}(x)` is its `⪯`-maximum. Uses: `cutLE_iff_label_mem_closedBin`
(`G_β(x) ⪯ g ⪯ G_α(x) ⟺ ρ(g) ∈ [α, β]_J`), `oneSided_eq_canonical_of_mem_badSlopes` (`I_r(x) = {G_r(x)}` on `D_bad`), `oneSided_isCalibratedGraph`, `accumulation_sets`, `ae_tendsto_canonicalRays_oneSided`,
`AhlbergHoffman.A2.fixed_slope_uniqueness`, `all_rays_busemann_linear`, `I_{p_ρ} = {ρ}` on `D_sm` (`exists_diffPoint_of_mem_smoothSlopes`).
Proof: for `ρ ∈ D_sm`, a ray `g ∈ 𝓘_ρ(x)` satisfies `G_{q₂}(x) ⪯ g ⪯ G_{q₁}(x)` for all `q₁ < ρ < q₂` in `Q`
(`cutLE_iff_label_mem_closedBin`), so `G_{ρ+}(x) ⪯ g ⪯ G_{ρ-}(x)` in the closed order (the limits of monotone families); the limit rays `G_{ρ±}(x)` belong to `𝓘_ρ(x)`
because they are calibrated by `B_{ρ±}` (`oneSided_isCalibratedGraph`) and `B_{ρ±}(0, z) = ρ(z) + o(|z|)` (limit of the uniform linearity with `I_{p_ρ} = {ρ}`
forcing the slope of a calibrated ray to be `ρ`); for `ρ ∈ D_bad`, `𝓘_ρ(x) = {G_ρ(x)}` by fixed-slope uniqueness and `G_{ρ±}(x) = G_ρ(x)` by `oneSided_eq_canonical_of_mem_badSlopes`. -/
theorem oneSided_eq_min_max_labelRays (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x : Vertex,
      (O.Gp ρ ω x ∈ labelRays ω x ρ ∧ ∀ g ∈ labelRays ω x ρ, cutLE C J ω x (O.Gp ρ ω x) g) ∧
      (O.Gm ρ ω x ∈ labelRays ω x ρ ∧ ∀ g ∈ labelRays ω x ρ, cutLE C J ω x g (O.Gm ρ ω x)) := by
  exact Wired.F220 P hP hμ hQ hC hJ hO

/-- **The min/max characterization of the negative families.**
Almost surely, for every `ρ ∈ D ∩ int(J)` and every root `x`, `G_{(-ρ)+}(x)` is the `⪯`-minimum and `G_{(-ρ)-}(x)` the
`⪯`-maximum of `𝓘_{-ρ}(x) = {g ∈ Tree_x(ω) : ρ(g) = -ρ}` (`labelRays ω x (-ρ)`). Uses: `cutLE_iff_neg_label_mem_closedBin` (the order characterization
on `-J`), `oneSided_eq_canonical_of_mem_badSlopes` (its second half: `I_{-r}(x) = {G_{-r}(x)}` for `r ∈ D_bad`, since `-r ∈ D_bad`), `oneSided_isCalibratedGraph` (for the opposite
families), `accumulation_sets`, `ae_tendsto_canonicalRays_oneSided`, `ae_tendsto_canonicalCocycles_oneSided`, fixed-slope uniqueness. Proof: as `oneSided_eq_min_max_labelRays`, with the chain of `-J` and the limits of `G_{-q}(x)` and `B_{G_{-q}}`; for
`ρ ∈ D_sm`, `-ρ` is a smooth slope (`D_sm` is `D₄`-invariant) so `I_{p_{-ρ}} = {-ρ}`, and for `ρ ∈ D_bad` the set is `{G_{-ρ}(x)}`. -/
theorem oneSided_neg_eq_min_max_labelRays (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x : Vertex,
      (O.Gnp ρ ω x ∈ labelRays ω x (-ρ) ∧ ∀ g ∈ labelRays ω x (-ρ), cutLE C J ω x (O.Gnp ρ ω x) g) ∧
      (O.Gnm ρ ω x ∈ labelRays ω x (-ρ) ∧ ∀ g ∈ labelRays ω x (-ρ), cutLE C J ω x g (O.Gnm ρ ω x)) := by
  exact Wired.F221 P hP hμ hQ hC hJ hO

/-- **Joint Borel measurability.** There is a Borel event `Ω₁` of full
measure (`E`) such that, for all `x, y`, the maps `(ω, ρ) ↦ G_{ρ±}(x; ω)`, `B^ω_{ρ±}(x, y)`, `G_{(-ρ)±}(x; ω)`, `B^ω_{(-ρ)±}(x, y)` are
jointly measurable on `Ω₁ × (D ∩ int(J))` (Borel σ-algebra of the functionals; rays carry the product σ-algebra over the
discrete lattice). Uses: `measurableSet_accLeft_accRight` (`D_acc^±` Borel), `accumulation_sets` (`(D ∩ int J) \ D_acc^± ⊆ Q`, countable), `ae_tendsto_canonicalRays_oneSided`, `ae_tendsto_canonicalCocycles_oneSided`,
`oneSided_eq_canonical_of_mem_badSlopes`, `hQ`, measurability of the canonical families (`IsCanon`: `Measurable (C.G r)`, and `C.B r` is the a.s. limit of
measurable functions `T(x, G_r(0)_k) - T(y, G_r(0)_k)`), the measurability of the cut order. Proof: on `D_acc^±` the one-sided object is the
pointwise limit, as `m → ∞`, of `(ω, ρ) ↦ G_{q_m(ρ)}(x; ω)` where `q_m(ρ)` is the first net point (in a fixed enumeration of
`Q ∩ J`) with `r(ρ) < r(q) < r(ρ) + 1/m` (resp. `r(ρ) - 1/m < r(q) < r(ρ)`), a measurable selection since each `{ρ | q_m(ρ) = q}` is
Borel; on the non-accumulated part (a subset of the countable `Q`) the object is `ω ↦ G_ρ(x; ω)` on each of countably many Borel
pieces; `Ω₁` is a Borel full subevent of the a.s. event on which `hO`, the convergence, and `IsCanon` hold. -/
theorem measurable_oneSided_joint (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) :
    ∃ E : Set Config, MeasurableSet E ∧ P Eᶜ = 0 ∧ ∀ x y : Vertex,
      Measurable (fun p : ↥E × ↥(slopeSet P ∩ J.int μ) => O.Gp (p.2 : Slope) (p.1 : Config) x) ∧
      Measurable (fun p : ↥E × ↥(slopeSet P ∩ J.int μ) => O.Gm (p.2 : Slope) (p.1 : Config) x) ∧
      Measurable (fun p : ↥E × ↥(slopeSet P ∩ J.int μ) => O.Bp (p.2 : Slope) (p.1 : Config) x y) ∧
      Measurable (fun p : ↥E × ↥(slopeSet P ∩ J.int μ) => O.Bm (p.2 : Slope) (p.1 : Config) x y) ∧
      Measurable (fun p : ↥E × ↥(slopeSet P ∩ J.int μ) => O.Gnp (p.2 : Slope) (p.1 : Config) x) ∧
      Measurable (fun p : ↥E × ↥(slopeSet P ∩ J.int μ) => O.Gnm (p.2 : Slope) (p.1 : Config) x) ∧
      Measurable (fun p : ↥E × ↥(slopeSet P ∩ J.int μ) => O.Bnp (p.2 : Slope) (p.1 : Config) x y) ∧
      Measurable (fun p : ↥E × ↥(slopeSet P ∩ J.int μ) => O.Bnm (p.2 : Slope) (p.1 : Config) x y) := by
  exact Wired.F222 P hP hμ hQ hC hJ hO

end AhlbergHoffman.A2.PartF
