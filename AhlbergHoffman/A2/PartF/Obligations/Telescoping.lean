/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
import AhlbergHoffman.A2.PartF.Wired

/-!
# The horizontal telescoping bound

For a rational bin `I = (α, β)_J`, the crossing excess satisfies the telescoping bound `E[X_I(0)] ≤ ℓ(r(β) - r(α))`.

Setting: `H₀ ≥ 1`, `ℓ = ell H₀`, `Λ = horizLattice H₀`, a rational bin `I = (α, β)_J` and a `θ_{ℓe₁}`-covariant Borel
event family `B_I(x)`, `x ∈ Λ` (`IsBinEventFamily`, a hypothesis family: its existence for the family `B_I` of the
multiplicity bound is `exists_isBinEventFamily_coneHeight`). The first return `y_I(x)` is the relation `IsFirstReturn` and the crossing excess
`X_I(x)` the relation `IsCrossingExcess` (no value is chosen where the first return fails to exist: it exists
almost surely, `ae_exists_isFirstReturn`). Almost-sure events (`Ω₁`, the events of the canonical data) read `∀ᵐ ω ∂P, …`.
The expectation `E[X_I(0)]` is stated for a Borel representative `X₀` of `X_I(0)` (`exists_measurable_isCrossingExcess`,
`condExp_min_crossingExcess_le`, `integral_crossingExcess_le`): `X_I(0)` is a
function of `ω` only almost surely (it uses the Busemann cocycles `C.B`, determined almost surely).
`isRightOf_firstReturn_and_eventually_isLeftOf_tails` states the planar side criterion of the two hitting steps (the side
of the remote tail of `G_α(y)` and `G_{-β}(y)` relative to the bigeodesic `q`), which `exists_mem_G_alpha_inter_forwardRay`
and `exists_mem_G_neg_beta_inter_backwardRay` use with lattice Jordan separation.
Standing data throughout: the shape norm, the slope net, the canonical data and the chart.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-- **The side criterion**: `y` is to the right of `q`, the tails of `G_α(y)` and `G_{-β}(y)` to its left. Almost surely,
for every `x ∈ Λ` with `ω ∈ B_I(x)`, every first return `y = y_I(x)` and every `q ∈ Qbi_{x,I}(ω)` (`q` is a line of the
square lattice): `y` lies strictly to the right of `q` (a walk off `q` joins `y` to a right neighbour of `q`), and
the vertices of `G_α(y)` and of `G_{-β}(y)` lie strictly to the left of `q` from some index on (the remote tails).
Uses: `ae_ray_mem_Qplus_of_label_mem_arc`, `ae_ray_mem_Qminus_of_neg_label_mem_arc`
(`q⁺ ⊆ Q⁺(x, H₀)`, `q⁻ ⊆ Q⁻(x, H₀)`), `ae_bigeodesic_smooth_reduction` (`ρ(q^±) ∈ D_sm`, `Dir(q^±) = {±u_{ρ(q⁺)}}`),
`exists_diffPoint_of_mem_smoothSlopes` (`S_ρ = {u_ρ}`, `I_{p_ρ} = {ρ}`: the contact set `S_α` of `α` with `r(α) < r(ρ(q⁺))` is strictly
counterclockwise of `u_{ρ(q⁺)}`, and `-S_β` strictly clockwise of `-u_{ρ(q⁺)}`: contact directions move counterclockwise as
`r` decreases along `J`), `chartR_strictMonoOn`, `chartR_homeomorph`, the lines-of-rays side API: `AhlbergHoffman.Glue.isRay_planar`,
`AhlbergHoffman.Glue.treeLike_of_mem_rays` (with `hP.noTies`), `AhlbergHoffman.A2.ae_isMetricConfig`,
`AhlbergHoffman.A2.PartB.Late.endsCCW_iff_isRightOf_of_disjoint`,
`AhlbergHoffman.A2.PartB.Late.endsCCW_iff_eventually_isRightOf_of_eventually_disjoint`,
`AhlbergHoffman.A2.PartA.endsCCW_of_eventually_argCCW`, `AhlbergHoffman.A2.PartC.OuterConeArcs.lineOfRays_swap`,
`AhlbergHoffman.Planar.isRightOf_neg_iff`. (The slope-cone lemmas `Planar.exists_isRightOf_of_slopeCone`,
`Planar.eventually_isRightOf_iff`, `Planar.columnFinite_of_tendsto` and `Planar.not_isLeftOf_and_isRightOf` do not apply:
they are for lines whose two ends go to `+∞` in the first coordinate, or need `ColumnFinite q`, which fails for `u = e₂`.)
Proof: write `q = lineOfRays q⁻ q⁺` with `q⁻ n = q (-n)`, `q⁺ n = q n`; `splitIndex q⁻ q⁺ = 0`
because `q` is injective, and both halves are tree-like rays (`Glue.isRay_planar`, `Glue.treeLike_of_mem_rays`, on the
metric event `ae_isMetricConfig`). The two ends have directions `±u`, `u = u_{ρ(q⁺)}` in the cone `{d₂ > 2 s_J |d₁|}`
(by (C1) and `Dir(q^±) = {±u}`). `y ∉ Q^+(x, H₀) ∪ Q^-(x, H₀) ⊇ q` (`y₂ = x₂` and `s_J (y₁ - x₁) - H₀ ≥ s_J ℓ - H₀ ≥
H₀ + 10 > 0` by `ℓ = ⌈(2H₀ + 10)/s_J⌉ + 2`, `y ∈ Λ`, `y₁ - x₁ ≥ ℓ` from `IsFirstReturn`). `y` is right of `q`: apply
`endsCCW_iff_isRightOf_of_disjoint` with `a = q⁻`, `b = q⁺` and the horizontal ray `g k = y + (k, 0)`, which avoids
`Q⁺(x, H₀) ∪ Q⁻(x, H₀) ⊇ range q` (`s_J (y₁ + k - x₁) > H₀`); `EndsCCW q⁻ g q⁺` follows from the directions
`(-u, e₁, u)` (`endsCCW_of_eventually_argCCW`). The tails: apply `endsCCW_iff_eventually_isRightOf_of_eventually_disjoint`
with `a = q⁺`, `b = q⁻` and `g = C.G α ω y`, resp. `C.G (-β) ω y`; these rays eventually avoid `q` (the directions
differ and geodesics are unique), and `EndsCCW q⁺ g q⁻` follows from the directions `(u, S_α, -u)`, resp.
`(u, -S_β, -u)`: the contact set `S_α` of `α` (`r(α) < r(ρ(q⁺))`) is strictly counterclockwise of `u` and `-S_β`
strictly clockwise of `-u`, since contact directions move counterclockwise as `r` decreases along `J`; then
`lineOfRays_swap` and `isRightOf_neg_iff` turn the right side of `lineOfRays q⁺ q⁻` into the left side of `q`. -/
theorem isRightOf_firstReturn_and_eventually_isLeftOf_tails (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {α β : Slope} (hαβ : IsRationalBin μ Q J α β) {H₀ : ℝ} (hH₀ : 1 ≤ H₀) {B : Vertex → Set Config}
    (hB : IsBinEventFamily C J H₀ (J.openBin μ α β) B) :
    ∀ᵐ ω ∂P, ∀ x ∈ horizLattice H₀, ω ∈ B x → ∀ y : Vertex, IsFirstReturn H₀ B x ω y →
      ∀ q ∈ Qbi₀ ω x (J.openBin μ α β),
        Planar.IsRightOf q y ∧ (∀ᶠ n in Filter.atTop, Planar.IsLeftOf q (C.G α ω y n)) ∧
          ∀ᶠ n in Filter.atTop, Planar.IsLeftOf q (C.G (-β) ω y n) := by
  exact Wired.F309 P hP hμ hQ hC hJ hαβ hH₀ hB

/-- **Recurrence**: `y_I(x)` is finite almost surely on `B_I(x)`. For every
`θ_{ℓe₁}`-covariant Borel family `B_I(x)`, `x ∈ Λ`, almost surely, for every `x ∈ Λ` and every `ω ∈ B_I(x)`, the
first return `y_I(x) = min {y ∈ Λ ∩ (x, ∞)e₁ : ω ∈ B_I(y)}` exists (`IsFirstReturn`), and then `y₁ - x₁ ≥ ℓ`.
Uses: `MeasureTheory.MeasurePreserving.conservative` /
`MeasureTheory.Conservative.ae_mem_imp_frequently_image_mem` (Poincaré recurrence), `hP.ergodic.1` (`P` is
`θ_z`-invariant for every `z`). Proof: `T := θ_{ℓe₁}` preserves the probability measure `P` (`IsTranslationInvariant`),
so it is conservative and for a.e. `ω' ∈ B_I(0)` the orbit visits `B_I(0)` infinitely often. For `x = (ℓk, 0)`,
`ω ∈ B_I(x)` iff `θ_x ω ∈ B_I(0)` (covariance), and for `y = (ℓ(k + m), 0)`, `ω ∈ B_I(y)` iff
`T^m (θ_x ω) ∈ B_I(0)` (as `θ_a ∘ θ_b = θ_{a + b}`); apply recurrence to `θ_x ω` for the countably many `x ∈ Λ`
(measure preservation of `θ_x`) and take the least `m ≥ 1` of the infinite set of visits, which exists because
`ℕ` is well ordered. `y₁ - x₁ = ℓ(k' - k) ≥ ℓ` as `x₁ < y₁` in `Λ`. -/
theorem ae_exists_isFirstReturn (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {C : Canon} {J : Chart} {I : Set Slope} {H₀ : ℝ} (hH₀ : 1 ≤ H₀) {B : Vertex → Set Config}
    (hB : IsBinEventFamily C J H₀ I B) :
    ∀ᵐ ω ∂P, ∀ x ∈ horizLattice H₀, ω ∈ B x →
      ∃ y : Vertex, IsFirstReturn H₀ B x ω y ∧ ((ell H₀ : ℕ) : ℤ) ≤ y.1 - x.1 := by
  exact Wired.F310 P hP hH₀ hB

/-- **`G_α(y_I(x))` meets `q⁺` outside `K₁(x)`.** Almost surely,
for every `x ∈ Λ` with `ω ∈ B_I(x)`, every first return `y = y_I(x)` and every `q ∈ Qbi_{x,I}(ω)`, there is a vertex
`w⁺` on the ray `G_α(y)` and on `q⁺` with `w⁺ ∉ K₁(x)`. Uses: `isRightOf_firstReturn_and_eventually_isLeftOf_tails` (`y` right of `q`, the tails of
`G_α(y)` left of `q`), `ae_exists_isFirstReturn` (`y ∈ Λ`, `y₁ - x₁ ≥ ℓ`, `ω ∈ B_I(y)`), `ae_ray_mem_Qplus_of_label_mem_arc` and
`ae_ray_mem_Qminus_of_neg_label_mem_arc` (`q⁺ ⊆ Q⁺(x, H₀)`, `q⁻ ⊆ Q⁻(x, H₀)` for `ρ(q⁺) ∈ J`, `G_α(y) ⊆ Q⁺(y, H₀)` as
`H_J(y) ≤ H₀`), `coneSeparation` (`Q⁺(y, H₀) ∩ Q⁻(x, H₀) = ∅` and `(Q⁺(y, H₀) ∪ Q⁻(y, H₀)) ∩ K₁(x) = ∅`
for `y₂ = x₂`, `y₁ - x₁ ≥ ℓ`), `ae_bigeodesic_smooth_reduction` (`ρ(q^±) ∈ D_sm`, `ρ(q⁻) = -ρ(q⁺)`, `Dir(q^±) = {±u_{ρ(q⁺)}}`),
`exists_diffPoint_of_mem_smoothSlopes` (`S_ρ = {u_ρ}`, `I_{p_ρ} = {ρ}` on `D_sm`), `chartR_strictMonoOn`, `chartR_homeomorph`, `AhlbergHoffman.A2.PartC.not_isLeftOf_and_isRightOf_lineOfRays` and `AhlbergHoffman.Planar.IsRightOf.of_walk` (a ray
from `y` that avoids `q` keeps the side of `y`). Proof: `y ∉ Q^±(x, H₀)`
with `y₂ = x₂`, `y₁ > x₁` lies strictly to the right of the bi-infinite simple curve `q`; `G_α(y) ⊆ Q⁺(y, H₀)` misses
`Q⁻(x, H₀) ∪ K₁(x) ⊇ q⁻ ∪ K₁(x)`; as `ρ(q⁺) ∈ D_sm` with `r(α) < r(ρ(q⁺))` the contact set `S_α ⊇ Dir(G_α(y))` is
strictly counterclockwise (to the left) of `u_{ρ(q⁺)}` (convexity of the ball: contact directions move
counterclockwise as `r` decreases), so the remote tail of `G_α(y)` is on the left of `q`; a path from the right
to the left of `q` meets `q` (lattice Jordan separation), and the meeting vertex lies in `q⁺` (it avoids `q⁻`) and
outside `K₁(x)`. The side of the remote tail is read from its asymptotic direction by the criterion
`isRightOf_firstReturn_and_eventually_isLeftOf_tails` (the lines-of-rays side lemmas). -/
theorem exists_mem_G_alpha_inter_forwardRay (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {α β : Slope} (hαβ : IsRationalBin μ Q J α β) {H₀ : ℝ} (hH₀ : 1 ≤ H₀) {B : Vertex → Set Config}
    (hB : IsBinEventFamily C J H₀ (J.openBin μ α β) B) :
    ∀ᵐ ω ∂P, ∀ x ∈ horizLattice H₀, ω ∈ B x → ∀ y : Vertex, IsFirstReturn H₀ B x ω y →
      ∀ q ∈ Qbi₀ ω x (J.openBin μ α β),
        ∃ w : Vertex, w ∈ range (C.G α ω y) ∧ w ∈ range (fun n : ℕ => q n) ∧ w ∉ boxK 1 x := by
  exact Wired.F311 P hP hμ hQ hC hJ hαβ hH₀ hB

/-- **`G_{-β}(y_I(x))` meets `q⁻` outside `K₁(x)`.** Almost
surely, for every `x ∈ Λ` with `ω ∈ B_I(x)`, every first return `y = y_I(x)` and every `q ∈ Qbi_{x,I}(ω)`, there is a
vertex `w⁻` on the ray `G_{-β}(y)` and on `q⁻ = (q_{-n})_{n ≥ 0}` with `w⁻ ∉ K₁(x)`. Uses: `ae_exists_isFirstReturn`, `exists_mem_G_alpha_inter_forwardRay` (the
argument is its re-run for `-J`, not a symmetry of `P`), `ae_ray_mem_Qminus_of_neg_label_mem_arc` (`G_{-β}(y) ⊆ Q⁻(y, H₀)`),
`coneSeparation`, `ae_bigeodesic_smooth_reduction`, `exists_diffPoint_of_mem_smoothSlopes`, the planar side lemmas of `exists_mem_G_alpha_inter_forwardRay`. Proof: as `exists_mem_G_alpha_inter_forwardRay`
with the roles of the cones exchanged: `G_{-β}(y) ⊆ Q⁻(y, H₀)` misses `Q⁺(x, H₀) ∪ K₁(x) ⊇ q⁺ ∪ K₁(x)`; as
`ρ(q⁻) = -ρ(q⁺) ∈ D_sm` and `r(α) < r(ρ(q⁺)) < r(β)`, the contact set `-S_β ⊇ Dir(G_{-β}(y))` is strictly clockwise (to
the left, seen along `q⁻` read backwards) of `-u_{ρ(q⁺)}`, so `G_{-β}(y)` crosses from the right of `q` to its left and
meets `q⁻` outside `K₁(x)`. -/
theorem exists_mem_G_neg_beta_inter_backwardRay (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {α β : Slope} (hαβ : IsRationalBin μ Q J α β) {H₀ : ℝ} (hH₀ : 1 ≤ H₀) {B : Vertex → Set Config}
    (hB : IsBinEventFamily C J H₀ (J.openBin μ α β) B) :
    ∀ᵐ ω ∂P, ∀ x ∈ horizLattice H₀, ω ∈ B x → ∀ y : Vertex, IsFirstReturn H₀ B x ω y →
      ∀ q ∈ Qbi₀ ω x (J.openBin μ α β),
        ∃ w : Vertex, w ∈ range (C.G (-β) ω y) ∧ w ∈ range (fun n : ℕ => q (-(n : ℤ))) ∧ w ∉ boxK 1 x := by
  exact Wired.F312 P hP hμ hQ hC hJ hαβ hH₀ hB

/-- **The pathwise crossing identity.** Let `α ∈ D` and
`-β ∈ D` (for a rational bin both hold: `α, β ∈ Q`, `Q` is `D₄`-closed). Almost surely, for all vertices `x, y`, every
bigeodesic `q` with `q₀ = x`, and all vertices `w⁺` on `G_α(y)` and on `q⁺`, `w⁻` on `G_{-β}(y)` and on `q⁻`:
`B_α(y, x) + B_{-β}(y, x) = Δ(y; w⁻, w⁺) + d_{B_α}(x, w⁺) + d_{B_{-β}}(x, w⁻)`, with `Δ ≥ 0` and both defects `≥ 0`.
Uses: `R418.exists_isBusemann` / `R418.isBusemann_calibration` (a Busemann function of a geodesic ray is tight
on the ray: `B(y, w) = T(y, w)` for `w` on the ray from `y`), `AhlbergHoffman.Shape.passageTime_symm`,
`AhlbergHoffman.Shape.passageTime_triangle`, `IsCanon` (`C.B r ω` is the Busemann function of `C.G r ω y` at every root,
almost surely). Proof: with `b = B_α`, `b' = B_{-β}` additive cocycles with `b(y, w⁺) = T(y, w⁺)`, `b'(y, w⁻) = T(y, w⁻)`:
`b(y, x) = b(y, w⁺) - b(x, w⁺) = T(y, w⁺) - T(x, w⁺) + d_b(x, w⁺)`, likewise for `b'`; since `x = q₀ ∈ q[w⁻, w⁺]` and
`q` is a geodesic, `T(x, w⁻) + T(x, w⁺) = T(w⁻, w⁺)`; adding gives the identity. `Δ ≥ 0` is the triangle inequality and
`d_b ≥ 0` is `|b| ≤ T` (domination of a Busemann cocycle). -/
theorem crossingSum_eq_triExcess_add_bDefect (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {C : Canon} (hC : IsCanon P C) {α β : Slope} (hα : α ∈ slopeSet P)
    (hβ : -β ∈ slopeSet P) :
    ∀ᵐ ω ∂P, ∀ (x y : Vertex) (q : ℤ → Vertex), q 0 = x → IsBigeodesic ω q →
      ∀ wp wm : Vertex, wp ∈ range (C.G α ω y) → wp ∈ range (fun n : ℕ => q n) →
        wm ∈ range (C.G (-β) ω y) → wm ∈ range (fun n : ℕ => q (-(n : ℤ))) →
        crossingSum C α β ω x y =
            triExcess ω y wm wp + bDefect ω (C.B α ω) x wp + bDefect ω (C.B (-β) ω) x wm ∧
          0 ≤ triExcess ω y wm wp ∧ 0 ≤ bDefect ω (C.B α ω) x wp ∧ 0 ≤ bDefect ω (C.B (-β) ω) x wm := by
  exact Wired.F313 P hP hC hα hβ

/-- **The crossing excess is nonnegative and given by the
identity.** Almost surely, for every `x ∈ Λ` and every value `v` with `IsCrossingExcess` (`v = X_I(x; ω)`): `v ≥ 0`, and
if `ω ∈ B_I(x)`, then for the first return `y = y_I(x)`, every `q ∈ Qbi_{x,I}(ω)` and all vertices `w⁺` on `G_α(y)` and
`q⁺`, `w⁻` on `G_{-β}(y)` and `q⁻`:
`v = Δ(y; w⁻, w⁺) + d_{B_α}(x, w⁺) + d_{B_{-β}}(x, w⁻)`. Uses: `ae_exists_isFirstReturn` (the first return exists, so
`IsCrossingExcess` has a value), `exists_mem_G_alpha_inter_forwardRay`, `exists_mem_G_neg_beta_inter_backwardRay` (the meeting vertices exist, so the identity is not vacuous), `crossingSum_eq_triExcess_add_bDefect`.
Proof: off `B_I(x)` the value is `0`. On `B_I(x)`, `Sbi(x; ω) ∩ I ≠ ∅` gives some `q ∈ Qbi_{x,I}(ω)` (a bigeodesic through
`x` whose forward slope is in `I`), `exists_mem_G_alpha_inter_forwardRay` and `exists_mem_G_neg_beta_inter_backwardRay` give `w^±`, and `crossingSum_eq_triExcess_add_bDefect` gives `v = B_α(y, x) + B_{-β}(y, x) = Δ + d + d ≥ 0`
for that and every other admissible `(q, w^±)`; the first return `y` is unique (its first coordinate is the minimum
and `Λ` has second coordinate `0`), so `v` is `crossingSum` at it. -/
theorem isCrossingExcess_nonneg_and_eq (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {α β : Slope} (hαβ : IsRationalBin μ Q J α β) {H₀ : ℝ} (hH₀ : 1 ≤ H₀) {B : Vertex → Set Config}
    (hB : IsBinEventFamily C J H₀ (J.openBin μ α β) B) :
    ∀ᵐ ω ∂P, ∀ x ∈ horizLattice H₀, ∀ v : ℝ, IsCrossingExcess H₀ C α β B x ω v →
      0 ≤ v ∧ (ω ∈ B x → ∀ y : Vertex, IsFirstReturn H₀ B x ω y →
        ∀ q ∈ Qbi₀ ω x (J.openBin μ α β), ∀ wp wm : Vertex,
          wp ∈ range (C.G α ω y) → wp ∈ range (fun n : ℕ => q n) →
          wm ∈ range (C.G (-β) ω y) → wm ∈ range (fun n : ℕ => q (-(n : ℤ))) →
          v = triExcess ω y wm wp + bDefect ω (C.B α ω) x wp + bDefect ω (C.B (-β) ω) x wm) := by
  exact Wired.F314 P hP hμ hQ hC hJ hαβ hH₀ hB

/-- **The crossing
excess has a Borel representative.** There is a Borel `X₀ : Config → ℝ` with `IsCrossingExcess` at `x = 0` and value
`X₀ ω` for almost every `ω`. Uses: `ae_exists_isFirstReturn`, `AssumptionA2` (measure preservation of `θ_z`), `IsCoalescingFamily`
(measurability of `C.G`), `IsCanon` (`C.B r ω` is a.s. the limit of `T(x, G_k) - T(y, G_k)`, Borel limits). Proof: put
`X₀ ω := 1_{B_I(0)}(ω) · (B_α(y_I(0), 0) + B_{-β}(y_I(0), 0))` for the (a.s. finite) first return `y_I(0)`: the event `{y_I(0) = (ℓm, 0)}`
is a countable Boolean combination of the Borel events `B_I(ℓk e₁) = θ_{ℓke₁}⁻¹ B_I(0)`, and `ω ↦ C.B r ω y 0` agrees almost
surely with a Borel function (a limit along the measurable rays `C.G r ω y` of the continuous passage-time
differences); modify on a null set. -/
theorem exists_measurable_isCrossingExcess (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {α β : Slope} (hαβ : IsRationalBin μ Q J α β) {H₀ : ℝ} (hH₀ : 1 ≤ H₀) {B : Vertex → Set Config}
    (hB : IsBinEventFamily C J H₀ (J.openBin μ α β) B) :
    ∃ X₀ : Config → ℝ, Measurable X₀ ∧ ∀ᵐ ω ∂P, IsCrossingExcess H₀ C α β B 0 ω (X₀ ω) := by
  exact Wired.F315 P hP hμ hQ hC hJ hαβ hH₀ hB

/-- **Covariance of the crossing excess.**
Almost surely, for every `x ∈ Λ` and every real `v`: `X_I(0)(θ_x ω) = v` iff `X_I(x)(ω) = v`
(`IsCrossingExcess H₀ C α β B 0 (θ_x ω) v ↔ IsCrossingExcess H₀ C α β B x ω v`). Uses: `AssumptionA2`
(`θ_z` invariance), `IsCanon` and `IsCoalescingFamily` (a.s. covariance `C.G r (θ_z ω) x = C.G r ω (x + z) - z`, hence
`C.B r (θ_z ω) y 0 = C.B r ω (y + z) z` almost surely by uniqueness of Busemann limits), `AhlbergHoffman.A2.latticeShift`
(`θ_a θ_b = θ_{a + b}`, `T_{θ_z ω}(a, b) = T_ω(a + z, b + z)`). Proof: `ω ∈ B_I(x)` iff `θ_x ω ∈ B_I(0)` (covariance of the
family); `y'` is a first return from `0` for `θ_x ω` iff `y' + x` is one from `x` for `ω` (membership `θ_x ω ∈ B_I(y')` iff
`ω ∈ B_I(x + y')` by the covariance `B_I(z) = θ_z⁻¹ B_I(0)` and `θ_{y'} θ_x = θ_{x + y'}`; the order condition shifts by
`x₁`); and `crossingSum` at `(0, y')` for `θ_x ω` equals `crossingSum` at `(x, y' + x)` for `ω` by the covariance of the
cocycles. -/
theorem isCrossingExcess_latticeShift_iff (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {α β : Slope} (hαβ : IsRationalBin μ Q J α β) {H₀ : ℝ} (hH₀ : 1 ≤ H₀) {B : Vertex → Set Config}
    (hB : IsBinEventFamily C J H₀ (J.openBin μ α β) B) :
    ∀ᵐ ω ∂P, ∀ x ∈ horizLattice H₀, ∀ v : ℝ,
      IsCrossingExcess H₀ C α β B 0 (latticeShift x ω) v ↔ IsCrossingExcess H₀ C α β B x ω v := by
  exact Wired.F316 P hP hμ hQ hC hJ hαβ hH₀ hB

/-- **Pathwise telescoping.** Fix a Borel representative
`X₀` of `X_I(0)` (`exists_measurable_isCrossingExcess`). Almost surely, for every `M > 0` and `N ≥ 1`: if no `k < N` has `ω ∈ B_I(kℓe₁)`, the sum
`∑_{k<N} (X_I ∧ M)(θ_{kℓe₁} ω)` vanishes; and if `k₁ ≤ k₂ < N` are the least and the greatest index `k < N` with
`ω ∈ B_I(kℓe₁)`, then
`∑_{k<N} (X_I ∧ M)(θ_{kℓe₁} ω) ≤ M + B_α(k₂ℓe₁, k₁ℓe₁) + B_{-β}(k₂ℓe₁, k₁ℓe₁)`, the last sum being `crossingSum` at
`(k₁ℓe₁, k₂ℓe₁)`. Uses: `isCrossingExcess_latticeShift_iff` (so that `X₀ (θ_{kℓe₁} ω)` is `X_I(kℓe₁; ω)`), `ae_exists_isFirstReturn`, `isCrossingExcess_nonneg_and_eq` (the value of the
crossing excess at the returns), `IsCanon` (additivity `B(a, c) = B(a, b) + B(b, c)` of the Busemann cocycles of
`C.G α`, `C.G (-β)`, almost surely). Proof: for the returns `k₁ < … < k_r` in `[0, N - 1]`, `y_I(k_i ℓe₁) = k_{i+1} ℓe₁`
(the first return is the next index, no index of `B_I` lies strictly between), so `X_I(k_i ℓe₁) = (B_α + B_{-β})(k_{i+1}ℓe₁, k_iℓe₁)`
by the definition of the crossing excess and `min (X, M) ≤ X`; the sum over `i < r` telescopes by additivity to
`(B_α + B_{-β})(k_rℓe₁, k₁ℓe₁)`; the last term is `≤ M`; off the returns `X_I = 0`. -/
theorem sum_min_crossingExcess_le (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {α β : Slope} (hαβ : IsRationalBin μ Q J α β) {H₀ : ℝ} (hH₀ : 1 ≤ H₀) {B : Vertex → Set Config}
    (hB : IsBinEventFamily C J H₀ (J.openBin μ α β) B) {X₀ : Config → ℝ}
    (hX₀ : ∀ᵐ ω ∂P, IsCrossingExcess H₀ C α β B 0 ω (X₀ ω)) :
    ∀ᵐ ω ∂P, ∀ (M : ℝ) (N : ℕ), 0 < M →
      ((∀ k < N, ω ∉ B (((ell H₀ : ℤ) * k, 0) : Vertex)) →
        ∑ k ∈ Finset.range N, min (X₀ (latticeShift (((ell H₀ : ℤ) * k, 0) : Vertex) ω)) M = 0) ∧
      ∀ k₁ k₂ : ℕ, k₁ < N → k₂ < N → ω ∈ B (((ell H₀ : ℤ) * k₁, 0) : Vertex) →
        ω ∈ B (((ell H₀ : ℤ) * k₂, 0) : Vertex) →
        (∀ k < N, ω ∈ B (((ell H₀ : ℤ) * k, 0) : Vertex) → k₁ ≤ k ∧ k ≤ k₂) →
        ∑ k ∈ Finset.range N, min (X₀ (latticeShift (((ell H₀ : ℤ) * k, 0) : Vertex) ω)) M ≤
          M + crossingSum C α β ω (((ell H₀ : ℤ) * k₁, 0) : Vertex) (((ell H₀ : ℤ) * k₂, 0) : Vertex) := by
  exact Wired.F317 P hP hμ hQ hC hJ hαβ hH₀ hB hX₀

/-- **The linear growth of the horizontal
Busemann sums.** Almost surely, for every `ε > 0` there is `N₀` such that for all `N ≥ N₀` and all `k₁ ≤ k₂ < N`:
`|B_α(k₂ℓe₁, k₁ℓe₁) + B_{-β}(k₂ℓe₁, k₁ℓe₁) - ℓ (r(β) - r(α)) (k₂ - k₁)| ≤ ε N`, i.e.
`(r(β) - r(α))(k₂ - k₁)ℓ + o(N)` uniformly (hence `≤ ℓ(r(β) - r(α))N + o(N)` as `r(β) > r(α)`, `k₂ - k₁ ≤ N`).
Uses: `AhlbergHoffman.A2.IsCanonicalFamily` (`B_r(0, z) = r(z) + o(|z|)` uniformly in `z`, for
`r ∈ {α, -β}`), `chartR_strictMonoOn` (`r(β) > r(α)`), additivity of the Busemann cocycles. Proof: by additivity
`B_r(y, x) = B_r(0, x) - B_r(0, y)` and `B_r(0, z) = r(z) + e_r(z)` with `|e_r(z)| ≤ ε'|z| + C_ε'` (the error is `o(|z|)`
uniformly in `z` and finite on the finitely many remaining `z`); with `x = k₁ℓe₁`, `y = k₂ℓe₁`:
`α(x - y) + (-β)(x - y) = (k₂ - k₁)ℓ(β(e₁) - α(e₁))`, and the errors are `≤ 2ε'ℓN + 2C_ε'`, which is `≤ εN` for `N` large. -/
theorem crossingSum_sub_linear_le (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {α β : Slope} (hαβ : IsRationalBin μ Q J α β) {H₀ : ℝ} (hH₀ : 1 ≤ H₀) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ < N →
      |crossingSum C α β ω (((ell H₀ : ℤ) * k₁, 0) : Vertex) (((ell H₀ : ℤ) * k₂, 0) : Vertex) -
          (ell H₀ : ℝ) * (Chart.r β - Chart.r α) * ((k₂ : ℝ) - k₁)| ≤ ε * N := by
  exact Wired.F318 P hP hμ hQ hC hJ hαβ hH₀

/-- **The conditional expectation of the truncated
excess.** For a Borel representative `X₀` of `X_I(0)` (`exists_measurable_isCrossingExcess`) and `M > 0`, almost surely
`E[X_I(0) ∧ M | 𝓘_{θ_{ℓe₁}}] ≤ ℓ(r(β) - r(α))`, where `𝓘_{θ_{ℓe₁}}` is the `σ`-algebra of `θ_{ℓe₁}`-invariant Borel sets
(no ergodicity of the single map is used). Uses: `sum_min_crossingExcess_le`, `crossingSum_sub_linear_le`, `isCrossingExcess_latticeShift_iff`, `exists_measurable_isCrossingExcess`,
`AhlbergHoffman.ae_tendsto_birkhoffAverage_condExp` (Birkhoff's theorem without ergodicity: averages converge a.s.
to `E[f | invariants T]`), `hP.ergodic.1` (`θ_{ℓe₁}` preserves `P`). Proof: `X₀ ∧ M` is bounded and Borel; Birkhoff for
`T = θ_{ℓe₁}` gives `N⁻¹ ∑_{k<N} (X₀ ∧ M)(T^k ω) → E[X₀ ∧ M | 𝓘_T]` a.s., and `T^k = θ_{kℓe₁}`. By `sum_min_crossingExcess_le` and `crossingSum_sub_linear_le`,
`N⁻¹ ∑_{k<N} (X₀ ∧ M)(θ_{kℓe₁} ω) ≤ N⁻¹ M + ℓ(r(β) - r(α)) + ε` for large `N`, for every rational `ε > 0`; let `N → ∞`
then `ε ↓ 0`. -/
theorem condExp_min_crossingExcess_le (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {α β : Slope} (hαβ : IsRationalBin μ Q J α β) {H₀ : ℝ} (hH₀ : 1 ≤ H₀) {B : Vertex → Set Config}
    (hB : IsBinEventFamily C J H₀ (J.openBin μ α β) B) {X₀ : Config → ℝ} (hX₀m : Measurable X₀)
    (hX₀ : ∀ᵐ ω ∂P, IsCrossingExcess H₀ C α β B 0 ω (X₀ ω)) {M : ℝ} (hM : 0 < M) :
    P[fun ω => min (X₀ ω) M | MeasurableSpace.invariants (latticeShift (((ell H₀ : ℤ), 0) : Vertex))]
      ≤ᵐ[P] fun _ => (ell H₀ : ℝ) * (Chart.r β - Chart.r α) := by
  exact Wired.F319 P hP hμ hQ hC hJ hαβ hH₀ hB hX₀m hX₀ hM

/-- **The telescoping bound `E[X_I(0)] ≤ ℓ(r(β) - r(α))`.** For a Borel
representative `X₀` of `X_I(0)` (`exists_measurable_isCrossingExcess`): `X₀` is integrable and `∫ X₀ dP ≤ ℓ(r(β) - r(α))`. Uses: `condExp_min_crossingExcess_le`, `isCrossingExcess_nonneg_and_eq`
(`X₀ ≥ 0` almost surely, by `IsCrossingExcess` and the nonnegativity of the crossing excess), monotone convergence.
Proof: taking expectations in `condExp_min_crossingExcess_le` gives `E[X₀ ∧ M] ≤ ℓ(r(β) - r(α))` for every `M > 0` (tower property); `X₀ ≥ 0` a.s., so
`X₀ ∧ M ↑ X₀` as `M ↑ ∞` and monotone convergence (`MeasureTheory.lintegral_iSup` on `ENNReal.ofReal`) gives the bound
and integrability. -/
theorem integral_crossingExcess_le (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {α β : Slope} (hαβ : IsRationalBin μ Q J α β) {H₀ : ℝ} (hH₀ : 1 ≤ H₀) {B : Vertex → Set Config}
    (hB : IsBinEventFamily C J H₀ (J.openBin μ α β) B) {X₀ : Config → ℝ} (hX₀m : Measurable X₀)
    (hX₀ : ∀ᵐ ω ∂P, IsCrossingExcess H₀ C α β B 0 ω (X₀ ω)) :
    Integrable X₀ P ∧ ∫ ω, X₀ ω ∂P ≤ (ell H₀ : ℝ) * (Chart.r β - Chart.r α) := by
  exact Wired.F320 P hP hμ hQ hC hJ hαβ hH₀ hB hX₀m hX₀

/-- **The horizontal telescoping bound.** For `H₀ ≥ 1`, a rational bin
`I = (α, β)_J` and a `θ_{ℓe₁}`-covariant Borel family `B_I` inside `{H_J(x) ≤ H₀, Sbi(x) ∩ I ≠ ∅}`: (1) almost surely, for
every `x ∈ Λ` and `ω ∈ B_I(x)` the first return `y = y_I(x)` exists and for every `q ∈ Qbi_{x,I}(ω)` the ray `G_α(y)`
meets `q⁺` at a vertex `w⁺ ∉ K₁(x)` and `G_{-β}(y)` meets `q⁻` at a vertex `w⁻ ∉ K₁(x)`; (2)
almost surely the crossing excess is nonnegative and equals `Δ + d_{B_α}(x, w⁺) + d_{B_{-β}}(x, w⁻)` at all such
`(q, w^±)`; (3) it has a Borel representative `X₀` with `E[X_I(0)] ≤ ℓ(r(β) - r(α))`. Proof:
(1) is `ae_exists_isFirstReturn`, `exists_mem_G_alpha_inter_forwardRay`, `exists_mem_G_neg_beta_inter_backwardRay`; (2) is
`isCrossingExcess_nonneg_and_eq`; (3) is `exists_measurable_isCrossingExcess` and `integral_crossingExcess_le`. -/
theorem telescoping_bound (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {α β : Slope} (hαβ : IsRationalBin μ Q J α β) {H₀ : ℝ} (hH₀ : 1 ≤ H₀) {B : Vertex → Set Config}
    (hB : IsBinEventFamily C J H₀ (J.openBin μ α β) B) :
    (∀ᵐ ω ∂P, ∀ x ∈ horizLattice H₀, ω ∈ B x →
      ∃ y : Vertex, IsFirstReturn H₀ B x ω y ∧ ∀ q ∈ Qbi₀ ω x (J.openBin μ α β),
        (∃ wp : Vertex, wp ∈ range (C.G α ω y) ∧ wp ∈ range (fun n : ℕ => q n) ∧ wp ∉ boxK 1 x) ∧
        ∃ wm : Vertex, wm ∈ range (C.G (-β) ω y) ∧ wm ∈ range (fun n : ℕ => q (-(n : ℤ))) ∧
          wm ∉ boxK 1 x) ∧
    (∀ᵐ ω ∂P, ∀ x ∈ horizLattice H₀, ∀ v : ℝ, IsCrossingExcess H₀ C α β B x ω v →
      0 ≤ v ∧ (ω ∈ B x → ∀ y : Vertex, IsFirstReturn H₀ B x ω y →
        ∀ q ∈ Qbi₀ ω x (J.openBin μ α β), ∀ wp wm : Vertex,
          wp ∈ range (C.G α ω y) → wp ∈ range (fun n : ℕ => q n) →
          wm ∈ range (C.G (-β) ω y) → wm ∈ range (fun n : ℕ => q (-(n : ℤ))) →
          v = triExcess ω y wm wp + bDefect ω (C.B α ω) x wp + bDefect ω (C.B (-β) ω) x wm)) ∧
    ∃ X₀ : Config → ℝ, Measurable X₀ ∧ (∀ᵐ ω ∂P, IsCrossingExcess H₀ C α β B 0 ω (X₀ ω)) ∧
      Integrable X₀ P ∧ ∫ ω, X₀ ω ∂P ≤ (ell H₀ : ℝ) * (Chart.r β - Chart.r α) := by
  exact Wired.F321 P hP hμ hQ hC hJ hαβ hH₀ hB

end AhlbergHoffman.A2.PartF
