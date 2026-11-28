/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.PartF.Core.Constants
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import AhlbergHoffman.A2.PartF.Wired

/-!
# The jump set `𝒥(ω)` and the vertical flux

The jump set, and the lemma with two parts: (i) the Borel enumeration of the jump slopes, (ii) the lower bound on the
vertical flux.

Conventions. `𝒥(ω) = jumpSet P μ J O ω` (defined in `AhlbergHoffman.A2.PartF.Core.Slopes`); `e₁ = (1, 0)` is written `((1 : ℤ), (0 : ℤ))`; the sites `x_m(ω, ρ)` are `X ω ρ m`
(data with `IsSiteData`), `ℓ = ell (H₀ : ℝ)` and `H₀ ∈ ℕ`, `H₀ ≥ 1`. The hypothesis on `𝒥'` in part (ii)
is `IsJumpSubfamily P μ J O J'` (clauses for every `ω`). The functions `ξ`, `g_K` of the proof are introduced by their defining equations
(`hξ`, `hgK`: notation for the displayed functions). Almost-sure events are `∀ᵐ ω ∂P, …`.

The auxiliary function `g̃_e` of part (i) (the affine extension of `g_e(r) = B_{G_{ρ(r)}}(x, y)` across the gaps of `r(D ∩ J)` and
with the values `B_{ρ+}` on `r(D ∩ J) ∖ r(Q ∩ J)`) is a proof device: the affine extension and the characterization of its jumps are folded into `jump_sSup_eq_oscillation` (a
statement about `B_{ρ±}` and the canonical cocycles `B_q` only: the supremum of the jumps of `g̃_e` over `(a, b)` is the supremum of `|B_{ρ+} - B_{ρ-}|`
over the slopes `ρ ∈ D ∩ int(J)` with `r(ρ) ∈ (a, b)`, by the characterization of the jumps of `g̃_e`).

Remarks.
(1) `(I2)` is a statement about Busemann functions of ends, and `B_{ρ±}`
(limits of `B_{G_q}`) are identified with `B_{G_{ρ±}}` only later, so `(I2)` does not apply to `B_{ρ±}` directly. The bound `∑_{ρ ∈ 𝒥'(ω)} |B_{ρ+} - B_{ρ-}|(0, e₁) ≤ 4T(0, e₁)` follows
from the total variation bound of part (i) (`sum_abs_canon_busemann_le`, `(I2)` for the canonical `G_q`, `q ∈ Q ∩ J`) together with the jump
characterization (`jump_sSup_eq_oscillation`):
a finite family of jumps at distinct points is bounded by the variation of `g̃_e`. `summable_jumps_integrable_flux` states it.
(2) The measurability of `ξ` and of `g_K` (countable sums over the Borel sets `𝒥'`, `𝒥' ∩ Sbi^heavy(0)`) needs its own argument; `summable_jumps_integrable_flux`
and `gK_bounds_integral` state it (Integrable) and use the Borel enumeration `exists_enumeration_jumpSet`.
(3) Part (ii) requires `𝒥'` covariant and Borel for every `ω` (`IsJumpSubfamily`); instances built from `C`, `O` satisfy the clauses only after intersecting
with an invariant Borel full event, which the results that apply part (ii) construct.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-- **The jump set lies in the smooth accumulated slopes.** Almost surely `𝒥(ω) ⊆ D_sm ∩ int(J) ⊆ D_acc^- ∩ D_acc^+`: `jumpSet P μ J O ω ⊆
smoothSlopes μ (slopeSet P) Q ∩ J.int μ ∩ accLeft … ∩ accRight …`. Uses: `oneSided_eq_canonical_of_mem_badSlopes` (`B_{r+} = B_r = B_{r-}` and `G_{r±} = G_r` on `D_bad ∩ int(J)`,
by `(I6)(iv)` on accumulated sides and by definition on isolated sides), `accumulation_sets` (`D_sm ∩ int(J) ⊆ D_acc^- ∩ D_acc^+`, since isolated sides of `D` in `int(J)` are gap endpoints and lie in `Q ⊆ D_bad`).
Proof: `ρ ∈ 𝒥(ω)` means `ρ ∈ D ∩ int(J)` and `B_{ρ+}^ω ≠ B_{ρ-}^ω` (as functions). If `ρ ∈ D_bad`, `oneSided_eq_canonical_of_mem_badSlopes` gives `B_{ρ+}^ω = B_ρ^ω = B_{ρ-}^ω`, a contradiction, so `ρ ∈ D ∖ D_bad = D_sm`; then `ρ ∈ D_acc^- ∩ D_acc^+` by `accumulation_sets`. -/
theorem jumpSet_subset_smooth_acc (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) :
    ∀ᵐ ω ∂P, jumpSet P μ J O ω ⊆ smoothSlopes μ (slopeSet P) Q ∩ J.int μ ∩
      accLeft μ (slopeSet P) Q J ∩ accRight μ (slopeSet P) Q J := by
  exact Wired.F530 P hP hμ hQ hC hJ hO

/-- **Total variation of the canonical cocycles along `Q ∩ J`.** Almost surely, for every directed pair `(x, y)`, every `k` and every
sequence `q_0, …, q_k ∈ Q ∩ J` with `r(q_0) < … < r(q_k)`: `∑_{i<k} |B_{q_{i+1}}(x, y) - B_{q_i}(x, y)| ≤ 4 T(x, y)` (`g_e(r) = B_{G_{ρ(r)}}(x, y)`, `r ∈ r(Q ∩ J)`, has total
variation `≤ 4T(x, y)`). Uses: (I2) (`AhlbergHoffman.A2.PartA.sum_abs_busemann_sub_le`: for a cyclically ordered list of rays with pairwise
distinct ends, the cyclic sum of the differences of Busemann values is `≤ 4 T(x, y)`), `cutOrder_chain` (the ends of `G_q`, `q ∈ Q ∩ J`, are strictly ordered, monotone in `r`),
`chartR_strictMonoOn` (`r` strictly increasing on `J`), `hC` (`C.B q ω` is the Busemann function of `C.G q ω 0`). Proof: for a.e. `ω`, the rays `G_{q_0}(x), …, G_{q_k}(x)` have strictly counterclockwise
ordered ends (`cutOrder_chain`; the cut order is the circular order starting at `Γ⋆`), so `(I2)` applies to the cyclic list `(G_{q_0}, …, G_{q_k})` and bounds the cyclic sum, which dominates the sum
without the wrap-around term `|B_{q_0} - B_{q_k}| ≥ 0`. -/
theorem sum_abs_canon_busemann_le (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) :
    ∀ᵐ ω ∂P, ∀ (x y : Vertex) (k : ℕ) (q : ℕ → Slope), (∀ i ≤ k, q i ∈ Q ∩ J.arc μ) →
      (∀ i < k, Chart.r (q i) < Chart.r (q (i + 1))) →
        ∑ i ∈ Finset.range k, |C.B (q (i + 1)) ω x y - C.B (q i) ω x y| ≤
          4 * (passageTime ω x y : ℝ) := by
  exact Wired.F531 P hP hμ hQ hC hJ

/-- **The oscillation formula for the jumps.** Almost surely, for every pair `(x, y)` and rational
`a < b` with `r(ρ_ℓ) ≤ a`, `b ≤ r(ρ_r)`: the supremum (`sSup ∅ := 0`) of `|B_{ρ+}(x, y) - B_{ρ-}(x, y)|` over the slopes `ρ ∈ D ∩ int(J)` with `a < r(ρ) < b` equals the supremum over rational
`a < a' < b' < b` of `lim_{k → ∞} sup {|B_{q₂}(x, y) - B_{q₁}(x, y)| : q₁, q₂ ∈ Q ∩ J, a' ≤ r(q₁) < r(q₂) ≤ b', r(q₂) - r(q₁) < 1/k}` (the limit of the nonincreasing sequence in `k` is its infimum; both sides are
bounded by `4 T(x, y)`). The statement is in terms of the jumps `|g̃_e(r+) - g̃_e(r-)|` of the affine extension `g̃_e`, which are those of `B_{ρ±}` at `ρ = ρ(r) ∈ D_sm ∩ int(J)` and `0` elsewhere. Uses:
`sum_abs_canon_busemann_le`, `jumpSet_subset_smooth_acc` (the jump set is inside `D_sm ∩ int(J) ⊆ D_acc^- ∩ D_acc^+`),
`oneSided_eq_canonical_of_mem_badSlopes` (`B_{r+} = B_r = B_{r-}` on `D_bad ∩ int(J)`), `accumulation_sets`,
`ae_tendsto_canonicalRays_oneSided`, `ae_tendsto_canonicalCocycles_oneSided` (the limits defining `B_{ρ±}` along `Q ∩ J`),
`chartR_strictMonoOn`, `chartR_homeomorph`, `(I6)(iv)` (for a fixed `r ∈ D`, `B_g = B_r` for all rays of slope close to `r`; hence `g_e` is constant on `r(Q ∩ J)` near `r(r)`), the definition of `D_bad`
(`Q` is dense in `D` and contains the gap endpoints). Proof: by `sum_abs_canon_busemann_le`, `g_e` has bounded variation on the dense set `r(Q ∩ J)`; extend it by affine interpolation across the open gaps of
`[r(ρ_ℓ), r(ρ_r)] ∖ r(D ∩ J)` (whose endpoints lie in `Q ∩ J`) and by the right limit `B_{ρ(r)+}` at the points of `r(D ∩ J) ∖ r(Q ∩ J)` (every such point is accumulated from the right, isolated sides lying in `Q`); the extension `g̃_e` has variation
`≤ 4 T(x, y)`, so one-sided limits exist, and `g̃_e` is continuous on the gaps and at `r(D_bad ∩ int(J))` (affine continuity on a gap side and `(I6)(iv)` on an accumulated side) while at `r(D_sm ∩ int(J)) ⊆ r(D_acc^- ∩ D_acc^+)` its one-sided limits are `B_{ρ(r)±}(x, y)`. For `≥`
of the formula: a jump location `r_*` lies in `r(D_sm ∩ int(J))` and is approached from both sides in `r(Q ∩ J)`. For `≤`: if the right side is `≥ c > 0` on `[a', b']`, take `q₁^{(k)}, q₂^{(k)} → r_* ∈ [a', b'] ⊂ (a, b)`; `r_* ∈ r(D ∩ J)` (`D` closed), `r_* ∉ r(D_bad)`
(`g_e` constant near `r_*` on `r(Q ∩ J)` by `(I6)(iv)`), so `ρ(r_*) ∈ D_sm ∩ int(J)`; the one-sided limits give difference `0` unless `q₁^{(k)} < r_* < q₂^{(k)}` eventually, whence `|g̃_e(r_*+) - g̃_e(r_*-)| ≥ c`. -/
theorem jump_sSup_eq_oscillation (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) :
    ∀ᵐ ω ∂P, ∀ (x y : Vertex) (a b : ℚ), Chart.r J.ρl ≤ a → a < b → (b : ℝ) ≤ Chart.r J.ρr →
      sSup {d : ℝ | ∃ ρ ∈ slopeSet P ∩ J.int μ, (a : ℝ) < Chart.r ρ ∧ Chart.r ρ < b ∧
          d = |O.Bp ρ ω x y - O.Bm ρ ω x y|} =
        sSup {d : ℝ | ∃ a' b' : ℚ, (a : ℝ) < a' ∧ (a' : ℝ) < b' ∧ (b' : ℝ) < b ∧
          d = ⨅ k : ℕ, sSup {e : ℝ | ∃ q₁ ∈ Q ∩ J.arc μ, ∃ q₂ ∈ Q ∩ J.arc μ, (a' : ℝ) ≤ Chart.r q₁ ∧
            Chart.r q₁ < Chart.r q₂ ∧ Chart.r q₂ ≤ b' ∧ Chart.r q₂ - Chart.r q₁ < 1 / ((k : ℝ) + 1) ∧
            e = |C.B q₂ ω x y - C.B q₁ ω x y|}} := by
  exact Wired.F532 P hP hμ hQ hC hJ hO

/-- **Borel cardinalities of large jumps.** For `x, y`, `n, k ∈ ℕ` and rational `a < b` with `r(ρ_ℓ) ≤ a`, `b ≤ r(ρ_r)`
there is a Borel full event `Ω₁` such that `{ω ∈ Ω₁ : |{ρ ∈ D ∩ int(J) : a < r(ρ) < b, |B_{ρ+}(x, y) - B_{ρ-}(x, y)| > 1/(n+1)}| ≥ k}` (cardinality in `ℕ∞`) is Borel. Uses: `jump_sSup_eq_oscillation`, `sum_abs_canon_busemann_le`,
`hC` (measurability of `ω ↦ C.B q ω x y`, `q ∈ Q`: a.s. the Busemann function of the measurable canonical family), `measurable_oneSided_joint`. Proof: on the a.s. event of `jump_sSup_eq_oscillation` the finite cardinality
`≥ k` (the number of jumps `> 1/(n+1)` is finite, `≤ 4T(x, y)(n + 1)`, by `sum_abs_canon_busemann_le`) holds iff there are rational cut points `a = c_0 < c_1 < … < c_k = b` such that on each `(c_{i-1}, c_i)` the supremum of the jumps exceeds `1/(n+1)`;
by `jump_sSup_eq_oscillation` these suprema are countable `sup`/`inf`/`sup` expressions of the Borel quantities `|C.B q₂ ω x y - C.B q₁ ω x y|`, `q₁, q₂ ∈ Q` (countable), and the existence of cut points is a countable union. -/
theorem measurableSet_card_jumps_ge (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {O : OneSided} (hO : IsOneSided P μ Q J C O) (x y : Vertex) (n k : ℕ) (a b : ℚ)
    (ha : Chart.r J.ρl ≤ a) (hab : a < b) (hb : (b : ℝ) ≤ Chart.r J.ρr) :
    ∃ Ω₁ : Set Config, MeasurableSet Ω₁ ∧ (∀ᵐ ω ∂P, ω ∈ Ω₁) ∧
      MeasurableSet {ω | ω ∈ Ω₁ ∧ (k : ℕ∞) ≤
        {ρ | ρ ∈ slopeSet P ∩ J.int μ ∧ (a : ℝ) < Chart.r ρ ∧ Chart.r ρ < b ∧
          1 / ((n : ℝ) + 1) < |O.Bp ρ ω x y - O.Bm ρ ω x y|}.encard} := by
  exact Wired.F533 P hP hμ hQ hC hJ hO x y n k a b ha hab hb

/-- **Part (i): the Borel enumeration of the jump slopes.** There are a Borel full event `Ω₂`, Borel sets `dom_m ⊆ Config` and
Borel maps `ρ_m : Config → Slope` (`m ∈ ℕ`; Borel partial maps `ρ_m : Ω₂ → int(J)`, defined on `dom_m`) such that for every `ω ∈ Ω₂`: `𝒥(ω) = {ρ_m(ω) : ω ∈ dom_m}` and the enumeration has no
repetition (`ω ∈ dom_m ∩ dom_n`, `ρ_m(ω) = ρ_n(ω)` implies `m = n`). Uses: `measurableSet_card_jumps_ge`, `jump_sSup_eq_oscillation`, `jumpSet_subset_smooth_acc`, the definition of the jump set.
Proof: for `n ≥ 1` and rational `(a, b)`, the finite set `{ρ ∈ D ∩ int(J) : a < r(ρ) < b, |B_{ρ+} - B_{ρ-}|(e) > 1/n}` has
a Borel cardinality-`≥ m` event for each `m` (`measurableSet_card_jumps_ge`), and testing the counts on `(a, q)`, `q ∈ (a, b) ∩ ℚ`, shows that its elements in increasing order of `r(ρ)` are Borel functions of `ω` (the `j`-th element is `inf {q ∈ ℚ : count(a, q) ≥ j}` in the coordinate `r`,
mapped back by the inverse of the homeomorphism `r : J → [r(ρ_ℓ), r(ρ_r)]`, `chartR_homeomorph`, and `ρ ↦ (ω, ρ)` joint Borelness `measurable_oneSided_joint`). Take the union over `(e, n, (a, b))` (countable: directed edges `e`, `n ∈ ℕ`, rational intervals), whose finite enumerations cover `𝒥(ω)` by `jumpSet_subset_smooth_acc` and the
jump characterization (`ρ ∈ 𝒥(ω)` iff `B_{ρ+}^ω ≠ B_{ρ-}^ω`, i.e. `|B_{ρ+} - B_{ρ-}|(e) > 1/n` for some directed edge `e` and `n`), merged into one sequence by a Borel bijection `ℕ × ℕ ≃ ℕ` and deduplicated (keep the first occurrence of each value, a Borel
condition on the earlier elements). -/
theorem exists_enumeration_jumpSet (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) :
    ∃ (Ω₂ : Set Config) (dom : ℕ → Set Config) (ρ : ℕ → Config → Slope), MeasurableSet Ω₂ ∧
      (∀ᵐ ω ∂P, ω ∈ Ω₂) ∧ (∀ m, MeasurableSet (dom m)) ∧ (∀ m, Measurable (ρ m)) ∧
      ∀ ω ∈ Ω₂, jumpSet P μ J O ω = {s | ∃ m, ω ∈ dom m ∧ ρ m ω = s} ∧
        ∀ m n, ω ∈ dom m → ω ∈ dom n → ρ m ω = ρ n ω → m = n := by
  exact Wired.F534 P hP hμ hQ hC hJ hO

/-- **Absolute summability and integrability of the flux.** For a `ℤ²`-covariant Borel subfamily `𝒥'` of `𝒥` (`IsJumpSubfamily`):
(1) almost surely `∑_{ρ ∈ 𝒥'(ω)} |B_{ρ+}(0, e₁) - B_{ρ-}(0, e₁)|` is summable and `≤ 4 T_ω(0, e₁)`; (2) `T_ω(0, e₁)` and `ξ(ω) = ∑_{ρ ∈ 𝒥'(ω)} (B_{ρ+}(0, e₁) - B_{ρ-}(0, e₁))` are in `L¹(P)`. Uses: `sum_abs_canon_busemann_le`, `jump_sSup_eq_oscillation`
(the total variation bound and the jump characterization, remark (1) of the module docstring), `exists_enumeration_jumpSet`
(Borel enumeration), `measurable_oneSided_joint` (joint Borelness of `(ω, ρ) ↦ B_{ρ±}(x, y)`), `jumpSet_subset_smooth_acc`, `hP.moment` (A2 (ii): `E[ω_e^{2+ε}] < ∞`, so `T(0, e₁) ≤ ω_{\{0, e₁\}} ∈ L¹`). Proof: (1) for a finite family
`ρ¹ < … < ρ^N` in `𝒥'(ω) ⊆ D_sm ∩ int(J)` (`jumpSet_subset_smooth_acc`) the jumps `|B_{ρ^i+}(e) - B_{ρ^i-}(e)|` are jumps of `g̃_e` at the distinct points `r(ρ^i)`, and `∑_i |g̃_e(r_i+) - g̃_e(r_i-)| ≤ TV(g̃_e) ≤ 4 T(0, e₁)` (the total variation of `g̃_e`, proof of `jump_sSup_eq_oscillation`);
let `N → ∞`. (2) `0 ≤ T(0, e₁) ≤ ω_{\{0, e₁\}}`, integrable. Measurability of `ξ`: on the Borel full event of `exists_enumeration_jumpSet`, `ξ(ω) = ∑_m 1_{dom_m}(ω) 1_{ρ_m(ω) ∈ 𝒥'(ω)} (B_{ρ_m(ω)+} - B_{ρ_m(ω)-})(0, e₁)`, a countable sum of Borel functions
(`{(ω, ρ) : ρ ∈ 𝒥'(ω)}` is Borel and `(ω, ρ) ↦ B_{ρ±}^ω` jointly Borel, `measurable_oneSided_joint`), dominated by `4T(0, e₁)`. -/
theorem summable_jumps_integrable_flux (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {O : OneSided} (hO : IsOneSided P μ Q J C O) {J' : Config → Set Slope}
    (hJ' : IsJumpSubfamily P μ J O J') :
    (∀ᵐ ω ∂P,
      Summable (fun ρ : ↥(J' ω) =>
        |O.Bp ρ ω 0 ((1 : ℤ), (0 : ℤ)) - O.Bm ρ ω 0 ((1 : ℤ), (0 : ℤ))|) ∧
      ∑' ρ : ↥(J' ω), |O.Bp ρ ω 0 ((1 : ℤ), (0 : ℤ)) - O.Bm ρ ω 0 ((1 : ℤ), (0 : ℤ))| ≤
        4 * (passageTime ω 0 ((1 : ℤ), (0 : ℤ)) : ℝ)) ∧
    Integrable (fun ω => (passageTime ω 0 ((1 : ℤ), (0 : ℤ)) : ℝ)) P ∧
    Integrable (fun ω => ∑' ρ : ↥(J' ω),
      (O.Bp ρ ω 0 ((1 : ℤ), (0 : ℤ)) - O.Bm ρ ω 0 ((1 : ℤ), (0 : ℤ)))) P := by
  exact Wired.F535 P hP hμ hQ hC hJ hO hJ'

/-- **The truncated observable `g_K`.** For `H₀ ∈ ℕ`, `H₀ ≥ 1` with `P(A_{H₀}(0)) > 0`, sites `X` (`IsSiteData`), inverse `R`, `Q₀` (`IsPalmMeasure`), a jump subfamily `𝒥'`
and `g_K(ω) = ∑_{ρ ∈ 𝒥'(ω) ∩ Sbi^heavy(0; ω)} 1_{A_{H₀}(0)}(ω) 1_{(x_1(ω, ρ))₁ ≤ K} ((B_{ρ+}(0, x_1) - B_{ρ-}(0, x_1)) ∧ K)` (`hgK`), for every integer `K ≥ 1`: almost surely `0 ≤ g_K(ω) ≤ K ∑_{e₀ ∋ 0} N_{e₀}(H₀; ω)`
(in `[0, ∞]`, `N_{e₀} = heavyEdgeCount`), `g_K ∈ L¹(P)`, and `𝔼[g_K] = ∫_{𝒳 ∩ {ρ ∈ 𝒥'(ω)} ∩ {(x_1)₁ ≤ K}} ((B_{ρ+}(0, x_1) - B_{ρ-}(0, x_1)) ∧ K) dQ₀`. Uses: `ae_jumpLowerDefect`
(`B_{ρ+}(0, x_1) - B_{ρ-}(0, x_1) ≥ 0` for sites `0, x_1` at height `≤ H₀` with `(x_1)₁ ≥ ℓ(H₀)`), the shift of a Palm point
by a site is a Palm point, the finiteness `∫ ∑ N < ∞`, `exists_enumeration_jumpSet`, `measurable_oneSided_joint`, the
measurability of Palm sums, `hQ₀` (the identity `∫ f dQ₀ = 𝔼[∑_ρ f(ω, ρ) 1_{A_{H₀}(0)}(ω)]` for nonnegative
Borel `f` follows from `IsPalmMeasure` by the standard machine (indicators of Borel sets, linearity, monotone convergence, measurability of Palm sums)). Proof: for `ω ∈ A_{H₀}(0)` and `ρ ∈ 𝒥'(ω) ∩ Sbi^heavy(0; ω)`, `0` and `x_1 ∈ S(ρ; ω)` are sites (the shift of a Palm point by a site is a Palm point) with `H_J ≤ H₀` on `K₁`, `(x_1)₁ ≥ ℓ(H₀)`, so the summand is in `[0, K]`;
each `ρ ∈ Sbi^heavy(0; ω)` is counted in some `N_{e₀}(H₀; ω)` (`e₀ ∋ 0` heavy, realized by a bigeodesic with `max_{K₁(0)} H_J ≤ H₀`), whence the bound and integrability (`∫ ∑ N < ∞`). Measurability (remark (2) of the module docstring): countable sum over
the Borel enumeration `exists_enumeration_jumpSet`
(restricted by `ρ ∈ Sbi^heavy(0; ω)`, a Borel relation) of Borel summands. The identity is the `Q₀`-integral of the Borel function `1_{ρ ∈ 𝒥'(ω)} 1_{(x_1)₁ ≤ K} ((B_{ρ+} - B_{ρ-})(0, x_1) ∧ K)` on `𝒳`. -/
theorem gK_bounds_integral (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ)
    (hH₀ : 1 ≤ H₀) (hA : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (hQ₀ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    {J' : Config → Set Slope} (hJ' : IsJumpSubfamily P μ J O J') (gK : ℕ → Config → ℝ)
    (hgK : ∀ (K : ℕ) (ω : Config), gK K ω =
      ∑' ρ : ↥(J' ω ∩ heavyBigeoSlopes μ J t₀ ω 0),
        (heavyEventA μ C J t₀ (H₀ : ℝ) 0).indicator (fun _ => (1 : ℝ)) ω *
          (if (X ω ρ 1).1 ≤ (K : ℤ) then
            min (O.Bp ρ ω 0 (X ω ρ 1) - O.Bm ρ ω 0 (X ω ρ 1)) (K : ℝ) else 0)) :
    ∀ K : ℕ, 1 ≤ K →
      (∀ᵐ ω ∂P, 0 ≤ gK K ω ∧ ENNReal.ofReal (gK K ω) ≤
        (K : ℝ≥0∞) * ∑' e₀ : {e : Edge // (0 : Vertex) ∈ (e : Sym2 Vertex)},
          heavyEdgeCount μ C J t₀ (H₀ : ℝ) e₀ ω) ∧
      Integrable (gK K) P ∧
      ∫ ω, gK K ω ∂P =
        ∫ z in {z : Config × Slope | z ∈ palmSpace μ C J t₀ (H₀ : ℝ) ∧ z.2 ∈ J' z.1 ∧
            (X z.1 z.2 1).1 ≤ (K : ℤ)},
          min (O.Bp z.2 z.1 0 (X z.1 z.2 1) - O.Bm z.2 z.1 0 (X z.1 z.2 1)) (K : ℝ) ∂Q₀ := by
  exact Wired.F536 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hJ' gK hgK

/-- **Poincaré recurrence along `Λ`.** For `H₀ ∈ ℕ`, almost surely, for every `H' ∈ ℕ`: if `H_J(0; ω) ≤ H'` then there are infinitely many `M ∈ ℕ` with `H_J(ℓ M e₁; ω) ≤ H'`
(`ℓ = ℓ(H₀)`; it is applied with `H' = H_1(ω) = max(H₀, ⌈H_J(0; ω)⌉ + 1)`). Uses: `coneHeight_covariant_measurable` (`H_J(z; ω) = H_J(0; θ_z ω)` a.s. for all `z`, and `H_J(0; ·)` Borel), `hP.ergodic.1` (`θ_{ℓ e₁}` preserves `P`),
`MeasureTheory.Conservative.ae_mem_imp_frequently_image_mem`, `MeasureTheory.MeasurePreserving.conservative` (Poincaré recurrence). Proof: `θ_{ℓ e₁}` is a measure preserving map of the probability space, hence conservative; for fixed `H'` the Borel set `E_{H'} = {H_J(0; ·) ≤ H'}` is recurrent: a.e. `ω ∈ E_{H'}`
has `θ_{ℓ e₁}^M ω = θ_{M ℓ e₁} ω ∈ E_{H'}` for infinitely many `M`, and `H_J(0; θ_{M ℓ e₁} ω) = H_J(M ℓ e₁; ω)` a.s. (`coneHeight_covariant_measurable`); intersect over the countable `H' ∈ ℕ`. -/
theorem ae_recurrent_coneHeight_along_lattice (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    (H₀ : ℕ) :
    ∀ᵐ ω ∂P, ∀ H' : ℕ, coneHeight C J ω 0 ≤ ((H' : ℝ) : EReal) →
      ∃ᶠ M : ℕ in atTop,
        coneHeight C J ω (((ell (H₀ : ℝ) : ℤ) * (M : ℤ), 0) : Vertex) ≤ ((H' : ℝ) : EReal) := by
  exact Wired.F537 P hP hμ hQ hC hJ H₀

/-- **Birkhoff sums of the flux telescope.** For a jump subfamily `𝒥'` and `ξ(ω) = ∑_{ρ ∈ 𝒥'(ω)} (B_{ρ+}(0, e₁) - B_{ρ-}(0, e₁))` (`hξ`): almost surely, for every `N ∈ ℕ`,
`∑_{j<N} ξ(θ_{j e₁} ω) = ∑_{ρ ∈ 𝒥'(ω)} (B_{ρ+}(0, N e₁) - B_{ρ-}(0, N e₁))`. Uses: the covariance of `B_{ρ±}` under `latticeShift`, `summable_jumps_integrable_flux` (absolute summability of each `ρ`-sum, a.s., for the edges `(j e₁, (j+1) e₁)` by shift), `hJ'` (`𝒥'(θ_z ω) = 𝒥'(ω)`), `hO` (additivity of the
cocycles `B_{ρ±}`). Proof: `ξ(θ_{j e₁} ω) = ∑_{ρ ∈ 𝒥'(θ_{j e₁} ω)} (B_{ρ+} - B_{ρ-})^{θ_{j e₁} ω}(0, e₁) = ∑_{ρ ∈ 𝒥'(ω)} (B_{ρ+} - B_{ρ-})^ω(j e₁, (j + 1) e₁)` by `𝒥'(θ ω) = 𝒥'(ω)` and the covariance of `B_{ρ±}`; the finite sum over `j < N` commutes with the
`ρ`-sum (each summable, `summable_jumps_integrable_flux` and its shifts), and `∑_{j<N} (B_{ρ+} - B_{ρ-})(j e₁, (j+1) e₁) = (B_{ρ+} - B_{ρ-})(0, N e₁)` by additivity. -/
theorem birkhoffSum_flux_eq (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {J' : Config → Set Slope} (hJ' : IsJumpSubfamily P μ J O J')
    (ξ : Config → ℝ)
    (hξ : ∀ ω : Config, ξ ω = ∑' ρ : ↥(J' ω),
      (O.Bp ρ ω 0 ((1 : ℤ), (0 : ℤ)) - O.Bm ρ ω 0 ((1 : ℤ), (0 : ℤ)))) :
    ∀ᵐ ω ∂P, ∀ N : ℕ, ∑ j ∈ Finset.range N, ξ (latticeShift (((j : ℤ), (0 : ℤ)) : Vertex) ω) =
      ∑' ρ : ↥(J' ω), (O.Bp ρ ω 0 (((N : ℤ), (0 : ℤ)) : Vertex) -
        O.Bm ρ ω 0 (((N : ℤ), (0 : ℤ)) : Vertex)) := by
  exact Wired.F539 P hP hμ hQ hC hJ hO hJ' ξ hξ

/-- **Comparison with `g_K`.** For `H₀ ∈ ℕ`, `H₀ ≥ 1`, sites `X`, a jump subfamily `𝒥'` and `g_K` as in `gK_bounds_integral` (`hgK`): almost surely, for every integer `K ≥ 1`, `H₁ ≥ H₀` with `H_J(0; ω) ≤ H₁`, and `M ∈ ℕ` with
`2ℓ(H₁) + K < ℓ M` and `H_J(ℓ M e₁; ω) ≤ H₁` (`ℓ = ℓ(H₀)`, `N = ℓ M`): `∑_{m = ⌈ℓ(H₁)/ℓ⌉}^{M - ⌈(ℓ(H₁) + K)/ℓ⌉} g_K(θ_{m ℓ e₁} ω) ≤ ∑_{ρ ∈ 𝒥'(ω)} (B_{ρ+} - B_{ρ-})(0, N e₁)`. Uses: `birkhoffSum_flux_eq`, the covariance of `B_{ρ±}` and of the heavy slopes under `latticeShift`,
the enumeration of the sites at a Palm point (at a Palm point `(θ_a ω, ρ)`, `a + X (θ_a ω) ρ 1` is the next site), `ae_jumpLowerDefect` (the increments of `B_{ρ+} - B_{ρ-}` between
far enough points are `≥ 0`), `summable_jumps_integrable_flux`, `hJ'`. (The telescoping is not done at a Palm point:
for `ρ ∈ 𝒥'(ω)` the origin need not be a site.) Proof: fix `ρ ∈ 𝒥'(ω)`; then `ρ ∈ 𝒥(ω) ⊆ D ∩ int(J)`
(`IsJumpSubfamily`). Let `a_1 < … < a_r` be the sites of `S(ρ; ω)` in `[ℓ(H₁), N - ℓ(H₁)] e₁`. For a site `a`,
`(θ_a ω, ρ) ∈ 𝒳` (covariance), and by the enumeration of the sites at `θ_a ω` (almost surely for all `a`, by the invariance of `P`) `a' := a + X (θ_a ω)
ρ 1` is the next site; by covariance the `ρ`-summand of `g_K(θ_a ω)` is `min((B_{ρ+} - B_{ρ-})(a, a'), K)` when `(a' - a)₁ ≤ K`
(and for `m` in the range, `θ_{m ℓ e₁} ω` contributes a `ρ`-summand only if `m ℓ e₁` is such a site, by covariance). Write
`(B_{ρ+} - B_{ρ-})(0, N e₁)` as the sum of its increments over `0, a_1, …, a_r, N e₁`; each increment is `≥ 0` by `ae_jumpLowerDefect`
(with `H₁` for the two end increments: `H_J(0), H_J(N e₁) ≤ H₁`, `H_J(a_i) ≤ H₀ ≤ H₁`, `(a_1)₁ ≥ ℓ(H₁)`,
`N - (a_r)₁ ≥ ℓ(H₁)`; with `H₀` between consecutive sites, spacing `≥ ℓ`; for `r = 0` by `ae_jumpLowerDefect` at `(0, N e₁)`). Keep the
increments `(a, a')` with gap `≤ K` and use `min(·, K) ≤ ·` to bound the `ρ`-part of the left side; sum over `ρ ∈ 𝒥'(ω)`
(nonnegative terms, summable by `summable_jumps_integrable_flux`) and exchange `∑_ρ ∑_m = ∑_m ∑_ρ` (Tonelli for sums of nonnegative terms). -/
theorem flux_average_ge_gK_average (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {O : OneSided} (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ)
    (H₀ : ℕ) (hH₀ : 1 ≤ H₀) {X : Config → Slope → ℤ → Vertex}
    (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X) {J' : Config → Set Slope}
    (hJ' : IsJumpSubfamily P μ J O J') (gK : ℕ → Config → ℝ)
    (hgK : ∀ (K : ℕ) (ω : Config), gK K ω =
      ∑' ρ : ↥(J' ω ∩ heavyBigeoSlopes μ J t₀ ω 0),
        (heavyEventA μ C J t₀ (H₀ : ℝ) 0).indicator (fun _ => (1 : ℝ)) ω *
          (if (X ω ρ 1).1 ≤ (K : ℤ) then
            min (O.Bp ρ ω 0 (X ω ρ 1) - O.Bm ρ ω 0 (X ω ρ 1)) (K : ℝ) else 0)) :
    ∀ᵐ ω ∂P, ∀ K : ℕ, 1 ≤ K → ∀ H₁ : ℕ, H₀ ≤ H₁ → coneHeight C J ω 0 ≤ ((H₁ : ℝ) : EReal) →
      ∀ M : ℕ, 2 * ell (H₁ : ℝ) + K < ell (H₀ : ℝ) * M →
        coneHeight C J ω ((((ell (H₀ : ℝ) : ℤ) * (M : ℤ), 0)) : Vertex) ≤ ((H₁ : ℝ) : EReal) →
          ∑ m ∈ Finset.Icc ⌈((ell (H₁ : ℝ) : ℝ)) / (ell (H₀ : ℝ) : ℝ)⌉₊
              (M - ⌈((ell (H₁ : ℝ) : ℝ) + K) / (ell (H₀ : ℝ) : ℝ)⌉₊),
            gK K (latticeShift ((((ell (H₀ : ℝ) : ℤ) * (m : ℤ), 0)) : Vertex) ω) ≤
          ∑' ρ : ↥(J' ω), (O.Bp ρ ω 0 ((((ell (H₀ : ℝ) : ℤ) * (M : ℤ), 0)) : Vertex) -
            O.Bm ρ ω 0 ((((ell (H₀ : ℝ) : ℤ) * (M : ℤ), 0)) : Vertex)) := by
  exact Wired.F540 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hJ' gK hgK

/-- **Conditional expectations.** For `H₀ ∈ ℕ`, `H₀ ≥ 1`, sites `X`, a jump subfamily `𝒥'`, and `ξ`, `g_K` as in `summable_jumps_integrable_flux`, `gK_bounds_integral` (`hξ`, `hgK`): for every integer `K ≥ 1`,
`ℓ⁻¹ E[g_K | 𝓘_{θ_{ℓ e₁}}] ≤ E[ξ | 𝓘_{θ_{e₁}}]` `P`-almost surely, where `𝓘_T` is the `σ`-algebra of `T`-invariant Borel sets (`MeasurableSpace.invariants`; no ergodicity of the single shifts is used). Uses: `ae_recurrent_coneHeight_along_lattice`, `birkhoffSum_flux_eq`, `flux_average_ge_gK_average`,
`summable_jumps_integrable_flux`, `gK_bounds_integral`,
`AhlbergHoffman.ae_tendsto_birkhoffAverage_condExp` (Birkhoff's theorem without ergodicity: `N⁻¹ ∑_{k<N} f ∘ T^k → E[f | 𝓘_T]` a.s. for integrable `f` and measure preserving `T`), `hP.ergodic.1` (`θ_{e₁}`, `θ_{ℓ e₁}` preserve `P`). Proof: both averages converge a.s. along the full sequences:
`N⁻¹ ∑_{j<N} ξ(θ_{j e₁} ω) → E[ξ | 𝓘_{θ_{e₁}}]` and `M⁻¹ ∑_{m<M} g_K(θ_{m ℓ e₁} ω) → E[g_K | 𝓘_{θ_{ℓ e₁}}]` (`summable_jumps_integrable_flux`, `gK_bounds_integral` give integrability). By `ae_recurrent_coneHeight_along_lattice` there are `M_k → ∞` with `H_J(ℓ M_k e₁; ω) ≤ H_1(ω)`; along `N_k = ℓ M_k`, `birkhoffSum_flux_eq` and `flux_average_ge_gK_average` give
`N_k⁻¹ ∑_{j < N_k} ξ(θ_{j e₁} ω) ≥ (M_k ℓ)⁻¹ ∑_{m = ⌈ℓ_1/ℓ⌉}^{M_k - ⌈(ℓ_1 + K)/ℓ⌉} g_K(θ_{m ℓ e₁} ω)`; the omitted terms at the two ends of the range are `O(1)` in number (`ℓ_1 = ℓ(H_1(ω))`, `K` fixed), the terms being bounded `0 ≤ g_K(θ ω)` and the averages
converging, so the right side converges to `ℓ⁻¹ E[g_K | 𝓘_{θ_{ℓ e₁}}](ω)`. Compare the limits. -/
theorem condExp_flux_ge_gK (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ)
    (hH₀ : 1 ≤ H₀) (hA : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (hQ₀ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    {J' : Config → Set Slope} (hJ' : IsJumpSubfamily P μ J O J') (ξ : Config → ℝ)
    (hξ : ∀ ω : Config, ξ ω = ∑' ρ : ↥(J' ω),
      (O.Bp ρ ω 0 ((1 : ℤ), (0 : ℤ)) - O.Bm ρ ω 0 ((1 : ℤ), (0 : ℤ))))
    (gK : ℕ → Config → ℝ)
    (hgK : ∀ (K : ℕ) (ω : Config), gK K ω =
      ∑' ρ : ↥(J' ω ∩ heavyBigeoSlopes μ J t₀ ω 0),
        (heavyEventA μ C J t₀ (H₀ : ℝ) 0).indicator (fun _ => (1 : ℝ)) ω *
          (if (X ω ρ 1).1 ≤ (K : ℤ) then
            min (O.Bp ρ ω 0 (X ω ρ 1) - O.Bm ρ ω 0 (X ω ρ 1)) (K : ℝ) else 0)) :
    ∀ K : ℕ, 1 ≤ K →
      (fun ω => ((ell (H₀ : ℝ) : ℝ))⁻¹ *
          P[gK K | MeasurableSpace.invariants
            (latticeShift ((((ell (H₀ : ℝ) : ℤ), (0 : ℤ))) : Vertex))] ω)
        ≤ᵐ[P] P[ξ | MeasurableSpace.invariants (latticeShift (((1 : ℤ), (0 : ℤ)) : Vertex))] := by
  exact Wired.F541 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hJ' ξ hξ gK hgK

/-- **Part (ii): the vertical flux lower bound.** For `H₀ ∈ ℕ`, `H₀ ≥ 1` with `P(A_{H₀}(0)) > 0`, sites `X`, inverse `R`, `Q₀` with the specifications and a jump subfamily `𝒥'`: the function
`(ω, ρ) ↦ B_{ρ+}(0, x_1(ω, ρ)) - B_{ρ-}(0, x_1(ω, ρ))` is `Q₀`-integrable on `{(ω, ρ) ∈ 𝒳 : ρ ∈ 𝒥'(ω)}`, its integral there is `≥ 0`, and
`ℓ⁻¹ ∫_{{(ω, ρ) ∈ 𝒳 : ρ ∈ 𝒥'(ω)}} (B_{ρ+}(0, x_1(ω, ρ)) - B_{ρ-}(0, x_1(ω, ρ))) dQ₀ ≤ 𝔼[∑_{ρ ∈ 𝒥'(ω)} (B_{ρ+}(0, e₁) - B_{ρ-}(0, e₁))]` (`ℓ = ℓ(H₀)`). Uses: `condExp_flux_ge_gK`, `summable_jumps_integrable_flux`, `gK_bounds_integral`, `ae_jumpLowerDefect` (nonnegativity of
the integrand on `𝒳`, through the pointwise
bound of `gK_bounds_integral`), `hQ₀`. Proof: take expectations in `condExp_flux_ge_gK` (tower property; `ξ`, `g_K ∈ L¹`): `ℓ⁻¹ 𝔼[g_K] ≤ 𝔼[ξ]`. By `gK_bounds_integral`, `𝔼[g_K] = ∫_{S_K} ((B_{ρ+} - B_{ρ-})(0, x_1) ∧ K) dQ₀` on `S_K = 𝒳 ∩ {ρ ∈ 𝒥'} ∩ {(x_1)₁ ≤ K}`. The integrand `φ = (B_{ρ+} - B_{ρ-})(0, x_1)` is `≥ 0` on `𝒳`
a.e. (`ae_jumpLowerDefect` with sites `0`, `x_1` of height `≤ H₀` and `(x_1)₁ ≥ ℓ`), and `S_K ↑ S = 𝒳 ∩ {ρ ∈ 𝒥'}` and `φ ∧ K ↑ φ` as `K ↑ ∞` (`(x_1)₁ < ∞`), so monotone convergence gives `ℓ⁻¹ ∫_S φ dQ₀ ≤ 𝔼[ξ] < ∞` (so `φ` is integrable on `S`) and `∫_S φ dQ₀ ≥ 0`. -/
theorem flux_lower_bound (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ)
    (hH₀ : 1 ≤ H₀) (hA : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (hQ₀ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    {J' : Config → Set Slope} (hJ' : IsJumpSubfamily P μ J O J') :
    IntegrableOn (fun z : Config × Slope =>
        O.Bp z.2 z.1 0 (X z.1 z.2 1) - O.Bm z.2 z.1 0 (X z.1 z.2 1))
      {z | z ∈ palmSpace μ C J t₀ (H₀ : ℝ) ∧ z.2 ∈ J' z.1} Q₀ ∧
    0 ≤ ∫ z in {z : Config × Slope | z ∈ palmSpace μ C J t₀ (H₀ : ℝ) ∧ z.2 ∈ J' z.1},
      (O.Bp z.2 z.1 0 (X z.1 z.2 1) - O.Bm z.2 z.1 0 (X z.1 z.2 1)) ∂Q₀ ∧
    ((ell (H₀ : ℝ) : ℝ))⁻¹ *
        ∫ z in {z : Config × Slope | z ∈ palmSpace μ C J t₀ (H₀ : ℝ) ∧ z.2 ∈ J' z.1},
          (O.Bp z.2 z.1 0 (X z.1 z.2 1) - O.Bm z.2 z.1 0 (X z.1 z.2 1)) ∂Q₀ ≤
      ∫ ω, ∑' ρ : ↥(J' ω), (O.Bp ρ ω 0 ((1 : ℤ), (0 : ℤ)) - O.Bm ρ ω 0 ((1 : ℤ), (0 : ℤ))) ∂P := by
  exact Wired.F542 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hJ'

end AhlbergHoffman.A2.PartF
