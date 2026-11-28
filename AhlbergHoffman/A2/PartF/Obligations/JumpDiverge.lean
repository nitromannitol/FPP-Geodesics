/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.PartF.Core.Constants
import AhlbergHoffman.A2.PartF.Wired

/-!
# The case `𝐐₀(𝒳_int^+) > 0` and the divergence of horizontal jumps

Conventions. The Palm data are `H₀ ∈ ℕ`, `H₀ ≥ 1`, `hA`, and the data `X`, `R`, `Q₀` with their specifications. `Xint := palmIntPlusRec μ C J t₀ H₀ O X R` is the
restriction of `𝒳_int^+` to its two-sided Poincaré-recurrent subset under `T`; the sites `y_m(ω, ρ)` of `S_int(ρ; ω)` are the data `Y` with
`IsIntSiteData … Xint Y` and `T_int = siteShift Y`, `φ(ω, ρ) = B_{ρ+}(0, y_1) - B_{ρ-}(0, y_1)` is the function `φ` with its defining equation `hφ`. Statements about `Q₀` are
`Q₀`-a.e. (`∀ᵐ z ∂Q₀`); statements about the system are `∀ᵐ ω ∂P, …`; `T`, `T_int` are only a.e. Borel (`AEMeasurable`, `Measure.map`).

Remarks.
(1) Four-end nonalternation: one cannot apply `not_busemann_alternate` to the rays `G_{ρ+}(0), q⁺, G_{ρ-}(0), G_{-ρ_ℓ}(0)` with the cocycles `B_{ρ+}, B_{ρ-}, B_{q⁺}, B_{-ρ_ℓ}` as their Busemann
functions, because `B_{G_{ρ±}} = B_{ρ±}` is proved only later (on `Ω₅`, for `ρ ∈ 𝒥_int^+`, by an argument that uses the divergence of the jumps). For `G_{ρ+}(0)` at a vertex `z` of its own ray `B_{G_{ρ+}(0)}(0, z) = T(0, z)` is trivial, but for
`G_{ρ-}(0)` one only has `B_{G_{ρ-}(0)}(0, z) = B_{ρ-}(0, z) - d_{B_{ρ-}}(z, G_{ρ-}(0)) ≤ B_{ρ-}(0, z)`. `busemann_eq_passageTime_of_four_end` instead applies `not_busemann_alternate` to the canonical approximants `G_{q₂}(0), g, G_{q₁}(0), G_{-ρ_ℓ}(0)` with
`q₁, q₂ ∈ Q ∩ J`, `r(q₁) < r(ρ) < r(q₂)`, whose Busemann functions are `B_{q_i}` (`IsCanon`) and which have `B_{q_i}(0, z) → B_{ρ∓}(0, z)`, and lets `q_i → ρ`. It then holds for every ray `g` from `0` with slope `ρ ∈ D_sm ∩ int(J)`.
(2) `ae_busemann_neg_lt_passageTime` proves `B_{-ρ_ℓ}(0, z) < T(0, z)` for remote `z ∈ V(G_{ρ+}(0))` through (C1), rather than from `G_{ρ+}(0) ≠ G_{-ρ_ℓ}(0)`.
(3) With the argument of (1), the strict cyclic order `G_{ρ+}(0) ≺ q⁺ ≺ G_{ρ-}(0) ≺ G_{-ρ_ℓ}(0)` for every `q ∈ Qbi_{0,I₀,P_*}(ω)` is not needed: the argument needs only `ρ(q⁺) = ρ` and the
avoidance of `G_{ρ±}(0)` by `q⁺[k₀, ∞)`; `ae_exists_bin_prefix_of_mem_palmIntPlus` states those and the two strict cut-order relations `G_{ρ+}(0) ≺ q⁺ ≺ G_{ρ-}(0)` (the position relative to `G_{-ρ_ℓ}` is not used).
(4) The backward statement (`m → -∞`) is not a lattice symmetry of the forward one; its proof uses the second term of the lower bound on the jump in `ae_jumpLowerDefect` (`d_{B_{ρ+}}(y, z^-)` with `z^- ∈ G_{ρ-}(0)`), tightness along `G_{ρ-}(0)` instead of `G_{ρ+}(0)`, and the
same four-end argument with the roles of `G_{ρ+}` and `G_{ρ-}` exchanged (the second clause of `ae_tight_along_oneSided_of_zero_jumps`, `busemann_eq_passageTime_of_four_end`, `detourInfty_eq_zero_of_tight` for `g = G_{ρ-}(0)`); `ae_phiBack_nonneg_cocycle`, `ae_backward_jump_eq_zero_of_summable`, `measure_summable_backward_set_eq_zero` and `ae_tendsto_backward_jumps` state it.
(5) By Poincaré recurrence `φ = 0` `𝐐₀`-a.e. on `E₀`; `ae_jump_eq_zero_of_summable` states this and the consequence `B_{ρ+}(0, y_m) = B_{ρ-}(0, y_m)` for all `m`. Recurrence needs `φ` (and `ψ` in the backward case) to be a.e. Borel, which is `aemeasurable_phi_phiBack`.
(6) The covariance of the Palm data under the 180° rotation (cut ray moved to `G_{-r⋆}`, `T ↦ T⁻¹`, `𝐐₀ ↦ Φ_* 𝐐₀`) is `exists_data_palmIntPlus_pos_of_palmIntMinus_pos` (a corollary of `exists_rotated_palmData`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-- **Reduction to `𝐐₀(𝒳_int^+) > 0`**. For the Palm data (`H₀ ∈ ℕ`, `H₀ ≥ 1`, `P(A_{H₀}(0)) > 0`, `X`, `R`, `Q₀` with the specifications) with `𝐐₀(𝒳_int^-) > 0` there are Palm data for the same
`P`, `Q`, `J`, `H₀` (a canonical family `C'`, one-sided objects `O'`, sites `X'`, inverse `R'`, measure `Q₀'`, with `IsCanon`, `IsOneSided`, `IsSiteData`, `IsPalmInverse`, `IsPalmMeasure` and `P(A'_{H₀}(0)) > 0`) with `𝐐₀'(𝒳_int^{+\prime}) > 0`. Uses: `exists_rotated_palmData` (rotation of the Palm data),
`exists_palmBigeoSelection` (a selection `q₀`, needed by `exists_rotated_palmData`), `hP.symmetric` (A2 (i)). Proof: apply `exists_palmBigeoSelection` and `exists_rotated_palmData` to the given data; `𝐐₀'(𝒳_int^{+\prime}) = 𝐐₀(𝒳_int^-) > 0`. The final contradiction is proved for `𝐐₀(𝒳_int^+) > 0` only; this is the reduction (the three transports `q⁻ ↦ q̃⁺`,
`G_{(-ρ)±} ↦ -G_{ρ±}`, `𝒳_int^- ↔ 𝒳_int^+`, with the cut point moved to `end(G_{-r⋆})`, are the content of `exists_rotated_palmData`). -/
theorem exists_data_palmIntPlus_pos_of_palmIntMinus_pos (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {O : OneSided} (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ)
    (H₀ : ℕ) (hH₀ : 1 ≤ H₀) (hA : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (hQ₀ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (hpos : 0 < Q₀ (palmIntMinus μ C J t₀ (H₀ : ℝ) O)) :
    ∃ (C' : Canon) (O' : OneSided) (X' : Config → Slope → ℤ → Vertex)
      (R' : Config × Slope → Config × Slope) (Q₀' : Measure (Config × Slope)),
      IsCanon P C' ∧ IsOneSided P μ Q J C' O' ∧ 0 < P (heavyEventA μ C' J t₀ (H₀ : ℝ) 0) ∧
      IsSiteData μ C' J t₀ (H₀ : ℝ) X' ∧ IsPalmInverse P μ C' J t₀ (H₀ : ℝ) X' R' ∧
      IsPalmMeasure P μ C' J t₀ (H₀ : ℝ) Q₀' ∧ 0 < Q₀' (palmIntPlus μ C' J t₀ (H₀ : ℝ) O') := by
  exact Wired.F543 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hpos

/-- **The two-sided recurrent restriction of `𝒳_int^+`**. For the Palm data: `𝒳_int^+` and its two-sided Poincaré-recurrent subset `Xint = palmIntPlusRec` are `𝐐₀`-null-measurable and `𝐐₀(𝒳_int^+ ∖ Xint) = 0`
(`Xint` has full `𝐐₀|_{𝒳_int^+}` measure). Uses: the invariance of `𝐐₀` under `T` and `R`, the a.e. measurability of `T`, the measurability of `𝒳_int^+` on a full event, the identification of the iterates of `T` with lattice shifts, `AhlbergHoffman.A2.PartE.exists_twoSided_recurrent_subset` (for an invertible measure preserving
`T` on a finite measure space and measurable `U` there is a two-sided recurrent subset `U' ⊆ U` of full measure) and `PartE.recurrentPart_subset`. Proof: replace `T`, `R` by Borel representatives agreeing `Q₀`-a.e. and the exact inverses on the invariant full subsystem; `𝒳_int^+` is measurable up to a null set; `exists_twoSided_recurrent_subset` gives `U'`
of full measure in `𝒳_int^+` all of whose points return to `U'` forward and backward infinitely often; `U' ⊆ recurrentPart T R 𝒳_int^+` up to the null set of points where the representatives differ from `T`, `R`, so `𝒳_int^+ ∖ Xint` is null, and `Xint` is null-measurable (a.e. equal to `U'`). -/
theorem measure_palmIntPlus_diff_palmIntPlusRec (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {O : OneSided} (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ)
    (H₀ : ℕ) (hH₀ : 1 ≤ H₀) (hA : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (hQ₀ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀) :
    NullMeasurableSet (palmIntPlus μ C J t₀ (H₀ : ℝ) O) Q₀ ∧
      NullMeasurableSet (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) Q₀ ∧
      Q₀ (palmIntPlus μ C J t₀ (H₀ : ℝ) O \ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) = 0 := by
  exact Wired.F544 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀

/-- **The sites `y_m` exist as data**. For every set `Xint ⊆ Config × Slope` there is `Y : Config → Slope → ℤ → Vertex` with `IsIntSiteData μ C J t₀ H₀ Xint Y` (`Y ω ρ = y` whenever `y` is an ordered enumeration of
`S_int(ρ; ω) = {y ∈ S(ρ; ω) : (θ_y ω, ρ) ∈ Xint}` with `y₀ = 0`). Uses: nothing (combinatorics, as for the sites `x_m`). Proof: an ordered enumeration (`y₀ = 0`, strictly increasing first coordinates, range `S_int`) is unique when it exists (an increasing bijection `ℤ → ℤ` fixing `0`
is the identity); define `Y ω ρ` as the enumeration when one exists and a default path otherwise. -/
theorem exists_isIntSiteData (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {t₀ δ₀ γ : ℝ}
    (hc : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (hH₀ : 1 ≤ H₀) (Xint : Set (Config × Slope)) :
    ∃ Y : Config → Slope → ℤ → Vertex, IsIntSiteData μ C J t₀ (H₀ : ℝ) Xint Y := by
  exact Wired.F545 P hP hμ hQ hC hJ hc H₀ hH₀ Xint

/-- **`S_int(ρ; ω)` is two-sided infinite and enumerated by `y_m`**. For the Palm data, `Xint = palmIntPlusRec …` and sites `Y` with `IsIntSiteData … Xint Y`: almost surely, for every `ρ` with `(ω, ρ) ∈ Xint`, `Y ω ρ` is an ordered enumeration of `S_int(ρ; ω)`
(`IsIntSiteEnumeration`: `y₀ = 0`, `(y_m)₁ < (y_{m+1})₁`, range `= S_int(ρ; ω)`), `(θ_{y_m} ω, ρ) ∈ Xint` for all `m ∈ ℤ`, and `y_k(θ_{y_m} ω, ρ) = y_{m+k}(ω, ρ) - y_m(ω, ρ)`. Uses: the invariance of the Palm space under `T`, the identification `T^n(ω, ρ) = (θ_{x_n} ω, ρ)` of the iterates of `T`, the enumeration of `S(ρ; ω)` by the sites `x_n`, `hY`, `PartE.recurrentPart` (the definition: the points of `𝒳_int^+` returning to `𝒳_int^+` for infinitely many positive times under `T` and `R`).
Proof: for `(ω, ρ) ∈ Xint`, `z = (ω, ρ)` satisfies `T^n z ∈ 𝒳_int^+` for infinitely many `n > 0` and `R^n z ∈ 𝒳_int^+` for infinitely many `n > 0`; `T^n z = (θ_{x_n} ω, ρ)` and `x_n ∈ S(ρ; ω)`, so `S_int(ρ; ω) ∩ (0, ∞)` and `S_int(ρ; ω) ∩ (-∞, 0)` are infinite
once `T^n z ∈ Xint` (not only `∈ 𝒳_int^+`): a visit `T^n z ∈ 𝒳_int^+` of a recurrent point is again recurrent (`R ∘ T = id`, the orbit has the same infinitely many returns), hence in `Xint`. `0 ∈ S_int` as `z ∈ Xint`, and `S_int(ρ; ω) ⊆ Λ_{H₀}` gives the order isomorphism with `ℤ` and the enumeration. The shift
formula: `S_int(ρ; θ_{y} ω) = S_int(ρ; ω) - y` for `y ∈ S_int` (`S(ρ; θ_y ω) = S(ρ; ω) - y` by the covariance of the horizontal sets, and `θ_{y'} θ_y = θ_{y' + y}` with the same set `Xint`), and `(θ_{y_m} ω, ρ) ∈ Xint` is the definition of `y_m ∈ S_int`. -/
theorem ae_isIntSiteEnumeration_of_mem_palmIntPlusRec (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {O : OneSided} (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ)
    (H₀ : ℕ) (hH₀ : 1 ≤ H₀) {X : Config → Slope → ℤ → Vertex}
    (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X) {R : Config × Slope → Config × Slope}
    (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R) {Y : Config → Slope → ℤ → Vertex}
    (hY : IsIntSiteData μ C J t₀ (H₀ : ℝ) (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) Y) :
    ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R →
      IsIntSiteEnumeration μ C J t₀ (H₀ : ℝ) (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) ω ρ (Y ω ρ) ∧
      ∀ m : ℤ, (latticeShift (Y ω ρ m) ω, ρ) ∈ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R ∧
        ∀ k : ℤ, Y (latticeShift (Y ω ρ m) ω) ρ k = Y ω ρ (m + k) - Y ω ρ m := by
  exact Wired.F546 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hY

/-- **`T_int` and its inverse are the first-return maps**. For the Palm data, `Xint =
palmIntPlusRec …` and sites `Y`: almost surely, for every `ρ` with `(ω, ρ) ∈ Xint`, `T_int(ω, ρ) = (θ_{y_1} ω, ρ)` (`siteShift
Y`) is the first-return map of `T` to `Xint` (`PartE.inducedMap (siteShift X) Xint`) and `(θ_{y_{-1}} ω, ρ)` is the inverse
first-return map (`PartE.inducedBack R Xint`). This is the first conjunct of
`siteShift_int_eq_inducedMap_measurePreserving`. Uses: `T^m(ω, ρ) = (θ_{x_m} ω, ρ)` for `m ∈ ℤ`, with `R` for negative `m`;
`ae_isIntSiteEnumeration_of_mem_palmIntPlusRec` (`Y ω ρ` enumerates `S_int(ρ; ω)`, `(θ_{y_m} ω, ρ) ∈ Xint`); the sites `x_m` enumerate `S(ρ; ω)` in increasing order; the
definitions `PartE.recurrentPart`, `PartE.returnTime`, `PartE.inducedMap`, `PartE.backReturnTime`, `PartE.inducedBack`. Proof:
for `z = (ω, ρ) ∈ Xint` (so `(ω, ρ) ∈ 𝒳`), `T^n z = (θ_{x_n} ω, ρ)` and `R^n z = (θ_{x_{-n}} ω, ρ)` for `n ∈ ℕ`, and
`T^n z ∈ Xint` iff `x_n ∈ S_int(ρ; ω)` (the definition of `S_int` as `intHorizontalSet`, and `x_n ∈ S(ρ; ω)`). So the
first return time `returnTime (siteShift X) Xint z` is the least `n ≥ 1` with `x_n ∈ S_int(ρ; ω)`; since `S_int(ρ; ω) ⊆ S(ρ;
ω)` is enumerated increasingly by `y` with `y_0 = 0` and `x` enumerates `S(ρ; ω)` increasingly with `x_0 = 0`, that
`x_n` is `y_1`, and `T^{r(z)} z = (θ_{y_1} ω, ρ) = siteShift Y z`. Backward in the same way: the least `n ≥ 1` with `x_{-n}
∈ S_int(ρ; ω)` gives `x_{-n} = y_{-1}`, so `inducedBack R Xint z = (θ_{y_{-1}} ω, ρ)`. The sets in the two `sInf` are nonempty because `y_1` and `y_{-1}` exist (`Y ω ρ` enumerates `S_int(ρ; ω)` by `ℤ`, and `(θ_{y_{±1}} ω, ρ) ∈ Xint`) and lie in `S(ρ; ω) = {x_n}` at an index `n ≥ 1`, resp. `n ≤ -1`. (Recurrence of `z`, `PartE.recurrentPart`, is recurrence to `palmIntPlus`, not to `Xint`.) -/
theorem ae_siteShift_int_eq_inducedMap (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {O : OneSided} (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ)
    (H₀ : ℕ) (hH₀ : 1 ≤ H₀)
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Y : Config → Slope → ℤ → Vertex}
    (hY : IsIntSiteData μ C J t₀ (H₀ : ℝ) (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) Y) :
    ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R →
      siteShift Y (ω, ρ) =
        PartE.inducedMap (siteShift X) (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) (ω, ρ) ∧
      (latticeShift (Y ω ρ (-1)) ω, ρ) =
        PartE.inducedBack R (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) (ω, ρ) := by
  exact Wired.F871 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hY

/-- **`T_int` is the first-return map and preserves `𝐐₀|_{𝒳_int^+}`, and so does its inverse** (the backward preservation is used for the
backward jumps). For the Palm data, `Xint = palmIntPlusRec …` and sites `Y`: almost surely, for every `ρ` with `(ω, ρ) ∈ Xint`, `T_int(ω, ρ) = (θ_{y_1} ω, ρ)` (`siteShift Y`) is the first-return map of `T` to `Xint`
(`PartE.inducedMap (siteShift X) Xint`) and `(θ_{y_{-1}} ω, ρ)` is the inverse first-return map (`PartE.inducedBack R Xint`); `siteShift Y` is `𝐐₀|_{Xint}`-a.e. measurable and `Measure.map (siteShift Y) (𝐐₀.restrict Xint) = 𝐐₀.restrict Xint`. The first conjunct is `ae_siteShift_int_eq_inducedMap`. Uses: `ae_siteShift_int_eq_inducedMap`, `measure_palmIntPlus_diff_palmIntPlusRec`, `ae_isIntSiteEnumeration_of_mem_palmIntPlusRec`, the a.e. measurability of `T`, the invariance of `𝐐₀` under `T` and `R`, the identification of the iterates of `T` with lattice shifts, the finiteness of `𝐐₀` and `π_Ω # 𝐐₀ ≪ P`,
`AhlbergHoffman.A2.PartE.exists_firstReturn_core_of_ae_inverse` (for measure preserving `T`, `R` with a.e. inverse and a measurable `U` with a.e. two-sided returns, the induced maps are measurable, preserve `μ(· | U)`, and invert each other on a full measurable `U' ⊆ U`). Proof: the first conjunct is `ae_siteShift_int_eq_inducedMap` (the returns of `z = (ω, ρ) ∈ Xint` are `T^n z = (θ_{x_n} ω, ρ)` with `x_n ∈ S_int(ρ; ω)`,
so `T_int z = (θ_{y_1} ω, ρ)`, and backward with `y_{-1}`). Apply `exists_firstReturn_core_of_ae_inverse` on the finite measure space `(𝒳, 𝐐₀)` with `U = Xint`
(replacing `Xint` by a Borel version, `measure_palmIntPlus_diff_palmIntPlusRec`) to get the measure preservation of the induced map for `𝐐₀(· | U)`, i.e. for `𝐐₀.restrict Xint`.
In detail: (1) replace `T = siteShift X` and `R` by measurable `T'`, `R'` equal to them `Q₀`-a.e.
(`AEMeasurable.mk`); `T'` and `R'` preserve `Q₀` and are mutually inverse a.e. (2) Because `T` and `R`
preserve `Q₀`, all iterates agree off a null set, so the return times and induced maps of `(T', R', U)` agree a.e. on
`Xint` with those of `(T, R, Xint)`, where `U` is a Borel version of `Xint`; `U` is a.e. two-sided recurrent for
`T'` and `R'`. (3) `exists_firstReturn_core_of_ae_inverse` for `(T', R', U)` gives both preservations for `𝐐₀[|U]`, i.e. for `𝐐₀.restrict Xint`
(when `Q₀(Xint) = 0` both sides are `0`); the first conjunct turns the backward one into the last two conjuncts (the
exceptional set lies over a `P`-null set of `ω`, hence is `Q₀`-null, since `π_Ω # 𝐐₀ ≪ P`). -/
theorem siteShift_int_eq_inducedMap_measurePreserving (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {O : OneSided} (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ)
    (H₀ : ℕ) (hH₀ : 1 ≤ H₀) (hA : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (hQ₀ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    {Y : Config → Slope → ℤ → Vertex}
    (hY : IsIntSiteData μ C J t₀ (H₀ : ℝ) (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) Y) :
    (∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R →
      siteShift Y (ω, ρ) =
        PartE.inducedMap (siteShift X) (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) (ω, ρ) ∧
      (latticeShift (Y ω ρ (-1)) ω, ρ) =
        PartE.inducedBack R (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) (ω, ρ)) ∧
    AEMeasurable (siteShift Y) (Q₀.restrict (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R)) ∧
    Measure.map (siteShift Y) (Q₀.restrict (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R)) =
      Q₀.restrict (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) ∧
    AEMeasurable (fun z : Config × Slope => (latticeShift (Y z.1 z.2 (-1)) z.1, z.2))
      (Q₀.restrict (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R)) ∧
    Measure.map (fun z : Config × Slope => (latticeShift (Y z.1 z.2 (-1)) z.1, z.2))
      (Q₀.restrict (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R)) =
      Q₀.restrict (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) := by
  exact Wired.F547 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hY

/-- **`φ ≥ 0` and the cocycle identity along `T_int`**. For the Palm data, `Xint`, sites `Y` and `φ(ω, ρ) = B_{ρ+}(0, y_1) - B_{ρ-}(0, y_1)` (`hφ`): almost surely, for every `ρ` with `(ω, ρ) ∈ Xint`, `φ(ω, ρ) ≥ 0` and for every `M ∈ ℕ`,
`B_{ρ+}(0, y_M) - B_{ρ-}(0, y_M) = ∑_{m<M} φ(T_int^m(ω, ρ))` (`(siteShift Y)^[m]`). Uses: `ae_isIntSiteEnumeration_of_mem_palmIntPlusRec` (sites, shift formula), the covariance of `B_{ρ±}`, `ae_jumpLowerDefect` (`B_{ρ+}(x, y) - B_{ρ-}(x, y) ≥ 0` for `x, y` on a horizontal line with `y₁ - x₁ ≥ ℓ(H₀)` and `H_J(x), H_J(y) ≤ H₀`;
here `0, y_1 ∈ S(ρ; ω)`, `ω ∈ A_{H₀}(0) ∩ A_{H₀}(y_1)`, `(y_1)₁ ≥ ℓ(H₀)` as distinct points of `Λ_{H₀}`), `ρ ∈ D` for the slopes of `Xint` (bigeodesic slopes are smooth), which `ae_jumpLowerDefect` needs (`Xint` does not carry it), `oneSided_isCalibratedGraph` (`IsCocycle`: additivity of `B_{ρ±}`). Proof: by `ae_isIntSiteEnumeration_of_mem_palmIntPlusRec`, `T_int^m(ω, ρ) = (θ_{y_m} ω, ρ)` (induction with the shift formula `y_k(θ_{y_m} ω) = y_{m+k} - y_m`),
and `φ(θ_{y_m} ω, ρ) = (B_{ρ+} - B_{ρ-})^{θ_{y_m} ω}(0, y_{m+1} - y_m) = (B_{ρ+} - B_{ρ-})^ω(y_m, y_{m+1})` by the covariance of `B_{ρ±}`; the sum over `m < M` telescopes by additivity to `(B_{ρ+} - B_{ρ-})(y_0, y_M)` and `y_0 = 0`. Nonnegativity of `φ` is `ae_jumpLowerDefect`. -/
theorem ae_phi_nonneg_cocycle (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ)
    (hH₀ : 1 ≤ H₀) {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Y : Config → Slope → ℤ → Vertex}
    (hY : IsIntSiteData μ C J t₀ (H₀ : ℝ) (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) Y)
    (φ : Config × Slope → ℝ)
    (hφ : ∀ z : Config × Slope,
      φ z = O.Bp z.2 z.1 0 (Y z.1 z.2 1) - O.Bm z.2 z.1 0 (Y z.1 z.2 1)) :
    ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R →
      0 ≤ φ (ω, ρ) ∧ ∀ M : ℕ,
        O.Bp ρ ω 0 (Y ω ρ (M : ℤ)) - O.Bm ρ ω 0 (Y ω ρ (M : ℤ)) =
          ∑ m ∈ Finset.range M, φ ((siteShift Y)^[m] (ω, ρ)) := by
  exact Wired.F548 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hY φ hφ

/-- **The observables `φ` and `ψ` are a.e. Borel**. For the Palm data, `Xint`, `Y`, `φ` as in `ae_phi_nonneg_cocycle` and `ψ` as in `ae_phiBack_nonneg_cocycle`: `φ` and `ψ` are a.e. measurable for
the restriction of `𝐐₀` to `Xint`. Uses: `measurable_oneSided_joint` (for each pair `x, y`, `(ω, ρ) ↦ B_{ρ±}^ω(x, y)` is measurable on
`E × (D ∩ int(J))`), the smoothness of bigeodesic slopes, `π_Ω # 𝐐₀ ≪ P`, the invariance of the Palm space under `T`, the identification of the iterates of `T` with lattice shifts, the a.e. measurability of `T`, the invariance of `𝐐₀` under `T` and `R`, `measure_palmIntPlus_diff_palmIntPlusRec`, `ae_isIntSiteEnumeration_of_mem_palmIntPlusRec`, `ae_siteShift_int_eq_inducedMap`. Proof: on `Xint`, `y_1 = x_{r(z)}` and
`y_{-1} = x_{-r⁻(z)}` (`ae_siteShift_int_eq_inducedMap`), where `r`, `r⁻` are the first return times of `T`, `R` to `Xint`; they are `𝐐₀`-null-measurable
because `T`, `R` are a.e. measurable and preserve `𝐐₀` and `Xint` is null-measurable (`measure_palmIntPlus_diff_palmIntPlusRec`). Each `z ↦ x_n(z)`
is a.e. measurable, as in the proof that `T` is a.e. measurable (`{x_1 = a}` is Borel on `𝒳'`), with `x_{n+1} = x_1 + x_n ∘ T`. So
`z ↦ y_{±1}(z)` is a.e. measurable with countable range. `φ` and `ψ` are countable piecewise combinations of the maps
`z ↦ B_{z.2 ±}^{z.1}(0, v)` and `z ↦ B_{z.2 ±}^{z.1}(v, 0)` (`v ∈ ℤ²`), which are a.e. measurable for the restriction of
`𝐐₀` to `Xint` by `measurable_oneSided_joint`, because a.e. `z` there has `z.1 ∈ E` (as `π_Ω # 𝐐₀ ≪ P`) and `z.2 ∈ D ∩ int(J)` (bigeodesic slopes are smooth). -/
theorem aemeasurable_phi_phiBack (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ)
    (hH₀ : 1 ≤ H₀) (hA : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (hQ₀ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    {Y : Config → Slope → ℤ → Vertex}
    (hY : IsIntSiteData μ C J t₀ (H₀ : ℝ) (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) Y)
    (φ ψ : Config × Slope → ℝ)
    (hφ : ∀ z : Config × Slope,
      φ z = O.Bp z.2 z.1 0 (Y z.1 z.2 1) - O.Bm z.2 z.1 0 (Y z.1 z.2 1))
    (hψ : ∀ z : Config × Slope,
      ψ z = O.Bp z.2 z.1 (Y z.1 z.2 (-1)) 0 - O.Bm z.2 z.1 (Y z.1 z.2 (-1)) 0) :
    AEMeasurable φ (Q₀.restrict (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R)) ∧
      AEMeasurable ψ (Q₀.restrict (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R)) := by
  exact Wired.F875 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hY φ ψ hφ hψ

/-- **On `E₀` the jumps vanish**. For the Palm data, `Xint`, `Y`, `φ` as in `ae_phi_nonneg_cocycle`: `𝐐₀`-almost every `z ∈ Xint` such that `∑_m φ(T_int^m z) < ∞` (the set `E₀`, summability of the nonnegative series) has `B_{ρ+}(0, y_m) = B_{ρ-}(0, y_m)` for all `m ∈ ℕ`.
Uses: `siteShift_int_eq_inducedMap_measurePreserving` (`T_int` is a.e. Borel and preserves `𝐐₀|_{Xint}`), `ae_phi_nonneg_cocycle`, the finiteness of `𝐐₀`, `measure_palmIntPlus_diff_palmIntPlusRec`, `aemeasurable_phi_phiBack` (`φ` is a.e. Borel), `MeasureTheory.Conservative.ae_mem_imp_frequently_image_mem`, `MeasureTheory.MeasurePreserving.conservative` (Poincaré recurrence). Proof: `E₀` is `T_int`-invariant and
(a.e.) Borel (`T_int` is a.e. Borel, `siteShift_int_eq_inducedMap_measurePreserving`, and `φ` is a.e. Borel, `aemeasurable_phi_phiBack`; summability of `φ ∘ T_int^m` is a countable condition); `T_int` is conservative on the finite measure space `(E₀, 𝐐₀)` (apply `MeasurePreserving.conservative` to a measurable
version of `T_int` that equals it a.e. and has a.e. equal iterates, as in the proof of `siteShift_int_eq_inducedMap_measurePreserving`). For `c > 0` the set `{z ∈ E₀ : φ(z) ≥ c}` returns to itself infinitely often, which contradicts `∑_m φ(T_int^m z) < ∞` unless it is null; so `φ = 0` a.e. on `E₀`. Hence `φ(T_int^m z) = 0`
for all `m`, a.e. on `E₀` (the invariance of `E₀` and of `𝐐₀`), and `B_{ρ+}(0, y_m) - B_{ρ-}(0, y_m) = ∑_{i<m} φ(T_int^i z) = 0` by `ae_phi_nonneg_cocycle`. -/
theorem ae_jump_eq_zero_of_summable (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ)
    (hH₀ : 1 ≤ H₀) (hA : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (hQ₀ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    {Y : Config → Slope → ℤ → Vertex}
    (hY : IsIntSiteData μ C J t₀ (H₀ : ℝ) (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) Y)
    (φ : Config × Slope → ℝ)
    (hφ : ∀ z : Config × Slope,
      φ z = O.Bp z.2 z.1 0 (Y z.1 z.2 1) - O.Bm z.2 z.1 0 (Y z.1 z.2 1)) :
    ∀ᵐ z ∂Q₀, z ∈ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R →
      Summable (fun m : ℕ => φ ((siteShift Y)^[m] z)) →
        ∀ m : ℕ, O.Bp z.2 z.1 0 (Y z.1 z.2 (m : ℤ)) = O.Bm z.2 z.1 0 (Y z.1 z.2 (m : ℤ)) := by
  exact Wired.F549 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hY φ hφ

/-- **Zero jumps force tightness along `G_{ρ±}(0)`**. Almost surely, for every `H₁ ≥ 1` with `H_J(0; ω) ≤ H₁` and every `ρ ∈ D ∩ int(J)`: (1) if `y_m` (`m ∈ ℕ`) are points of the horizontal line `x₂ = 0` with
`(y_m)₁ ≥ ℓ(H₁)`, `H_J(y_m; ω) ≤ H₁`, `(y_m)₁ → +∞` and `B_{ρ+}(0, y_m) = B_{ρ-}(0, y_m)` for all `m`, then `B_{ρ-}(0, z) = T(0, z) = B_{ρ+}(0, z)` for every vertex `z` of `G_{ρ+}(0)`; (2) if `w_m` are points of the line with `(w_m)₁ ≤ -ℓ(H₁)`,
`H_J(w_m; ω) ≤ H₁`, `(w_m)₁ → -∞` and `B_{ρ+}(w_m, 0) = B_{ρ-}(w_m, 0)` for all `m`, then `B_{ρ+}(0, z) = T(0, z) = B_{ρ-}(0, z)` for every vertex `z` of `G_{ρ-}(0)`. Uses: `ae_jumpLowerDefect` (`B_{ρ+}(x, y) - B_{ρ-}(x, y) ≥ max(d_{B_{ρ-}}(x, z^+(x, y)), d_{B_{ρ+}}(y, z^-(x, y))) ≥ 0`),
`oneSided_isCalibratedGraph` (`G_{ρ±}(0)` is `B_{ρ±}`-tight: `B_{ρ±}(0, z) = T(0, z)` on its own ray; the cocycles are dominated by `T`), `hP.noTies`. Proof: (1) by `ae_jumpLowerDefect` at `(x, y) = (0, y_m)` the jump `0` gives `d_{B_{ρ-}}(0, z^+(0, y_m)) = 0` where `z^+(0, y_m)` is the first vertex of `G_{ρ+}(0)` of height `≥ ½ s_J (y_m)₁ - H₁ → ∞`, so
`z^+(0, y_m)` is `G_{ρ+}(0)_{k_m}` with `k_m → ∞` (the height changes by at most `1` per step). The defect `n ↦ d_{B_{ρ-}}(0, G_{ρ+}(0)_n) = T(0, G_n) - B_{ρ-}(0, G_n)` is nondecreasing along a geodesic ray (`B_{ρ-}(G_n, G_{n+1}) ≤ T(G_n, G_{n+1})` and `T(0, G_{n+1}) = T(0, G_n) + T(G_n, G_{n+1})`) and `≥ 0`;
vanishing at `k_m → ∞` gives `d_{B_{ρ-}}(0, G_n) = 0` for all `n`, i.e. `B_{ρ-}(0, G_n) = T(0, G_n) = B_{ρ+}(0, G_n)` (the second by `oneSided_isCalibratedGraph`). (2) The same with `x = w_m`, `y = 0` and the second term `d_{B_{ρ+}}(0, z^-(w_m, 0))` along `G_{ρ-}(0)`. -/
theorem ae_tight_along_oneSided_of_zero_jumps (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {O : OneSided} (hO : IsOneSided P μ Q J C O) :
    ∀ᵐ ω ∂P, ∀ H₁ : ℕ, 1 ≤ H₁ → coneHeight C J ω 0 ≤ ((H₁ : ℝ) : EReal) →
      ∀ ρ ∈ slopeSet P ∩ J.int μ,
        (∀ y : ℕ → Vertex, (∀ m, (y m).2 = 0 ∧ (ell (H₁ : ℝ) : ℤ) ≤ (y m).1 ∧
            coneHeight C J ω (y m) ≤ ((H₁ : ℝ) : EReal)) →
          Tendsto (fun m => (y m).1) atTop atTop →
          (∀ m, O.Bp ρ ω 0 (y m) = O.Bm ρ ω 0 (y m)) →
            ∀ n : ℕ, O.Bm ρ ω 0 (O.Gp ρ ω 0 n) = (passageTime ω 0 (O.Gp ρ ω 0 n) : ℝ) ∧
              O.Bp ρ ω 0 (O.Gp ρ ω 0 n) = (passageTime ω 0 (O.Gp ρ ω 0 n) : ℝ)) ∧
        (∀ w : ℕ → Vertex, (∀ m, (w m).2 = 0 ∧ (w m).1 ≤ -(ell (H₁ : ℝ) : ℤ) ∧
            coneHeight C J ω (w m) ≤ ((H₁ : ℝ) : EReal)) →
          Tendsto (fun m => (w m).1) atTop atBot →
          (∀ m, O.Bp ρ ω (w m) 0 = O.Bm ρ ω (w m) 0) →
            ∀ n : ℕ, O.Bp ρ ω 0 (O.Gm ρ ω 0 n) = (passageTime ω 0 (O.Gm ρ ω 0 n) : ℝ) ∧
              O.Bm ρ ω 0 (O.Gm ρ ω 0 n) = (passageTime ω 0 (O.Gm ρ ω 0 n) : ℝ)) := by
  exact Wired.F550 P hP hμ hQ hC hJ hO

/-- **The bin and the prefix**. Almost surely, for every `ρ ∈ D ∩ int(J)` and every bigeodesic `q₀ ∈ Qbi_{0,int(J)}(ω)` with `q₀⁺` linear to `ρ` and `q₀⁺ ∉ {G_{ρ+}(0), G_{ρ-}(0)}`, there are a rational bin `I₀ = (α₀, β₀)_J` with
`Sbi(0; ω) ∩ I₀ = {ρ}` and `k₀ ≥ 1` (the prefix `P_* = q₀⁺[0, k₀]`, strictly past the forks of `q₀⁺` with `G_{ρ±}(0)`) such that every `q ∈ Qbi_{0,I₀,P_*}(ω)` has: `q⁺` linear to `ρ`, `G_{ρ+}(0) ≺ q⁺ ≺ G_{ρ-}(0)` in the cut order (`cutLT`), and `q_j ∉ V(G_{ρ+}(0)) ∪ V(G_{ρ-}(0))` for `j ≥ k₀` (`q⁺[k₀, ∞)` avoids both
rays). Uses: `ae_finite_slopesThroughEdge`, `ae_finite_bigeoSlopes_inter_int` (`Sbi(0; ω) ∩ int(J)` finite), `⋂ (q₁, q₂)_J ∩ D = {ρ}` (bins shrinking to `ρ`), `oneSided_eq_min_max_labelRays` (`G_{ρ±}(0)` are the min and max of `𝓘_ρ(0)`), `cutLE_iff_label_mem_closedBin`, `accumulation_sets`, `chartR_strictMonoOn`, `hP.noTies` (unique finite geodesics). Proof: as in `ae_exists_sites_bin_prefix`: the finite set `Sbi(0; ω) ∩ int(J)`
contains `ρ`; `ρ ∈ D_sm` (bigeodesic slopes are smooth) is accumulated from both sides in `Q ∩ J` (`accumulation_sets`) and `r` is injective (`chartR_strictMonoOn`), so rational `α₀, β₀` with `r(α₀) < r(ρ) < r(β₀)` isolate `ρ`. Let `k₀` exceed the first indices at which `q₀⁺` differs from `G_{ρ+}(0)` and from `G_{ρ-}(0)` (distinct rays from `0`). For `q ∈ Qbi_{0,I₀,P_*}(ω)`, `ρ(q⁺) ∈ Sbi(0; ω) ∩ I₀ = {ρ}`;
`q⁺ ∈ 𝓘_ρ(0) = [G_{ρ+}(0), G_{ρ-}(0)]` (`oneSided_eq_min_max_labelRays`, `cutLE_iff_label_mem_closedBin`) and `q⁺ ≠ G_{ρ±}(0)` (the prefix `P_*` differs from theirs), so the order relations are strict (distinct rays from one root have distinct ends, by unique geodesics). If `q_j = G_{ρ±}(0)_i` with `j ≥ k₀` then the unique geodesics from `0` coincide, `q⁺[0, j] = G_{ρ±}(0)[0, i]` with `i = j`, contradicting that the prefixes of length `k₀` differ. -/
theorem ae_exists_bin_prefix_of_mem_palmIntPlus (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {O : OneSided} (hO : IsOneSided P μ Q J C O) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ q₀ ∈ Qbi₀ ω 0 (J.int μ),
      BusemannLinearTo ω (fun n : ℕ => q₀ n) ρ →
      (fun n : ℕ => q₀ n) ∉ ({O.Gp ρ ω 0, O.Gm ρ ω 0} : Set Ray) →
        ∃ (α₀ β₀ : Slope) (k₀ : ℕ), IsRationalBin μ Q J α₀ β₀ ∧
          bigeoSlopes ω 0 ∩ J.openBin μ α₀ β₀ = {ρ} ∧ 1 ≤ k₀ ∧
          ∀ q ∈ Qbi ω 0 (J.openBin μ α₀ β₀) (PartD.pathPrefix (fun n : ℕ => q₀ n) k₀),
            BusemannLinearTo ω (fun n : ℕ => q n) ρ ∧
            cutLT C J ω 0 (O.Gp ρ ω 0) (fun n : ℕ => q n) ∧
            cutLT C J ω 0 (fun n : ℕ => q n) (O.Gm ρ ω 0) ∧
            ∀ j i : ℕ, k₀ ≤ j → q j ≠ O.Gp ρ ω 0 i ∧ q j ≠ O.Gm ρ ω 0 i := by
  exact Wired.F551 P hP hμ hQ hC hJ hO

/-- **`B_{-ρ_ℓ}(0, z) < T(0, z)` along rays of slope `ρ`**. Almost surely, for every `ρ ∈ D ∩ int(J)` and every ray `g` from `0` that is linear to `ρ` (`g ∈ 𝓘_ρ(0)`, `labelRays`), there is `R₀` such that
`B_{-ρ_ℓ}(0, g_n) < T(0, g_n)` for all `n ≥ R₀` (`B_{-ρ_ℓ} = C.B (-J.ρl)`, the Busemann function of `G_{-ρ_ℓ}`). Uses: `hJ` (C1: the contact directions `⋃_{ρ ∈ J} S_ρ` lie in an open arc of width `< 20°` inside `{d₂ > 2 s_J |d₁|}`), `hC` (`B_{-ρ_ℓ}(0, z) = -ρ_ℓ(z) + o(|z|)`, `IsCanon`),
the shape theorem (`T(0, z) = μ(z) + o(|z|)`), `hμ`. Proof: `Dir(g) ⊆ S_ρ` (`BusemannLinearTo`) lies in the cone `{d₂ > 2 s_J |d₁|}` (C1), while `S_{-ρ_ℓ} = -S_{ρ_ℓ}` lies in `{d₂ < -2 s_J |d₁|}` (C1), so `-ρ_ℓ(u) < μ(u)` for `u ∈ S_ρ` (equality `-ρ_ℓ(u) = μ(u)` would put `u ∈ S_{-ρ_ℓ}`), uniformly on the compact `S_ρ`: `μ(u) + ρ_ℓ(u) ≥ c > 0`.
Then `T(0, g_n) - B_{-ρ_ℓ}(0, g_n) = (μ(g_n) + ρ_ℓ(g_n)) + o(|g_n|) ≥ c |g_n|/2 > 0` for large `n`, since `|g_n| → ∞` and `g_n/|g_n|` accumulates only in `S_ρ`. -/
theorem ae_busemann_neg_lt_passageTime (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ g ∈ labelRays ω 0 ρ,
      ∃ R₀ : ℕ, ∀ n : ℕ, R₀ ≤ n → C.B (-J.ρl) ω 0 (g n) < (passageTime ω 0 (g n) : ℝ) := by
  exact Wired.F552 P hP hμ hQ hC hJ

/-- **Four-end nonalternation**. Almost surely, for every `ρ ∈ D_sm ∩ int(J)`, every ray `g` from `0` linear to `ρ`, and every vertex `z` with `B_{ρ+}(0, z) = T(0, z)`, `B_{ρ-}(0, z) = T(0, z)` and `B_{-ρ_ℓ}(0, z) < T(0, z)`: the Busemann function `B` of `g` satisfies
`B(0, z) = T(0, z)`. Uses: `AhlbergHoffman.A2.PartA.not_busemann_alternate` (four rays with ends in ccw cyclic order cannot have Busemann values strictly alternating across a threshold), `cutLE_iff_label_mem_closedBin`, `cutOrder_chain`, `accumulation_sets` (the approximants), `ae_tendsto_canonicalRays_oneSided`, `ae_tendsto_canonicalCocycles_oneSided` (`B_{ρ±}(0, z) = lim B_{q}(0, z)` along `Q ∩ J`),
the shrinking of bins to `ρ` (`⋂ (q₁, q₂)_J ∩ D = {ρ}`), `hC` (`C.B q` is the Busemann function of `C.G q ω 0`, `IsCanon`), `AhlbergHoffman.A2.PartA.endsCCW_or_endsCCW`. Proof: `ρ ∈ D_acc^- ∩ D_acc^+` (`accumulation_sets`, as `D_sm ∩ int(J) ⊆ D_acc^- ∩ D_acc^+`), so there are `q₁, q₂ ∈ Q ∩ J`, `r(q₁) < r(ρ) < r(q₂)`, arbitrarily close to `r(ρ)`. The label characterization of the cut order (`cutLE_iff_label_mem_closedBin`) gives
`G_{q₂}(0) ≺ g ≺ G_{q₁}(0)` (the slope `ρ` of `g` lies strictly inside `(q₁, q₂)_J`, `ρ ∉ Q`), and `G_{q₁}(0) ≺ G_{-ρ_ℓ}(0)` by the cut-order chain (`cutOrder_chain`): the four ends `G_{q₂}(0), g, G_{q₁}(0), G_{-ρ_ℓ}(0)` are in strict counterclockwise cyclic order. With the honest Busemann functions `B_{q₂}(0, z), B, B_{q₁}(0, z), B_{-ρ_ℓ}(0, z)`, `not_busemann_alternate` (threshold `s` between `max(B(0, z), B_{-ρ_ℓ}(0, z))` and `min(B_{q₁}(0, z), B_{q₂}(0, z))`,
reading the alternation `high, low, high, low` cyclically) gives `max(B(0, z), B_{-ρ_ℓ}(0, z)) ≥ min(B_{q₁}(0, z), B_{q₂}(0, z))`. As `q_i → ρ`, `B_{q₂}(0, z) → B_{ρ+}(0, z) = T(0, z)` and `B_{q₁}(0, z) → B_{ρ-}(0, z) = T(0, z)`; since `B_{-ρ_ℓ}(0, z) < T(0, z)` this forces `B(0, z) ≥ T(0, z)`, and `B(0, z) ≤ T(0, z)` always (domination). -/
theorem busemann_eq_passageTime_of_four_end (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {O : OneSided} (hO : IsOneSided P μ Q J C O) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ smoothSlopes μ (slopeSet P) Q ∩ J.int μ, ∀ g ∈ rays ω 0,
      BusemannLinearTo ω g ρ → ∀ z : Vertex,
        O.Bp ρ ω 0 z = (passageTime ω 0 z : ℝ) → O.Bm ρ ω 0 z = (passageTime ω 0 z : ℝ) →
        C.B (-J.ρl) ω 0 z < (passageTime ω 0 z : ℝ) →
          ∀ B : Vertex → Vertex → ℝ, IsBusemann ω g B → B 0 z = (passageTime ω 0 z : ℝ) := by
  exact Wired.F553 P hP hμ hQ hC hJ hO

/-- **Zero detour cost**. Let `g` be `G_{ρ+}(0)` or `G_{ρ-}(0)` for some `ρ ∈ D ∩ int(J)`, `P_*` a finite list with `|P_*| ≥ 1` whose prefix differs from the prefix of `g` of the same length, and `q` a bigeodesic with `q ∈ Qbi_{0,I,P_*}(ω)` (`I` any slope set) such that
the Busemann function `B_{q⁺}` satisfies `B_{q⁺}(0, g_n) = T(0, g_n)` for all large `n`. Then, almost surely, `Δ_∞^{+,k₀}(q; ω) = 0` (`k₀ = |P_*|`, `detourInfty`). Uses: the basic properties of the detour cost (`Δ_{m,k₀} ≥ 0`, and `Δ_{m,k₀}` increases to `Δ_∞`), `hP.noTies`, the shape theorem (unique finite geodesics, loop erasure `SimpleGraph.Walk.bypass`).
Proof: fix `m > k₀`, `ε > 0`. Let `z = g_R`, `R > m + 10`, large enough that `B_{q⁺}(0, z) = T(0, z)`, i.e. `lim_k (T(0, z) + T(z, q_k) - T(0, q_k)) = 0`. `z ∉ V(q⁺[0, m])` (a common vertex `q_j = g_R`, `j ≤ m`, would force `q⁺[0, j] = g[0, R]` by uniqueness of the geodesic from `0`, so `j = R > m`). The geodesic `G(z, q_k)` avoids `V(q⁺[0, m])` for large `k`: otherwise a fixed
`u_* ∈ V(q⁺[0, m])` lies on `G(z, q_{k_j})` for infinitely many `k_j`, giving `T(0, z) + T(z, u_*) - T(0, u_*) = 0`, so `z ∈ G(0, u_*) = q⁺[0, u_*] ⊆ q⁺[0, m]` (unique geodesic), contradiction. The loop erasure `π_k` of `g[0, z] ∪ G(z, q_k)` is a simple path from `0` to `q_k` avoiding `E(q⁺[k₀, m])` (the prefixes of `q⁺` and `g` of length `k₀` differ, so
by unique geodesics `V(g) ∩ V(q⁺[k₀, ∞)) = ∅`, and `G(z, q_k)` avoids `V(q⁺[0, m])`) with `T(π_k) - T(q[0, k]) ≤ T(0, z) + T(z, q_k) - T(0, q_k) → 0`. Hence `Δ_{m,k₀}(q; ω) ≤ 0`, so `= 0` by nonnegativity, for all `m > k₀`, and `Δ_∞ = sup_m Δ_{m,k₀} = 0`. -/
theorem detourInfty_eq_zero_of_tight (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ (I : Set Slope) (Pstar : List Vertex) (g : Ray),
      (g = O.Gp ρ ω 0 ∨ g = O.Gm ρ ω 0) → 1 ≤ Pstar.length →
      Pstar ≠ PartD.pathPrefix g Pstar.length →
        ∀ (q : ℤ → Vertex) (hq : q ∈ Qbi ω 0 I Pstar),
          (∃ R₀ : ℕ, ∀ n : ℕ, R₀ ≤ n → ∀ B : Vertex → Vertex → ℝ,
            IsBusemann ω (fun k : ℕ => q k) B → B 0 (g n) = (passageTime ω 0 (g n) : ℝ)) →
            detourInfty ω q (Qbi.isBigeodesic hq) Pstar.length = 0 := by
  exact Wired.F554 P hP hμ hQ hC hJ hO

/-- **`𝐐₀(E₀) = 0`**. For the Palm data, `Xint`, `Y`, `φ` as in `ae_phi_nonneg_cocycle`: `𝐐₀{z ∈ Xint : ∑_m φ(T_int^m z) < ∞} = 0`. Uses: `ae_jump_eq_zero_of_summable`, `ae_phi_nonneg_cocycle`, `ae_isIntSiteEnumeration_of_mem_palmIntPlusRec`, `ae_tight_along_oneSided_of_zero_jumps`, `ae_exists_bin_prefix_of_mem_palmIntPlus`, `ae_busemann_neg_lt_passageTime`, `busemann_eq_passageTime_of_four_end`, `detourInfty_eq_zero_of_tight`, `oneSided_eq_min_max_labelRays` (`G_{ρ+}(0) ∈ 𝓘_ρ(0)`, for `ae_busemann_neg_lt_passageTime`), `measure_detourMax_mem_Ico_eq_zero` (`P(D_max^{+,k₀}(x; I₀, P_*; ω) ∈ [0, ∞)) = 0`), `π_Ω # 𝐐₀ ≪ P`, the basic properties of the detour cost. Proof: by `ae_jump_eq_zero_of_summable`, for `𝐐₀`-a.e. `z = (ω, ρ) ∈ E₀` the jumps `B_{ρ+}(0, y_m) = B_{ρ-}(0, y_m)` vanish for all `m`;
here `ω ∈ A_{H₀}(y_m)`, `y_m ∈ Λ_{H₀}` with `y_m → ∞` (`ae_isIntSiteEnumeration_of_mem_palmIntPlusRec`), and `H₁ := max(H₀, ⌈H_J(0; ω)⌉ + 1)` bounds the cone heights at `0`, `y_m`. `ae_tight_along_oneSided_of_zero_jumps` gives `B_{ρ±}(0, z) = T(0, z)` for `z ∈ V(G_{ρ+}(0))`; as `(ω, ρ) ∈ 𝒳_int^+` there is `q₀ ∈ Qbi_{0,int(J)}(ω)` of slope `ρ` with `q₀⁺ ∉ {G_{ρ±}(0)}` (definition of `palmIntPlus`), `ae_exists_bin_prefix_of_mem_palmIntPlus` gives `I₀, k₀, P_*`; `ae_busemann_neg_lt_passageTime` (for `g = G_{ρ+}(0)`, which lies in `𝓘_ρ(0)` by `oneSided_eq_min_max_labelRays`; `ρ ∈ D_sm` since `ρ ∈ Sbi(0; ω)`) and `busemann_eq_passageTime_of_four_end` give `B_{q⁺}(0, z) = T(0, z)` for remote `z ∈ V(G_{ρ+}(0))` and all `q ∈ Qbi_{0,I₀,P_*}(ω)`; `detourInfty_eq_zero_of_tight` gives `Δ_∞^{+,k₀}(q; ω) = 0` for all such `q`, so `D_max^{+,k₀}(0; I₀, P_*; ω) = 0 ∈ [0, ∞)`. The triples `(I₀, k₀, P_*)` range over a countable set, so `E₀ ⊆ (null) ∪ ⋃_{tuples} π_Ω⁻¹ {ω : D_max^{tuple}(ω) ∈ [0, ∞)}`;
each of these `P`-null sets (`measure_detourMax_mem_Ico_eq_zero`) has `𝐐₀`-null preimage (`π_Ω # 𝐐₀ ≪ P`), and the countable union is null. -/
theorem measure_summable_set_eq_zero (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {O : OneSided} (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ)
    (H₀ : ℕ) (hH₀ : 1 ≤ H₀) (hA : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (hQ₀ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    {Y : Config → Slope → ℤ → Vertex}
    (hY : IsIntSiteData μ C J t₀ (H₀ : ℝ) (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) Y)
    (φ : Config × Slope → ℝ)
    (hφ : ∀ z : Config × Slope,
      φ z = O.Bp z.2 z.1 0 (Y z.1 z.2 1) - O.Bm z.2 z.1 0 (Y z.1 z.2 1)) :
    Q₀ {z | z ∈ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R ∧
      Summable (fun m : ℕ => φ ((siteShift Y)^[m] z))} = 0 := by
  exact Wired.F555 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hY φ hφ

/-- **`ψ ≥ 0` and the cocycle identity along `T_int⁻¹`**, the backward mirror of `ae_phi_nonneg_cocycle`. For the Palm data, `Xint`, sites `Y`
and `ψ(ω, ρ) = B_{ρ+}(y_{-1}, 0) - B_{ρ-}(y_{-1}, 0)` (`hψ`): almost surely, for every `ρ` with `(ω, ρ) ∈ Xint`, `ψ(ω, ρ) ≥ 0`
and for every `M ∈ ℕ`, `B_{ρ+}(y_{-M}, 0) - B_{ρ-}(y_{-M}, 0) = ∑_{m<M} ψ(T_int^{-m}(ω, ρ))`, with `T_int⁻¹(ω, ρ) = (θ_{y_{-1}}
ω, ρ)`. Uses: `ae_isIntSiteEnumeration_of_mem_palmIntPlusRec` (sites, shift formula), the covariance of `B_{ρ±}`, `ae_jumpLowerDefect` (at `(y_{-1},
0)`: `y_{-1}, 0 ∈ S(ρ; ω)`, `ω ∈ A_{H₀}(y_{-1}) ∩ A_{H₀}(0)`, `(0 - y_{-1})₁ ≥ ℓ(H₀)` as distinct points of `Λ_{H₀}`), `ρ ∈
D` for the slopes of `Xint` (bigeodesic slopes are smooth), which `ae_jumpLowerDefect` needs, `oneSided_isCalibratedGraph` (`IsCocycle`: additivity of `B_{ρ±}`). Proof: as for `ae_phi_nonneg_cocycle`. By `ae_isIntSiteEnumeration_of_mem_palmIntPlusRec`, `T_int^{-m}(ω, ρ) =
(θ_{y_{-m}} ω, ρ)` (induction with the shift formula `y_k(θ_{y_{-m}} ω) = y_{k-m} - y_{-m}`), and `ψ(θ_{y_{-m}} ω, ρ) = (B_{ρ+}
- B_{ρ-})^{θ_{y_{-m}} ω}(y_{-m-1} - y_{-m}, 0) = (B_{ρ+} - B_{ρ-})^ω(y_{-m-1}, y_{-m})` by the covariance of `B_{ρ±}`; the sum over `m < M` telescopes
by additivity to `(B_{ρ+} - B_{ρ-})(y_{-M}, y_0)` with `y_0 = 0`. Nonnegativity of `ψ` is `ae_jumpLowerDefect`. -/
theorem ae_phiBack_nonneg_cocycle (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ)
    (hH₀ : 1 ≤ H₀) {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Y : Config → Slope → ℤ → Vertex}
    (hY : IsIntSiteData μ C J t₀ (H₀ : ℝ) (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) Y)
    (ψ : Config × Slope → ℝ)
    (hψ : ∀ z : Config × Slope,
      ψ z = O.Bp z.2 z.1 (Y z.1 z.2 (-1)) 0 - O.Bm z.2 z.1 (Y z.1 z.2 (-1)) 0) :
    ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R →
      0 ≤ ψ (ω, ρ) ∧ ∀ M : ℕ,
        O.Bp ρ ω (Y ω ρ (-(M : ℤ))) 0 - O.Bm ρ ω (Y ω ρ (-(M : ℤ))) 0 =
          ∑ m ∈ Finset.range M,
            ψ ((fun z : Config × Slope => (latticeShift (Y z.1 z.2 (-1)) z.1, z.2))^[m] (ω, ρ)) := by
  exact Wired.F872 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hY ψ hψ

/-- **On `E₀⁻` the backward jumps vanish**, the
backward mirror of `ae_jump_eq_zero_of_summable`. For the Palm data, `Xint`, `Y`, `ψ` as in `ae_phiBack_nonneg_cocycle`:
`𝐐₀`-almost every `z ∈ Xint` such that `∑_m ψ(T_int^{-m} z) < ∞` (the set `E₀⁻`) has `B_{ρ+}(y_{-m}, 0) = B_{ρ-}(y_{-m}, 0)`
for all `m ∈ ℕ`. Uses: `siteShift_int_eq_inducedMap_measurePreserving` (its backward conjuncts: `T_int⁻¹` is `𝐐₀|_{Xint}`-a.e. measurable and preserves
`𝐐₀|_{Xint}`), `ae_phiBack_nonneg_cocycle`, the finiteness of `𝐐₀` and `π_Ω # 𝐐₀ ≪ P`, `measure_palmIntPlus_diff_palmIntPlusRec`, `aemeasurable_phi_phiBack` (`ψ` is a.e. Borel), `MeasureTheory.Conservative.ae_mem_imp_frequently_image_mem`,
`MeasureTheory.MeasurePreserving.conservative` (Poincaré recurrence). Proof: as for `ae_jump_eq_zero_of_summable` with `T_int⁻¹` in place of `T_int`.
`E₀⁻` is `T_int⁻¹`-invariant and a.e. Borel (`T_int⁻¹` and `ψ` are a.e. Borel, `siteShift_int_eq_inducedMap_measurePreserving` and `aemeasurable_phi_phiBack`); apply `MeasurePreserving.conservative` to a measurable version of `T_int⁻¹` that
equals it `𝐐₀|_{Xint}`-a.e. and has a.e. equal iterates (as in the proof of `siteShift_int_eq_inducedMap_measurePreserving`). For `c > 0` the set `{z ∈ E₀⁻ : ψ(z) ≥ c}`
returns to itself infinitely often, which contradicts summability unless it is null; so `ψ ∘ T_int^{-m} = 0` a.e. on `E₀⁻` for
every `m`, and the backward jumps `∑_{i<m} ψ(T_int^{-i} z)` vanish by `ae_phiBack_nonneg_cocycle` (moved from `P` to `𝐐₀` by `π_Ω # 𝐐₀ ≪ P`). -/
theorem ae_backward_jump_eq_zero_of_summable (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {O : OneSided} (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ)
    (hH₀ : 1 ≤ H₀) (hA : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (hQ₀ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    {Y : Config → Slope → ℤ → Vertex}
    (hY : IsIntSiteData μ C J t₀ (H₀ : ℝ) (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) Y)
    (ψ : Config × Slope → ℝ)
    (hψ : ∀ z : Config × Slope,
      ψ z = O.Bp z.2 z.1 (Y z.1 z.2 (-1)) 0 - O.Bm z.2 z.1 (Y z.1 z.2 (-1)) 0) :
    ∀ᵐ z ∂Q₀, z ∈ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R →
      Summable (fun m : ℕ =>
        ψ ((fun z : Config × Slope => (latticeShift (Y z.1 z.2 (-1)) z.1, z.2))^[m] z)) →
        ∀ m : ℕ, O.Bp z.2 z.1 (Y z.1 z.2 (-(m : ℤ))) 0 = O.Bm z.2 z.1 (Y z.1 z.2 (-(m : ℤ))) 0 := by
  exact Wired.F873 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hY ψ hψ

/-- **`𝐐₀(E₀⁻) = 0`**, the backward mirror of
`measure_summable_set_eq_zero`. For the Palm data, `Xint`, `Y`, `ψ` as in `ae_phiBack_nonneg_cocycle`: `𝐐₀{z ∈ Xint : ∑_m
ψ(T_int^{-m} z) < ∞} = 0`. Uses: `ae_backward_jump_eq_zero_of_summable`, `ae_phiBack_nonneg_cocycle`, `ae_isIntSiteEnumeration_of_mem_palmIntPlusRec`, `ae_tight_along_oneSided_of_zero_jumps` (its clause (2)), `ae_exists_bin_prefix_of_mem_palmIntPlus`, `ae_busemann_neg_lt_passageTime`, `busemann_eq_passageTime_of_four_end`, `detourInfty_eq_zero_of_tight` (for `g = G_{ρ-}(0)`), `oneSided_eq_min_max_labelRays` (`G_{ρ-}(0) ∈ 𝓘_ρ(0)`, for `ae_busemann_neg_lt_passageTime`), `measure_detourMax_mem_Ico_eq_zero` (`P(D_max^{+,k₀}(x; I₀, P_*; ω) ∈ [0, ∞)) = 0`), `π_Ω # 𝐐₀ ≪ P`, the smoothness of bigeodesic slopes, the basic
properties of the detour cost. Proof: as for `measure_summable_set_eq_zero` with the roles of `G_{ρ+}(0)` and `G_{ρ-}(0)` exchanged. By `ae_backward_jump_eq_zero_of_summable`, for `𝐐₀`-a.e. `z = (ω, ρ) ∈ E₀⁻` the
backward jumps `B_{ρ+}(y_{-m}, 0) = B_{ρ-}(y_{-m}, 0)` vanish for every `m`, with `y_{-m} → -∞` (`ae_isIntSiteEnumeration_of_mem_palmIntPlusRec`). By `ae_tight_along_oneSided_of_zero_jumps` (2) (the
second term `d_{B_{ρ+}}(y, z^-)` of the lower bound on the jump in `ae_jumpLowerDefect`), `B_{ρ±}(0, z) = T(0, z)` for `z ∈ V(G_{ρ-}(0))`. As `(ω, ρ) ∈
𝒳_int^+` there is `q₀ ∈ Qbi_{0,int(J)}(ω)` of slope `ρ` with `q₀⁺ ∉ {G_{ρ±}(0)}` (definition of `palmIntPlus`); `ae_exists_bin_prefix_of_mem_palmIntPlus` gives
`I₀, k₀, P_*` (the prefix past the forks of `q₀⁺` with `G_{ρ-}(0)`). `ae_busemann_neg_lt_passageTime` and `busemann_eq_passageTime_of_four_end` are stated for every ray linear to `ρ` and
every `z` with `B_{ρ±}(0, z) = T(0, z)`, so with `g = G_{ρ-}(0)` (which lies in `𝓘_ρ(0)` by `oneSided_eq_min_max_labelRays`) they give `B_{q⁺}(0, z) = T(0, z)` for remote `z ∈
V(G_{ρ-}(0))` and every `q ∈ Qbi_{0,I₀,P_*}(ω)`; `detourInfty_eq_zero_of_tight` with `g = G_{ρ-}(0)` gives `Δ_∞^{+,k₀}(q; ω) = 0`, so
`D_max^{+,k₀}(0; I₀, P_*; ω) = 0 ∈ [0, ∞)`. The tuples range over a countable set, each `P`-null set of `measure_detourMax_mem_Ico_eq_zero` has `𝐐₀`-null
preimage (`π_Ω # 𝐐₀ ≪ P`), and the countable union is null. -/
theorem measure_summable_backward_set_eq_zero (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {O : OneSided} (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ)
    (H₀ : ℕ) (hH₀ : 1 ≤ H₀) (hA : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (hQ₀ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    {Y : Config → Slope → ℤ → Vertex}
    (hY : IsIntSiteData μ C J t₀ (H₀ : ℝ) (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) Y)
    (ψ : Config × Slope → ℝ)
    (hψ : ∀ z : Config × Slope,
      ψ z = O.Bp z.2 z.1 (Y z.1 z.2 (-1)) 0 - O.Bm z.2 z.1 (Y z.1 z.2 (-1)) 0) :
    Q₀ {z | z ∈ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R ∧
      Summable (fun m : ℕ =>
        ψ ((fun z : Config × Slope => (latticeShift (Y z.1 z.2 (-1)) z.1, z.2))^[m] z))} = 0 := by
  exact Wired.F874 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hY ψ hψ

/-- **Divergence of the backward jumps**. For the
Palm data, `Xint`, `Y`: `𝐐₀`-almost every `z = (ω, ρ) ∈ Xint` has `B_{ρ+}(y_{-m}, 0) - B_{ρ-}(y_{-m}, 0) → +∞` as `m → +∞`.
This assembles the backward results `ae_phiBack_nonneg_cocycle`, `ae_backward_jump_eq_zero_of_summable`, `measure_summable_backward_set_eq_zero` (the
backward case is not a lattice symmetry of the forward one). Uses: `ae_phiBack_nonneg_cocycle`, `measure_summable_backward_set_eq_zero`, `π_Ω # 𝐐₀ ≪ P`, `ae_isIntSiteEnumeration_of_mem_palmIntPlusRec`, `hP.ergodic.1` (translation invariance).
Proof: let `ψ(z) = B_{ρ+}(y_{-1}, 0) - B_{ρ-}(y_{-1}, 0)`. Every term `ψ(T_int^{-m} z)` is nonnegative. By `ae_isIntSiteEnumeration_of_mem_palmIntPlusRec` and
`latticeShift_latticeShift`, `T_int^{-m}(ω, ρ) = (θ_{y_{-m}} ω, ρ) ∈ Xint` (induction with the shift formula). `P`-a.e. `ω` has
all its lattice translates in the full event of `ae_phiBack_nonneg_cocycle` (`ae_all_iff.2 fun u => (hP.ergodic.1 u).quasiMeasurePreserving.ae h`,
as in `PartD.endpoints_ae_forall_latticeShift`), so `ae_phiBack_nonneg_cocycle` at `θ_{y_{-m}} ω` applies. Off the `𝐐₀`-null set of `measure_summable_backward_set_eq_zero` the series
`∑_m ψ(T_int^{-m} z)` is therefore a non-summable series of nonnegative terms (all statements moved from `P` to `𝐐₀` by
`π_Ω # 𝐐₀ ≪ P`). So its partial sums, which are `B_{ρ+}(y_{-M}, 0) - B_{ρ-}(y_{-M}, 0)` (`ae_phiBack_nonneg_cocycle`), tend to `+∞`
(`not_summable_iff_tendsto_nat_atTop_of_nonneg`). -/
theorem ae_tendsto_backward_jumps (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ)
    (hH₀ : 1 ≤ H₀) (hA : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (hQ₀ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    {Y : Config → Slope → ℤ → Vertex}
    (hY : IsIntSiteData μ C J t₀ (H₀ : ℝ) (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) Y) :
    ∀ᵐ z ∂Q₀, z ∈ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R →
      Tendsto (fun m : ℕ => O.Bp z.2 z.1 (Y z.1 z.2 (-(m : ℤ))) 0 -
        O.Bm z.2 z.1 (Y z.1 z.2 (-(m : ℤ))) 0) atTop atTop := by
  exact Wired.F556 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hY

/-- **Divergence of the horizontal Busemann jumps along `S_int(ρ)`**. For the Palm data (`H₀ ∈ ℕ`, `H₀ ≥ 1`, `P(A_{H₀}(0)) > 0`, `X`, `R`, `Q₀`), `Xint = palmIntPlusRec …` (the recurrent restriction of `𝒳_int^+`) and sites `Y`: for `𝐐₀`-a.e. `(ω, ρ) ∈ Xint`,
`B_{ρ+}(0, y_m) - B_{ρ-}(0, y_m) → +∞` and `B_{ρ+}(y_{-m}, 0) - B_{ρ-}(y_{-m}, 0) → +∞` as `m → +∞`. Uses: `measure_summable_set_eq_zero`, `ae_phi_nonneg_cocycle`, `ae_tendsto_backward_jumps`, `π_Ω # Q₀ ≪ P` (which moves the `P`-almost-sure `ae_phi_nonneg_cocycle` to `𝐐₀`), `ae_isIntSiteEnumeration_of_mem_palmIntPlusRec`,
`hP.ergodic.1`. Proof: by `measure_summable_set_eq_zero`, `𝐐₀`-a.e. `z ∈ Xint` has `∑_m φ(T_int^m z) = ∞`, with `φ(T_int^m z) ≥ 0` for every `m`
(`ae_phi_nonneg_cocycle` at `θ_{y_m} ω`: `T_int^m(ω, ρ) = (θ_{y_m} ω, ρ) ∈ Xint` by `ae_isIntSiteEnumeration_of_mem_palmIntPlusRec`, and `P`-a.e. `ω` has all its lattice translates
in the full event of `ae_phi_nonneg_cocycle` by `hP.ergodic.1`), and by `ae_phi_nonneg_cocycle` the partial sums are `B_{ρ+}(0, y_M) - B_{ρ-}(0, y_M)`, which are nondecreasing
(nonnegative terms) and unbounded, so tend to `+∞`; the second limit is `ae_tendsto_backward_jumps`. -/
theorem ae_tendsto_jumps_atTop (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ)
    (hH₀ : 1 ≤ H₀) (hA : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (hQ₀ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    {Y : Config → Slope → ℤ → Vertex}
    (hY : IsIntSiteData μ C J t₀ (H₀ : ℝ) (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) Y) :
    ∀ᵐ z ∂Q₀, z ∈ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R →
      Tendsto (fun m : ℕ => O.Bp z.2 z.1 0 (Y z.1 z.2 (m : ℤ)) -
        O.Bm z.2 z.1 0 (Y z.1 z.2 (m : ℤ))) atTop atTop ∧
      Tendsto (fun m : ℕ => O.Bp z.2 z.1 (Y z.1 z.2 (-(m : ℤ))) 0 -
        O.Bm z.2 z.1 (Y z.1 z.2 (-(m : ℤ))) 0) atTop atTop := by
  exact Wired.F557 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hY

end AhlbergHoffman.A2.PartF
