/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.Statements.AssumptionA2
import AhlbergHoffman.A2.PartF.Wired

/-!
# The variation parametrization

This module treats the
family `𝒯_ρ(ω)`, the variation `V_ρ`, the length `𝔏_ρ` and the set `K_ρ`, the cocycles `b_{ρ,t}`, their Lipschitz
and variation properties, the good times `𝒟_ρ(ω)`, the profile `a_{ρ,t}` and the multi-variation bound.

Conventions. The standing data are `(P, hP)`, the shape norm `μ`, the slope net `Q`, canonical data `C`, the chart `J`, the one-sided objects `O`,
the real constant `Ms` (`M_*`) and the Palm set `Xint` (`𝒳_int^+`); `𝒥_int^+(ω)` is `jumpSetIntPlus P μ J O Ms Xint ω`. The almost
sure event `Ω₅` is `∀ᵐ ω ∂P`. The objects `𝒯_ρ`, `V_ρ`, `𝔏_ρ`, `K_ρ` of the definition are `varFamily C J O ω ρ`,
`varValue C J O ω ρ g`, `varLength C J O ω ρ`, `varNodes C J O ω ρ` (`Variation.lean`; `V_ρ` and `𝔏_ρ` take values in `[0, ∞]`, finiteness
is proved in `sum_varLength_le`). The cocycles `b_{ρ,t}` and the real length `𝔏_ρ` are the data `D : MarkedVarData` with `hD : IsMarkedVarParam P μ C J O Ms Xint D`
(`D.L ω ρ = 𝔏_ρ(ω)`, `D.b ω ρ t = b_{ρ,t}^ω`); the existence of such data is `exists_isMarkedVarParam`. The level function is `a_{ρ,t} = Profile (D.bAt ρ) ω t`, the
speed `m_{ρ,z} = mShift (D.bAt ρ) ω z`, the reparametrization `r_{ρ,z} = rParam (D.lAt ρ) (D.bAt ρ) ω z` and the good times `𝒟_ρ(ω) = D.goodTimes ω ρ`
(`PartB.CornerFlux`), `T_ω(x, y) = (passageTime ω x y : ℝ)`, `c_e = edgeCoeff e`, and `ω_e = if e.2 = 0 then ω (hEdge e.1) else ω (vEdge e.1)`.
Statements about `𝒥_int^+` hold for the given `Xint` with no condition, except where the proof uses the definition of `𝒥_int^+` through the
bigeodesic of `𝒳_int^+` (`exists_mem_varNodes_Ioo`), which takes the hypothesis `Xint ⊆ palmIntPlus μ C J t₀ H₀ O` (true for `palmIntPlusRec`, `palmIntPlusRec_subset`)
and the constants of clause (vii) of A2 with `Ms = M_*` and `A₀ > 6 μ(e₁)`.

Remarks. (1) The closed end intervals are pairwise disjoint: for `r(ρ) < r(ρ')` in `𝒥_int^+(ω)`, `jumpSet_subset_smooth_acc`
gives `q₁ ≠ q₂ ∈ Q` strictly between, the ends of `G_q`, `q ∈ Q ∩ J`, are strictly ordered (`cutOrder_chain`), so `end(G_{ρ'-}) ⪯ end(G_{q₂})
≺ end(G_{q₁}) ⪯ end(G_{ρ+})`; the proof of `sum_varLength_le` does not need it. (2) Countability and covariance of `𝒯_ρ` are
`countable_covariant_varFamily`. (3) The equality of the
variation of `b_{ρ,·}(x, y)` with the chain variation `Var_{𝒯_ρ} B_·(x, y)` is part of `marked_variation_identity` and `marked_sum_integral_abs_profile_sub_le`. (4) The good times `𝒟_ρ` require
`r'_{ρ,z} = m_{ρ,z}` for all `z` simultaneously, besides differentiability and `∑_e c_e |∂_t b| = 1`; `marked_goodTimes_full_measure` shows that they still have full measure.
(5) The transport of `(θ_z ω, ρ) ∈ 𝒳_int^+` to a bigeodesic through `z` in `ω` is `exists_bigeodesic_strictly_between`.

The main proof bounds `M_var` through the multi-variation bound (`marked_sum_integral_abs_profile_sub_le`, `marked_integral_profile_sub_eq`)
and `E[W_{K₂}]`, so the integrability `∑_e c_e ω_e ∈ L¹(P)` is not needed.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-- **`𝒯_ρ(ω)` is countable and `ℤ²`-covariant**. Almost
surely, for every `ρ ∈ 𝒥_int^+(ω)`, the set of rays `𝒯_ρ(ω)` (`varFamily`) is countable; and for every `z ∈ ℤ²`, almost surely, for
every `ρ ∈ 𝒥_int^+(ω)`: a ray `g` lies in `𝒯_ρ(θ_z ω)` iff its translate `g + z` (`n ↦ g n + z`) lies in `𝒯_ρ(ω)`, i.e. `𝒯_ρ(θ_z ω) =
𝒯_ρ(ω) - z`. Uses: the covariance of `G_{ρ±}`, `hC` (covariance of the canonical family `G_{r⋆}`, with
`r⋆ ∈ Q ⊆ D`), `AhlbergHoffman.A2.PartD.exists_max_min_cyl` (min and max of a nonempty compact
cylinder), A2 (iv) (`hP.noTies`: two rays from one root with the same end coincide). Proof: `𝒯_ρ(ω) = {G_{ρ±}(y)} ∪ {min_⪯, max_⪯ of
Cyl_y(P; ω) ∩ 𝓘_ρ(y; ω)}` is indexed by the countable set of triples `(y, P, ext)` (`y ∈ ℤ²`, `P` a finite path, `ext ∈ {min, max}`): for each
triple there is at most one ray, because two rays from the root `y` that are both `⪯`-minimal (or both maximal) have the same end (`cutLE` both
ways, antisymmetry of the end order) hence coincide. For covariance, translate by `z`: the cylinders, the intervals `endInterval` (the cut ray
`G_{r⋆}(y)` and `G_{ρ±}(y)` are covariant, by the covariance of `G_{ρ±}` and `hC`), the order `⪯`, compactness and the min/max are all transported by the
automorphism `x ↦ x + z` of the grid (an isometry of `T`), which maps `Cyl_y(P; θ_z ω)` onto `Cyl_{y+z}(P + z; ω)`; the clause `P ≠
G_{r⋆}(y)[0, |P|]` is covariant likewise. -/
theorem countable_covariant_varFamily (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope)) :
    (∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, (varFamily C J O ω ρ).Countable) ∧
    ∀ z : Vertex, ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ g : Ray,
      g ∈ varFamily C J O (latticeShift z ω) ρ ↔ (fun n => g n + z) ∈ varFamily C J O ω ρ := by
  exact Wired.F703 P hP hμ hQ hC hJ hO Ms Xint

/-- **`V_ρ(G_{ρ+}(y)) = 0` and `V_ρ(G_{ρ-}(y)) = 𝔏_ρ(ω)` for all `y ∈ ℤ²`**
(`varLength C J O ω ρ = varValue C J O ω ρ (G_{ρ-}(0))`). Almost surely, for every `ρ ∈ 𝒥_int^+(ω)` and every vertex `y`,
`varValue C J O ω ρ (O.Gp ρ ω y) = 0` and `varValue C J O ω ρ (O.Gm ρ ω y) = varLength C J O ω ρ`. Uses: the global
coalescence of `G_{ρ±}` and `B_{G_{ρ±}(x)} = B_{ρ±}`, `AhlbergHoffman.R418.isBusemann_eq_of_coalesce` (rays with the same end have the same Busemann
function), `PartD.endsLE_congr` (the cut order depends on the rays only through their ends). Proof: the variation `edgeVariation C J O ω ρ g e`
is the supremum of `∑ |B_{f_{i+1}}(e) - B_{f_i}(e)|` over chains `G_{ρ+}(0) ⪯ f_0 ⪯ ⋯ ⪯ f_N ⪯ g` of elements of `𝒯_ρ(ω)`. For
`g = G_{ρ+}(y)`, whose end is that of `G_{ρ+}(0)` (coalescence), antisymmetry of `⪯` puts every `f_i` in the end of `G_{ρ+}(0)`, so every
`B_{f_i}` is `B_{ρ+}` (same end, same Busemann function) and every sum vanishes (the empty chain `N = 0` shows the supremum is not over
an empty set); thus `V_ρ(G_{ρ+}(y)) = ∑_e c_e · 0 = 0`. For `g = G_{ρ-}(y)`, the end of `G_{ρ-}(y)` equals that of `G_{ρ-}(0)` and the
condition `f_N ⪯ g` (a comparison of ends) is the same for the two rays, so `V_ρ(G_{ρ-}(y)) = V_ρ(G_{ρ-}(0)) = 𝔏_ρ(ω)`. -/
theorem varValue_oneSided_eq (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope)) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ y : Vertex,
      varValue C J O ω ρ (O.Gp ρ ω y) = 0 ∧ varValue C J O ω ρ (O.Gm ρ ω y) = varLength C J O ω ρ := by
  exact Wired.F704 P hP hμ hQ hC hJ hO Ms Xint

/-- **`∑_{ρ ∈ 𝒥_int^+(ω)} 𝔏_ρ(ω) ≤ 4 ∑_e c_e ω_e`**. Almost surely, the sum in `[0, ∞]`
over the slopes of `𝒥_int^+(ω)` (the subtype, no countability assumed) of the lengths `varLength C J O ω ρ` is at most `4 ∑_e c_e ω_e`. In
particular every `𝔏_ρ(ω)` is finite (`ρ ∈ 𝒥_int^+(ω)`, a.s.). Uses: `∑_e c_e ω_e < ∞` a.s. (so the right side is the true value),
`AhlbergHoffman.A2.PartA.sum_abs_busemann_sub_le` (`∑_i |B_{g_{i+1}}(x, y) - B_{g_i}(x, y)| ≤ 4 T(x, y)` for cyclically ordered ends),
`cutOrder_chain` (`Γ⋆ ≺ G_{ρ_r} ⪯ G_β ≺ G_α ⪯ G_{ρ_ℓ}` along `J`), `ae_tendsto_canonicalRays_oneSided`, `ae_tendsto_canonicalCocycles_oneSided`, `oneSided_eq_min_max_labelRays`, `G_{ρ+} ≺ G_{ρ-}` for `ρ ∈ 𝒥_int^+(ω)`, `T_ω(x, x + e_i) ≤ ω_e`
(`AhlbergHoffman.A2.passageTime_le_hEdge`, `passageTime_le_vEdge`). Proof: for distinct `ρ, ρ' ∈ 𝒥_int^+(ω) ⊆ D_sm ∩ int(J)` with `r(ρ) < r(ρ')`,
`ρ` is accumulated from both sides (`jumpSet_subset_smooth_acc`, `D_sm ∩ int J ⊆ D_acc^- ∩ D_acc^+`), so some `q ∈ Q` has `r(ρ) < r(q) < r(ρ')`, and `G_{ρ'-}(x) ⪯ G_q(x)
⪯ G_{ρ+}(x)` (monotonicity of `q ↦ G_q` and the limit definition, `ae_tendsto_canonicalRays_oneSided`): the intervals `[G_{ρ+}, G_{ρ-}]` lie in `[G_{ρ_r}, G_{ρ_ℓ}]` and are
ordered along `J`, sharing at most an end (see the module docstring). Fix `x, y` and finitely many `ρ_1, …, ρ_k ∈ 𝒥_int^+(ω)` and chains of `𝒯_{ρ_j}` in
`[G_{ρ_j+}, G_{ρ_j-}]`; concatenating the chains in the order of `J` gives one chain of ends in the order of the cut, and `sum_abs_busemann_sub_le` applied to the
cyclic list of its distinct ends (the cyclic sum includes the closing term, so the open chain sum is at most `4 T(x, y)`) bounds `∑_j Var_{𝒯_{ρ_j}}
B_·(x, y) ≤ 4 T(x, y)`, the supremum over such finite families gives the countable sum. Taking `(x, y) = (e.1, edgeHead e)` for each positively
oriented edge `e` and weighting by `c_e` (Tonelli for `[0, ∞]` sums) gives `∑_ρ V_ρ(G_{ρ-}) ≤ 4 ∑_e c_e T(e) ≤ 4 ∑_e c_e ω_e`. -/
theorem sum_varLength_le (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope)) :
    ∀ᵐ ω ∂P, ∑' ρ : jumpSetIntPlus P μ J O Ms Xint ω, varLength C J O ω ρ ≤
      ENNReal.ofReal (4 * ∑' e : EdgeIndex, edgeCoeff e *
        (if e.2 = 0 then (ω (hEdge e.1) : ℝ) else (ω (vEdge e.1) : ℝ))) := by
  exact Wired.F705 P hP hμ hQ hC hJ hO Ms Xint

/-- **The parameter set `K_ρ ⊆ [0, 𝔏_ρ]` contains `0` and `𝔏_ρ`**. Almost surely, for every
`ρ ∈ 𝒥_int^+(ω)`: `𝔏_ρ(ω)` is finite (`varLength C J O ω ρ ≠ ⊤`), `K_ρ(ω) ⊆ [0, 𝔏_ρ(ω)]`, and `0, 𝔏_ρ(ω) ∈ K_ρ(ω)`
(`varNodes`, the closure of the values `V_ρ(𝒯_ρ)`; `𝔏_ρ` is `(varLength C J O ω ρ).toReal`). Uses: `varValue_oneSided_eq`, `sum_varLength_le` (finiteness), `countable_covariant_varFamily`
(`G_{ρ±}(0) ∈ 𝒯_ρ`, via `Gp_mem_varFamily`, `Gm_mem_varFamily` with `oneSided_isCalibratedGraph`). Proof: finiteness is `sum_varLength_le`. Every `g ∈ 𝒯_ρ(ω)` is `G_{ρ±}(y)` or lies
in `𝓘_ρ(y) ⊆ [G_{ρ+}(y), G_{ρ-}(y)]`, so `end(G_{ρ+}) ⪯ end(g) ⪯ end(G_{ρ-})` and the chain supremum defining `V_ρ(g)` is at most that
of `V_ρ(G_{ρ-}) = 𝔏_ρ` (the set of admissible chains grows with the upper endpoint); hence `V_ρ(𝒯_ρ) ⊆ [0, 𝔏_ρ]`, and so is its (closed) closure `K_ρ`.
`0 = V_ρ(G_{ρ+}(0))` and `𝔏_ρ = V_ρ(G_{ρ-}(0))` (`varValue_oneSided_eq`) are values of `V_ρ` on `𝒯_ρ`, whence `0, 𝔏_ρ ∈ varValues ⊆ varNodes`. -/
theorem varNodes_endpoints_mem (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope)) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, varLength C J O ω ρ ≠ ⊤ ∧
      varNodes C J O ω ρ ⊆ Icc 0 (varLength C J O ω ρ).toReal ∧ 0 ∈ varNodes C J O ω ρ ∧
      (varLength C J O ω ρ).toReal ∈ varNodes C J O ω ρ := by
  exact Wired.F707 P hP hμ hQ hC hJ hO Ms Xint

/-- **The domains of `t^-` and `t^+` for the data `D`**. For data `D` with
`IsMarkedVarParam`, almost surely, for every `ρ ∈ 𝒥_int^+(ω)`: `D.L ω ρ = (varLength C J O ω ρ).toReal` (so `D.L ω ρ` is `𝔏_ρ(ω)`),
`K_ρ(ω) ⊆ [0, D.L ω ρ]`, `0 ∈ K_ρ(ω)`, `D.L ω ρ ∈ K_ρ(ω)`, and for every `t ∈ [0, D.L ω ρ]` the sets `K_ρ(ω) ∩ [0, t]` and
`K_ρ(ω) ∩ [t, D.L ω ρ]` are nonempty (the domains of `tMinus` and `tPlus`, `markedSideDomain` of `Record.lean`). Uses: `varNodes_endpoints_mem`, `sum_varLength_le`
(`hD.length : 0 ≤ D.L ω ρ ∧ ENNReal.ofReal (D.L ω ρ) = varLength C J O ω ρ`). Proof: `ofReal (D.L ω ρ) = varLength ≠ ⊤` and `0 ≤ D.L ω ρ` give
`D.L ω ρ = (varLength).toReal` (`ENNReal.toReal_ofReal`); the rest is `varNodes_endpoints_mem` rewritten, and `0 ∈ K_ρ ∩ [0, t]`, `D.L ω ρ ∈ K_ρ ∩ [t, D.L ω ρ]`. -/
theorem marked_length_eq_toReal_varLength (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xint D) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
      D.L ω ρ = (varLength C J O ω ρ).toReal ∧ varNodes C J O ω ρ ⊆ Icc 0 (D.L ω ρ) ∧
      0 ∈ varNodes C J O ω ρ ∧ D.L ω ρ ∈ varNodes C J O ω ρ ∧
      ∀ t ∈ Icc 0 (D.L ω ρ), (varNodes C J O ω ρ ∩ Icc 0 t).Nonempty ∧
        (varNodes C J O ω ρ ∩ Icc t (D.L ω ρ)).Nonempty := by
  exact Wired.F708 P hP hμ hQ hC hJ hO Ms Xint D hD

/-- **The bigeodesic strictly between `G_{ρ+}` and `G_{ρ-}`** (the first step of `exists_mem_varNodes_Ioo`). Under the premises of `exists_mem_varNodes_Ioo` on `Xint` (`Xint ⊆ 𝒳_int^+`, `palmIntPlus`): almost surely, for every `ρ ∈ 𝒥_int^+(ω)` there are a vertex `v` and an injective bigeodesic `q` of `ω` with `q 0 = v`, whose forward arm `q⁺` is
Busemann-linear to `ρ`, with `G_{ρ+}(v) ≺ q⁺ ≺ G_{ρ-}(v)` (`cutLT` at the root `v`). Uses: the covariance of `G_{ρ±}`, `labelRays_eq_endInterval` (`𝓘_ρ(v) = [G_{ρ+}(v), G_{ρ-}(v)]`), `oneSided_eq_min_max_labelRays`, `G_{ρ+}(v) ≺ G_{ρ-}(v)` for `ρ ∈ 𝒥_int^+(ω)`, `hC` (covariance of `G_{r⋆}`), A2 (iv) (`hP.noTies`: two geodesic rays from one root with the same end coincide). Proof: by the definition of `𝒥_int^+(ω)` there is `z` with `(θ_z ω, ρ) ∈ Xint ⊆ palmIntPlus`, so `θ_z ω` has
`q ∈ Qbi_{0,int J}(θ_z ω)` with `q⁺` Busemann-linear to `ρ` and `q⁺ ∉ {G_{ρ+}(0; θ_z ω), G_{ρ-}(0; θ_z ω)}`. The translate `q' = q + z` is an injective bigeodesic of `ω` through `v = z` (`T_{θ_z ω}(a, b) = T_ω(a + z, b + z)`) with `q'⁺` Busemann-linear to `ρ` (translation invariance of linearity), and by covariance `G_{ρ±}(v; ω) = G_{ρ±}(0; θ_z ω) + z`, so
`q'⁺ ∉ {G_{ρ+}(v), G_{ρ-}(v)}`. By `labelRays_eq_endInterval` `q'⁺ ∈ 𝓘_ρ(v) = [G_{ρ+}(v), G_{ρ-}(v)]` (`oneSided_eq_min_max_labelRays`), and two rays from `v` with the same end coincide, so the ends of `q'⁺` and `G_{ρ±}(v)` differ and `G_{ρ+}(v) ≺ q'⁺ ≺ G_{ρ-}(v)` strictly (using `G_{ρ+}(v) ≺ G_{ρ-}(v)`). -/
theorem exists_bigeodesic_strictly_between (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O)
    {t₀ H₀ : ℝ} (Ms : ℝ) (Xint : Set (Config × Slope))
    (hXint : Xint ⊆ palmIntPlus μ C J t₀ H₀ O) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∃ (v : Vertex) (q : ℤ → Vertex),
      q 0 = v ∧ Function.Injective q ∧ IsBigeodesic ω q ∧ BusemannLinearTo ω (fun n : ℕ => q n) ρ ∧
      cutLT C J ω v (O.Gp ρ ω v) (fun n : ℕ => q n) ∧ cutLT C J ω v (fun n : ℕ => q n) (O.Gm ρ ω v) := by
  exact Wired.F749 P hP hμ hQ hC hJ hO Ms Xint hXint

/-- **The extremal rays of the cylinders around `q⁺` lie in `𝒯_ρ`** (the second step of `exists_mem_varNodes_Ioo`). Under the premises of `exists_mem_varNodes_Ioo` on `Xint`: almost surely, for every `ρ ∈ 𝒥_int^+(ω)`, every vertex `v` and every injective bigeodesic `q` with `q 0 = v`, `q⁺` Busemann-linear to `ρ` and `G_{ρ+}(v) ≺ q⁺ ≺ G_{ρ-}(v)`, there is `m₀ ≥ 1` such that for every `m ≥ m₀` the
cylinder `C_m = Cyl_v(q⁺[0, m]; ω)` is `ρ`-admissible at `v` (`IsAdmissibleCyl`: nonempty, contained in the label rays of `ρ`, and its prefix is none of `G_{ρ+}(v)[0, m]`, `G_{ρ-}(v)[0, m]`, `G_{r⋆}(v)[0, m]`) and `max_⪯ C_m` and `min_⪯ C_m` exist and belong to `𝒯_ρ(ω)` (`varFamily`). Uses: `labelRays_eq_endInterval` (`labelRays = endInterval`), `oneSided_eq_min_max_labelRays`, `G_{ρ+}(v) ≺ G_{ρ-}(v)` for `ρ ∈ 𝒥_int^+(ω)`, A2 (iv),
`AhlbergHoffman.A2.PartD.exists_max_min_cyl`, `AhlbergHoffman.A2.PartD.mem_cyl_of_endsLE` (the cylinder `Cyl_v(P; ω)` is compact, order-convex in `⪯`, and its `⪯`-extrema exist when `P ≠ G_{r⋆}(v)[0, |P|]`). Proof: `q⁺`, `G_{ρ±}(v)` and `G_{r⋆}(v)` are distinct rays from `v` (`G_{ρ+}(v) ≺ q⁺ ≺ G_{ρ-}(v)`, and the cut ray `G_{r⋆}(v)` is the `⪯`-minimum, so `q⁺ ≠ G_{r⋆}(v)`),
so `m₀` past their forks makes the prefix `q⁺[0, m]` differ from the three prefixes for `m ≥ m₀`. `C_m` is order-convex, contains `q⁺` and not `G_{ρ±}(v)` (different prefix), so `C_m ⊆ (G_{ρ+}(v), G_{ρ-}(v)) ⊆ 𝓘_ρ(v) = labelRays` (`labelRays_eq_endInterval`): `C_m ∩ endInterval = C_m`, which is compact, nonempty, with `max_⪯`, `min_⪯` (`exists_max_min_cyl`). These are rays of `ω` rooted at `v` and are of the second kind in the definition of `varFamily` (with `y = v`, `P = q⁺[0, m]`). -/
theorem exists_extremal_cylinder_rays_mem_varFamily (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O)
    (Ms : ℝ) (Xint : Set (Config × Slope)) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
      ∀ (v : Vertex) (q : ℤ → Vertex), q 0 = v → Function.Injective q → IsBigeodesic ω q →
        BusemannLinearTo ω (fun n : ℕ => q n) ρ → cutLT C J ω v (O.Gp ρ ω v) (fun n : ℕ => q n) →
        cutLT C J ω v (fun n : ℕ => q n) (O.Gm ρ ω v) →
        ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
          IsAdmissibleCyl C J O ω v ρ (PartD.pathPrefix (fun n : ℕ => q n) m) ∧
          (∃ g ∈ varFamily C J O ω ρ,
            IsCutMax C J ω v (PartD.cyl ω v (PartD.pathPrefix (fun n : ℕ => q n) m)) g) ∧
          ∃ g ∈ varFamily C J O ω ρ,
            IsCutMin C J ω v (PartD.cyl ω v (PartD.pathPrefix (fun n : ℕ => q n) m)) g := by
  exact Wired.F750 P hP hμ hQ hC hJ hO Ms Xint

/-- **The maximal side of the contradiction** (the third step of `exists_mem_varNodes_Ioo`). Under the premises of `exists_mem_varNodes_Ioo` on `A₀`, `Ms` (`Ms = M_*`, `A₀ > 6 μ(e₁)`): almost surely, for every `ρ ∈ 𝒥_int^+(ω)` and every `(v, q)` as in `exists_extremal_cylinder_rays_mem_varFamily`, either some `g ∈ 𝒯_ρ(ω)` has `0 < V_ρ(g) < 𝔏_ρ(ω)`, or `q⁺` has the Busemann function `B_{ρ-}`
(`IsBusemann ω q⁺ (O.Bm ρ ω)`). Uses: `exists_extremal_cylinder_rays_mem_varFamily`, `monotone_and_divergent_at_extremes` (`F_v^+(max_⪯ C) = +∞` for `ρ`-admissible cylinders when `ρ` is anchored on the left at `v`), `single_exception_recovery_minus` (finite `F_v^-` forces the immediate `≺`-predecessor), `jumpSet_subset_smooth_acc` (`ρ ∈ D_sm ∩ int J`), `labelRays_eq_endInterval`, `B_{G_{ρ±}(x)} = B_{ρ±}` for `ρ ∈ 𝒥_int^+(ω)`, `varValue_oneSided_eq`, `varNodes_endpoints_mem` (`𝔏_ρ < ∞`, `V_ρ(g) ≤ 𝔏_ρ`).
Proof: for `m ≥ m₀` let `g_m = max_⪯ C_m ∈ 𝒯_ρ(ω)` (`exists_extremal_cylinder_rays_mem_varFamily`); `C_m` is `ρ`-admissible and `ρ` is anchored on the left at `v` (definition of `𝒥_int^+`), so `monotone_and_divergent_at_extremes` gives `F_v^+(g_m) = +∞`; thus `B_{g_m} ≠ B_{ρ+}` (equality would make `F_v^+(g_m) = 0`, `B_{ρ+} = T` on `G_{ρ+}(v)`), hence `V_ρ(g_m) > 0` (`V_ρ(g) = 0` forces `B_g(e) = B_{ρ+}(e)` for all `e`, as `c_e > 0`), and `V_ρ(g_m) ≤ 𝔏_ρ` (`varNodes_endpoints_mem`).
If `V_ρ(g_m) < 𝔏_ρ` for some `m`, the first alternative holds. Otherwise `V_ρ(g_m) = 𝔏_ρ = V_ρ(G_{ρ-})` for all `m ≥ m₀`, so the variation from `g_m` to `G_{ρ-}` vanishes and `B_{g_m} = B_{ρ-}` (`c_e > 0`), whence `F_v^-(g_m) = 0 < ∞`; by `single_exception_recovery_minus` (`ρ` anchored on the right at `v`) no ray lies strictly between `g_m` and `G_{ρ-}(v)`: `g_m` is the immediate `≺`-predecessor of `G_{ρ-}(v)`, the same ray `h`
for all `m ≥ m₀`. Then `h ∈ ⋂_m C_m = {q⁺}` (a ray is determined by its prefixes), so `q⁺ = h` and `B_{q⁺} = B_{ρ-}`, i.e. `IsBusemann ω q⁺ (O.Bm ρ ω)` (`isBusemann_rayCocycle`). -/
theorem exists_varValue_mem_Ioo_or_isBusemann_Bm (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O)
     {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1) (hA₀ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (Xint : Set (Config × Slope)) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
      ∀ (v : Vertex) (q : ℤ → Vertex), q 0 = v → Function.Injective q → IsBigeodesic ω q →
        BusemannLinearTo ω (fun n : ℕ => q n) ρ → cutLT C J ω v (O.Gp ρ ω v) (fun n : ℕ => q n) →
        cutLT C J ω v (fun n : ℕ => q n) (O.Gm ρ ω v) →
        (∃ g ∈ varFamily C J O ω ρ,
          0 < varValue C J O ω ρ g ∧ varValue C J O ω ρ g < varLength C J O ω ρ) ∨
        IsBusemann ω (fun n : ℕ => q n) (O.Bm ρ ω) := by
  exact Wired.F751 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ Xint

/-- **The minimal side of the contradiction** (the third step of `exists_mem_varNodes_Ioo`, symmetric to `exists_varValue_mem_Ioo_or_isBusemann_Bm`). Under the premises of `exists_varValue_mem_Ioo_or_isBusemann_Bm`: almost surely, for every `ρ ∈ 𝒥_int^+(ω)` and every `(v, q)` as in `exists_extremal_cylinder_rays_mem_varFamily`, either some `g ∈ 𝒯_ρ(ω)` has `0 < V_ρ(g) < 𝔏_ρ(ω)`, or `q⁺` has the Busemann function `B_{ρ+}` (`IsBusemann ω q⁺ (O.Bp ρ ω)`).
Uses: `exists_extremal_cylinder_rays_mem_varFamily`, `monotone_and_divergent_at_extremes` (`F_v^-(min_⪯ C) = +∞` when `ρ` is anchored on the right at `v`), `single_exception_recovery_plus` (finite `F_v^+` forces the immediate `≺`-successor), `jumpSet_subset_smooth_acc`, `labelRays_eq_endInterval`, `B_{G_{ρ±}(x)} = B_{ρ±}`, `varValue_oneSided_eq`, `varNodes_endpoints_mem`. Proof: for `m ≥ m₀` let `g'_m = min_⪯ C_m ∈ 𝒯_ρ(ω)` (`exists_extremal_cylinder_rays_mem_varFamily`); `monotone_and_divergent_at_extremes` gives `F_v^-(g'_m) = +∞`, so `B_{g'_m} ≠ B_{ρ-}`, hence `V_ρ(g'_m) < 𝔏_ρ` (`V_ρ(g'_m) = 𝔏_ρ` forces `B_{g'_m} = B_{ρ-}`, as in `exists_varValue_mem_Ioo_or_isBusemann_Bm`). If `V_ρ(g'_m) > 0` for some `m` the first alternative holds.
Otherwise `V_ρ(g'_m) = 0` for all `m ≥ m₀`, so `B_{g'_m} = B_{ρ+}` (`c_e > 0`), `F_v^+(g'_m) = 0 < ∞`, and by `single_exception_recovery_plus` (`ρ` anchored on the left at `v`) `g'_m` is the immediate `≺`-successor `h_+(v)` of `G_{ρ+}(v)`, the same ray for all `m`; `h_+(v) ∈ ⋂_m C_m = {q⁺}` gives `q⁺ = h_+(v)` and `B_{q⁺} = B_{ρ+}`. -/
theorem exists_varValue_mem_Ioo_or_isBusemann_Bp (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O)
     {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1) (hA₀ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (Xint : Set (Config × Slope)) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
      ∀ (v : Vertex) (q : ℤ → Vertex), q 0 = v → Function.Injective q → IsBigeodesic ω q →
        BusemannLinearTo ω (fun n : ℕ => q n) ρ → cutLT C J ω v (O.Gp ρ ω v) (fun n : ℕ => q n) →
        cutLT C J ω v (fun n : ℕ => q n) (O.Gm ρ ω v) →
        (∃ g ∈ varFamily C J O ω ρ,
          0 < varValue C J O ω ρ g ∧ varValue C J O ω ρ g < varLength C J O ω ρ) ∨
        IsBusemann ω (fun n : ℕ => q n) (O.Bp ρ ω) := by
  exact Wired.F752 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ Xint

/-- **`K_ρ(ω) ∩ (0, 𝔏_ρ(ω)) ≠ ∅`**. Assume A2 with the constants `t₀, δ₀, γ` of clause (vii),
`Ms = M_* = max(t₀, 4A₀/γ) + 1` with `A₀ > 6 μ(e₁)`, and `Xint ⊆ 𝒳_int^+` (`palmIntPlus`). Then almost surely, for every `ρ ∈ 𝒥_int^+(ω)`,
the set `varNodes C J O ω ρ ∩ Ioo 0 (varLength C J O ω ρ).toReal` is nonempty. Uses: `exists_bigeodesic_strictly_between` (a bigeodesic `q'` through `v` with `G_{ρ+}(v) ≺ q'⁺ ≺ G_{ρ-}(v)`), `exists_varValue_mem_Ioo_or_isBusemann_Bm` (maximal side: some `g ∈ 𝒯_ρ` has `0 < V_ρ(g) < 𝔏_ρ`, or `q'⁺` has the Busemann function `B_{ρ-}`), `exists_varValue_mem_Ioo_or_isBusemann_Bp` (minimal side: the same, or `q'⁺` has the Busemann function `B_{ρ+}`), `varNodes_endpoints_mem` (`𝔏_ρ < ∞`), `jumpSetIntPlus_subset_jumpSet` (`B_{ρ+} ≠ B_{ρ-}`); `exists_extremal_cylinder_rays_mem_varFamily` (the cylinders `C_m` and their extremal rays `g_m`, `g'_m ∈ 𝒯_ρ`) enters through the two sides.
Proof: take `v`, `q'` from `exists_bigeodesic_strictly_between` and apply the two sides to them. If neither alternative of the first kind holds, `q'⁺` has both the Busemann function `B_{ρ-}` (maximal side) and `B_{ρ+}` (minimal side); Busemann functions are limits of `T(x, q'_k) - T(y, q'_k)`, so `B_{ρ+} = B_{ρ-}`, contradicting `ρ ∈ 𝒥_int^+(ω) ⊆ 𝒥(ω)`. Hence some `g ∈ 𝒯_ρ(ω)` has `0 < V_ρ(g) < 𝔏_ρ(ω)`, and `𝔏_ρ(ω) < ∞` (`varNodes_endpoints_mem`);
`t := (V_ρ(g)).toReal ∈ (0, (𝔏_ρ).toReal)` satisfies `varValue g = ofReal t`, so `t ∈ varValues ⊆ varNodes` (`varValues_subset_varNodes`) and `t ∈ varNodes ∩ Ioo 0 (varLength).toReal`. The almost sure events of these results are intersected. -/
theorem exists_mem_varNodes_Ioo (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1) (hA₀ : 6 * μ.1 (toPlane (1, 0)) < A₀) {H₀ : ℝ}
    (Xint : Set (Config × Slope)) (hXint : Xint ⊆ palmIntPlus μ C J t₀ H₀ O) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
      (varNodes C J O ω ρ ∩ Ioo 0 (varLength C J O ω ρ).toReal).Nonempty := by
  exact Wired.F709 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ Xint hXint

/-- **Existence of the marked variation data**. Under the
standing data there is `D : MarkedVarData` with `IsMarkedVarParam P μ C J O Ms Xint D`: almost surely, for every `ρ ∈ 𝒥_int^+(ω)`, `D.L ω ρ = 𝔏_ρ(ω)`
(finite, `0 ≤ D.L`), `b_{ρ, V_ρ(g)} = B_g` for `g ∈ 𝒯_ρ(ω)` (`rayCocycle`), `t ↦ b_{ρ,t}(x, y)` continuous on `K_ρ(ω)`, and affine on every gap
`(l, r)` of `(0, 𝔏_ρ) ∖ K_ρ` (`b_{ρ,t} = ((r - t)/(r - l)) b_{ρ,l} + ((t - l)/(r - l)) b_{ρ,r}`). Uses: `sum_varLength_le` (finiteness of `𝔏_ρ`), `varNodes_endpoints_mem`,
`varValue_oneSided_eq`, `B_{G_{ρ±}(x)} = B_{ρ±}`, `oneSided_isCalibratedGraph`, the Lipschitz estimate below, `Classical.choice` for the junk values. Proof: for `g_1 ⪯ g_2` in `𝒯_ρ(ω)` and any positively oriented
edge `e`, `c_e |B_{g_2}(e) - B_{g_1}(e)| ≤ c_e Var_{𝒯_ρ ∩ [g_1, g_2]} B_·(e) ≤ V_ρ(g_2) - V_ρ(g_1)` (the chain variation up to `g_2` is at least that up to `g_1`
plus the single jump from `g_1` to `g_2`, and `V_ρ` sums the nonnegative terms `c_e Var`); so `V_ρ(g) ↦ B_g(e)` is a well defined `c_e⁻¹`-Lipschitz function on
`V_ρ(𝒯_ρ) ⊆ [0, 𝔏_ρ]` (two rays with the same value of `V_ρ` have the same cocycle, and `V_ρ(g_1) < V_ρ(g_2)` forces `g_1 ≺ g_2`), extending uniquely by
continuity to the closure `K_ρ` and affinely across the gaps. The vertex pairs `(x, y)` are covered by additivity (a positively oriented edge coordinate
determines an additive cocycle, `PartB.CornerFlux.Additive.ext_edgeValue`), so the extension of `t ↦ b_{ρ,t}(x, y)` for general `(x, y)` is the corresponding
finite sum. Off the almost sure event and for `ρ ∉ 𝒥_int^+(ω)` the values are arbitrary (choice). -/
theorem exists_isMarkedVarParam (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope)) :
    ∃ D : MarkedVarData, IsMarkedVarParam P μ C J O Ms Xint D := by
  exact Wired.F710 P hP hμ hQ hC hJ hO Ms Xint

/-- **`b_{ρ,t}` is a dominated additive cocycle, `c_e⁻¹`-Lipschitz in
`t`**. For data `D` with `IsMarkedVarParam`, almost surely, for every `ρ ∈ 𝒥_int^+(ω)` and `t ∈ [0, 𝔏_ρ(ω)]`: `b_{ρ,t}` is additive (`Additive`), dominated
`|b_{ρ,t}(x, y)| ≤ T_ω(x, y)`, and for `s, t ∈ [0, 𝔏_ρ(ω)]` and every positively oriented edge `e`: `|b_{ρ,s}(e) - b_{ρ,t}(e)| ≤ c_e⁻¹ |s - t|`.
Uses: the specification `hD` (`at_family`, `continuous_on_nodes`, `affine_on_gaps`), `varNodes_endpoints_mem`, `marked_length_eq_toReal_varLength`, `varValue_oneSided_eq`, the Lipschitz estimate
`c_e |B_{g_2}(e) - B_{g_1}(e)| ≤ V_ρ(g_2) - V_ρ(g_1)` for `g_1 ⪯ g_2` in `𝒯_ρ` (see the proof of `exists_isMarkedVarParam`), `B_{G_{ρ±}(x)} = B_{ρ±}`, `oneSided_isCalibratedGraph` (`B_g` is additive and dominated for the rays `g ∈ 𝒯_ρ`),
`isBusemann_rayCocycle`. Proof: for `t = V_ρ(g)` (`g ∈ 𝒯_ρ`), `b_{ρ,t} = B_g` is additive and dominated (`|B_g(x, y)| ≤
T(x, y)`, a limit of differences of passage times). The Lipschitz estimate holds on `V_ρ(𝒯_ρ)`, hence on its closure `K_ρ` (continuity, `continuous_on_nodes`), and
persists under the affine interpolation across the gaps (a convex combination of two points of `K_ρ` is `c_e⁻¹`-Lipschitz in `t` with the constant of
the endpoints; on the closure of a gap the slope is `(b_{ρ,r}(e) - b_{ρ,l}(e))/(r - l)`, bounded by `c_e⁻¹`). Additivity and domination pass to closures and convex
combinations: the pointwise limits of the additive, dominated `B_g` along `V_ρ(g) → t` are additive and dominated, and the set of additive dominated
cocycles is convex. -/
theorem marked_additive_dominated_lipschitz (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xint D) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ t ∈ Icc 0 (D.L ω ρ),
      Additive (D.b ω ρ t) ∧ (∀ x y : Vertex, |D.b ω ρ t x y| ≤ (passageTime ω x y : ℝ)) ∧
      ∀ s ∈ Icc 0 (D.L ω ρ), ∀ e : EdgeIndex,
        |edgeValue (D.b ω ρ s) e - edgeValue (D.b ω ρ t) e| ≤ (edgeCoeff e)⁻¹ * |s - t| := by
  exact Wired.F711 P hP hμ hQ hC hJ hO Ms Xint D hD

/-- **`b_{ρ,0} = B_{ρ+}` and `b_{ρ,𝔏_ρ} = B_{ρ-}`**. For data `D` with `IsMarkedVarParam`, almost surely, for every
`ρ ∈ 𝒥_int^+(ω)`: `D.b ω ρ 0 = O.Bp ρ ω` and `D.b ω ρ (D.L ω ρ) = O.Bm ρ ω` (as cocycles, i.e. at every pair of vertices). Uses: `varValue_oneSided_eq`
(`V_ρ(G_{ρ+}(0)) = 0`, `V_ρ(G_{ρ-}(0)) = 𝔏_ρ`), `B_{G_{ρ±}(0)} = B_{ρ±}`, `oneSided_isCalibratedGraph` (`G_{ρ±}(0) ∈ rays`), `marked_length_eq_toReal_varLength` (`D.L ω ρ = 𝔏_ρ`, finite). Proof: `G_{ρ+}(0) ∈ 𝒯_ρ`
(`Gp_mem_varFamily`) with `V_ρ(G_{ρ+}(0)) = 0 = ofReal 0` and `0 ∈ [0, D.L ω ρ]`, so `at_family` gives `D.b ω ρ 0 = rayCocycle ω G_{ρ+}(0) = B_{G_{ρ+}(0)}`, which is `B_{ρ+}`
since `B_{G_{ρ+}(0)} = B_{ρ+}` (`rayCocycle` is the Busemann function, `isBusemann_rayCocycle`, unique). Likewise `V_ρ(G_{ρ-}(0)) = 𝔏_ρ = ofReal (D.L ω ρ)` (`varValue_oneSided_eq`, `marked_length_eq_toReal_varLength`) gives
`D.b ω ρ (D.L ω ρ) = B_{G_{ρ-}(0)} = B_{ρ-}`. -/
theorem marked_endpoint_cocycles (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xint D) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
      D.b ω ρ 0 = O.Bp ρ ω ∧ D.b ω ρ (D.L ω ρ) = O.Bm ρ ω := by
  exact Wired.F712 P hP hμ hQ hC hJ hO Ms Xint D hD

/-- **The variation identity `t' - t = ∑_e c_e Var_{[t, t']} b_{ρ,·}(e)`**. For data `D` with
`IsMarkedVarParam`, almost surely, for every `ρ ∈ 𝒥_int^+(ω)` and `0 ≤ s ≤ t ≤ 𝔏_ρ(ω)`: `ofReal (t - s) = ∑_e ofReal (c_e) · eVariationOn (r ↦ b_{ρ,r}(e)) [s, t]`
(sum in `[0, ∞]`, `eVariationOn` the total variation on the interval). Uses: `marked_additive_dominated_lipschitz` (continuity and Lipschitz), the Lipschitz estimate `c_e |B_{g_2}(e) - B_{g_1}(e)| ≤ V_ρ(g_2) - V_ρ(g_1)` (see the proof of `exists_isMarkedVarParam`), `marked_length_eq_toReal_varLength`,
`varValue_oneSided_eq`, `MeasureTheory.lintegral_tsum` / Tonelli for `[0, ∞]` sums, `eVariationOn.Icc_add_Icc` (additivity of the variation over adjacent intervals),
`AhlbergHoffman.A2.PartB.CornerFlux.eVariationOn_fillScalar_eq` (affine filling of the gaps adds no variation). Proof: for `g_1 ⪯ g_2` in `𝒯_ρ(ω)`, `V_ρ(g_2) - V_ρ(g_1) =
∑_e c_e Var_{𝒯_ρ ∩ [g_1, g_2]} B_·(e)` (the chain supremum splits at `g_1`), and the variation of `r ↦ b_{ρ,r}(e)` on `[V_ρ(g_1), V_ρ(g_2)]` equals the chain
variation over `𝒯_ρ ∩ [g_1, g_2]`: `≥` is the restriction to the sampled chain (`b_{ρ,V_ρ(g)} = B_g`), and `≤` because the continuous function `r ↦
b_{ρ,r}(e)` on `K_ρ` is the limit of its samples at the dense set `V_ρ(𝒯_ρ)` (a variation over a closed set is the supremum over a dense subset, by
continuity) and affine interpolation across a gap does not increase variation (it is monotone on the gap). Summing the nonnegative terms with weights `c_e` (Tonelli) gives
`t' - t = ∑_e c_e Var_{[t, t']} b_{ρ,·}(e)` for `t, t' ∈ V_ρ(𝒯_ρ)`, and continuity of both sides (the variation of an `c_e⁻¹`-Lipschitz function on `[s, t]` is continuous in the
endpoints, with the weighted sum controlled uniformly) and gap-affinity extend it to all `0 ≤ s ≤ t ≤ 𝔏_ρ`. -/
theorem marked_variation_identity (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xint D) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ D.L ω ρ →
      ENNReal.ofReal (t - s) = ∑' e : EdgeIndex, ENNReal.ofReal (edgeCoeff e) *
        eVariationOn (fun r => edgeValue (D.b ω ρ r) e) (Icc s t) := by
  exact Wired.F713 P hP hμ hQ hC hJ hO Ms Xint D hD

/-- **The good times have full measure, and the variation is the integral of `|∂_v b|`**. For data `D` with
`IsMarkedVarParam`, almost surely, for every `ρ ∈ 𝒥_int^+(ω)`: the set `(0, 𝔏_ρ(ω)) ∖ 𝒟_ρ(ω)` (`D.goodTimes ω ρ`) is Lebesgue null, where `𝒟_ρ(ω)` is the set of `t ∈
(0, 𝔏_ρ)` at which every `b_{ρ,·}(e)` is differentiable, `∑_e c_e |∂_t b_{ρ,t}(e)| = 1` and `r'_{ρ,z}(t) = m_{ρ,z}(t)` for all `z ∈ ℤ²`; and for every edge `e` and `0 ≤ s ≤ t ≤
𝔏_ρ(ω)`, `Var_{[s, t]} b_{ρ,·}(e) = ∫_s^t |∂_v b_{ρ,v}(e)| dv` (`eVariationOn` equals `ofReal` of the integral). Uses: `marked_additive_dominated_lipschitz` (`c_e⁻¹`-Lipschitz), `marked_variation_identity`,
Rademacher's theorem (`LipschitzOnWith.ae_differentiableWithinAt_of_mem` or `LipschitzWith.ae_differentiableAt` after extension), the Lebesgue differentiation theorem for the locally integrable `m_{ρ,z}`,
Tonelli (`MeasureTheory.integral_tsum`), `AhlbergHoffman.A2.PartB.CornerFlux.Marked.speed_bounds`, `Marked.ae_speedSum_eq_one` (the per-ω analogues for a `VariationPath`).
Proof: by Rademacher each Lipschitz `r ↦ b_{ρ,r}(e)` is differentiable almost everywhere and its variation on `[s, t]` is `∫_s^t |∂_v|` (absolute continuity, `AhlbergHoffman.A2.PartB.CornerFlux.eVariationOn_eq_integral_abs_deriv`
for Lipschitz functions); summing `c_e` times the identity with Tonelli and using `marked_variation_identity` gives `t' - t = ∫_t^{t'} ∑_e c_e |∂_v b_{ρ,v}(e)| dv` for all `t < t'`, so the integrand is `1`
almost everywhere (Lebesgue differentiation of `t' ↦ t'`). For each `z ∈ ℤ²` the speed `m_{ρ,z}(v) = ∑_e c_{e-z} |∂_v b_{ρ,v}(e)|` is measurable and bounded (`2^{-‖z‖₁} ≤ c_{e-z}/c_e ≤ 2^{‖z‖₁}`),
so `r_{ρ,z}(t) = ∫_0^t m_{ρ,z}` has `r'_{ρ,z}(t) = m_{ρ,z}(t)` at almost every `t` (Lebesgue differentiation); the conditions are countably many (edges `e`, shifts `z`) and are intersected. -/
theorem marked_goodTimes_full_measure (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xint D) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
      volume (Ioo 0 (D.L ω ρ) \ D.goodTimes ω ρ) = 0 ∧
      ∀ e : EdgeIndex, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ D.L ω ρ →
        eVariationOn (fun r => edgeValue (D.b ω ρ r) e) (Icc s t) =
          ENNReal.ofReal (∫ v in s..t, |deriv (fun r => edgeValue (D.b ω ρ r) e) v|) := by
  exact Wired.F714 P hP hμ hQ hC hJ hO Ms Xint D hD

/-- **`a_{ρ,t}` is constant along `b_{ρ,t}`-tight edges**. For data `D` with `IsMarkedVarParam`, almost surely, for
every `ρ ∈ 𝒥_int^+(ω)`, every `t ∈ K_ρ(ω) ∩ 𝒟_ρ(ω)` and every oriented nearest-neighbour edge `(x, y)` (`grid.Adj x y`) that is `b_{ρ,t}`-tight (`b_{ρ,t}(x, y) = T_ω(x, y)`):
`a_{ρ,t}(y) = a_{ρ,t}(x)`, with `a_{ρ,t} = Profile (D.bAt ρ) ω t`. (Constancy along a `b_{ρ,t}`-tight path, i.e. a path all of whose edges are tight, follows by induction on its length.)
Uses: `marked_additive_dominated_lipschitz` (additivity and domination `b_{ρ,v}(x, y) ≤ T_ω(x, y)` for all `v ∈ [0, 𝔏_ρ]`), `marked_goodTimes_full_measure` (differentiability at `t ∈ 𝒟_ρ`), `AhlbergHoffman.A2.PartB.CornerFlux.profile_eq_along_tight`
(the per-`ω` version for a `VariationPath`), Fermat's rule (`IsLocalMax.deriv_eq_zero`). Proof: for an adjacent pair `(x, y)`, `|b_{ρ,v}(x, y)| ≤ T_ω(x, y)` for every `v ∈ [0, 𝔏_ρ]`
(domination), with equality `b_{ρ,t}(x, y) = T_ω(x, y)` at the interior point `t ∈ (0, 𝔏_ρ)`, so `v ↦ b_{ρ,v}(x, y)` attains a local maximum at `t`; it is differentiable there
(`t ∈ 𝒟_ρ`: the coordinate along `(x, y)` is `± edgeValue`), so its derivative vanishes. By additivity `b_{ρ,v}(x, y) = b_{ρ,v}(0, y) - b_{ρ,v}(0, x)` for `v` near `t`, hence
`a_{ρ,t}(y) - a_{ρ,t}(x) = ∂_v b_{ρ,v}(x, y)|_{v=t} = 0`. -/
theorem marked_profile_eq_along_tight (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xint D) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
      ∀ t ∈ D.goodTimes ω ρ ∩ varNodes C J O ω ρ, ∀ x y : Vertex, grid.Adj x y →
        D.b ω ρ t x y = (passageTime ω x y : ℝ) →
          Profile (D.bAt ρ) ω t y = Profile (D.bAt ρ) ω t x := by
  exact Wired.F715 P hP hμ hQ hC hJ hO Ms Xint D hD

/-- **The profile on a gap**. For data `D` with `IsMarkedVarParam`, almost surely, for every `ρ ∈ 𝒥_int^+(ω)`, every gap
`(l, r)` of `(0, 𝔏_ρ) ∖ K_ρ` (`l = 0` or `l ∈ K_ρ`, `r = 𝔏_ρ` or `r ∈ K_ρ`, `l < r`, `(l, r) ⊆ (0, 𝔏_ρ) ∖ K_ρ`) and every `t ∈ (l, r) ∩ 𝒟_ρ(ω)`: `a_{ρ,t}(x) = (b_{ρ,r}(0, x) -
b_{ρ,l}(0, x))/(r - l)` for all `x`, and for every oriented edge `(x, y)`: if `(x, y)` is `b_{ρ,r}`-tight (`b_{ρ,r}(x, y) = T_ω(x, y)`) then `a_{ρ,t}(x) ≤ a_{ρ,t}(y)` (`a_{ρ,t}` is nondecreasing along
`b_{ρ,r}`-tight paths), and if `(x, y)` is `b_{ρ,l}`-tight then `a_{ρ,t}(y) ≤ a_{ρ,t}(x)` (nonincreasing along `b_{ρ,l}`-tight paths). Uses: the specification `hD`
(`affine_on_gaps`), `marked_additive_dominated_lipschitz` (domination `|b_{ρ,v}(x, y)| ≤ T_ω(x, y)`, additivity), `AhlbergHoffman.A2.PartB.CornerFlux.profile_eq_chord` (per-`ω` analogue). Proof: on `[l, r]` the function `v ↦ b_{ρ,v}(0, x)` is
affine with slope `(b_{ρ,r}(0, x) - b_{ρ,l}(0, x))/(r - l)`, so its derivative at every interior `t` is that slope, which is `a_{ρ,t}(x)`. By additivity `a_{ρ,t}(y) - a_{ρ,t}(x) = (b_{ρ,r}(x, y) -
b_{ρ,l}(x, y))/(r - l)`; if `b_{ρ,r}(x, y) = T_ω(x, y)` then `b_{ρ,r}(x, y) ≥ b_{ρ,l}(x, y)` by domination `b_{ρ,l}(x, y) ≤ T_ω(x, y)`, so the difference is `≥ 0`, and symmetrically
if `b_{ρ,l}(x, y) = T_ω(x, y)` then `b_{ρ,l}(x, y) ≥ b_{ρ,r}(x, y)` and the difference is `≤ 0`. -/
theorem marked_profile_on_gap (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xint D) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ l r : ℝ,
      (l = 0 ∨ l ∈ varNodes C J O ω ρ) → (r = D.L ω ρ ∨ r ∈ varNodes C J O ω ρ) → l < r →
      Ioo l r ⊆ Ioo 0 (D.L ω ρ) \ varNodes C J O ω ρ → ∀ t ∈ Ioo l r ∩ D.goodTimes ω ρ,
        (∀ x : Vertex, Profile (D.bAt ρ) ω t x = (D.b ω ρ r 0 x - D.b ω ρ l 0 x) / (r - l)) ∧
        ∀ x y : Vertex, grid.Adj x y →
          (D.b ω ρ r x y = (passageTime ω x y : ℝ) → Profile (D.bAt ρ) ω t x ≤ Profile (D.bAt ρ) ω t y) ∧
          (D.b ω ρ l x y = (passageTime ω x y : ℝ) → Profile (D.bAt ρ) ω t y ≤ Profile (D.bAt ρ) ω t x) := by
  exact Wired.F716 P hP hμ hQ hC hJ hO Ms Xint D hD

/-- **The multi-variation bound `∑_{ρ ∈ 𝒥_int^+(ω)} ∫_0^{𝔏_ρ} |a_{ρ,t}(y) - a_{ρ,t}(x)| dt ≤ 4 T_ω(x, y)`**. For data `D` with `IsMarkedVarParam`,
almost surely, for all vertices `x, y`: the sum over `ρ ∈ 𝒥_int^+(ω)` (the subtype, in `[0, ∞]`) of the Lebesgue integrals `∫⁻_{(0, D.L ω ρ)} ofReal |a_{ρ,t}(y) - a_{ρ,t}(x)| dt` is at most `ofReal (4 T_ω(x, y))`.
Uses: `jumpSet_subset_smooth_acc` (`ρ ∈ 𝒥(ω) ⊆ D_sm ∩ int J ∩ D_acc^- ∩ D_acc^+` almost surely, which the results below require at `ρ ∈ 𝒥_int^+(ω)`), `marked_additive_dominated_lipschitz`, `marked_variation_identity`, `marked_goodTimes_full_measure` (differentiability a.e. and absolute continuity), the chain bound of `sum_varLength_le` (the concatenation argument with `AhlbergHoffman.A2.PartA.sum_abs_busemann_sub_le`, `cutOrder_chain`, `ae_tendsto_canonicalRays_oneSided`, `ae_tendsto_canonicalCocycles_oneSided`, `oneSided_eq_min_max_labelRays`, `G_{ρ+} ≺ G_{ρ-}`),
`AhlbergHoffman.A2.PartB.CornerFlux.derivative_integrals` (the per-`ω` analogue). Proof: by additivity `a_{ρ,t}(y) - a_{ρ,t}(x) = ∂_t b_{ρ,t}(x, y)` at every `t` where `b_{ρ,·}(0, x)`, `b_{ρ,·}(0, y)` are differentiable
(almost every `t`, `marked_goodTimes_full_measure`), and `t ↦ b_{ρ,t}(x, y)` is Lipschitz (finite sum of edge coordinates along a path from `x` to `y`), so `∫_0^{𝔏_ρ} |a_{ρ,t}(y) - a_{ρ,t}(x)| dt = Var_{[0, 𝔏_ρ]} b_{ρ,·}(x, y)` (absolute continuity).
Then `Var_{[0, 𝔏_ρ]} b_{ρ,·}(x, y) ≤ Var_{𝒯_ρ} B_·(x, y)` (the pair version of the variation identity: the variation of the continuous function `t ↦ b_{ρ,t}(x, y)` on `K_ρ` is the supremum over the
dense set of values `V_ρ(𝒯_ρ)`, where it equals the chain variation of `B_g(x, y)`, and the affine filling of the gaps adds no variation), and `∑_ρ Var_{𝒯_ρ} B_·(x, y) ≤ 4 T_ω(x, y)` by the concatenation argument of `sum_varLength_le` (disjoint-interior intervals, `sum_abs_busemann_sub_le`; with `ρ ∈ 𝒥(ω) ⊆ D_sm ∩ int J ∩ D_acc^- ∩ D_acc^+` almost surely, `jumpSet_subset_smooth_acc`). -/
theorem marked_sum_integral_abs_profile_sub_le (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xint D) :
    ∀ᵐ ω ∂P, ∀ x y : Vertex, ∑' ρ : jumpSetIntPlus P μ J O Ms Xint ω,
      ∫⁻ t in Ioo 0 (D.L ω ρ), ENNReal.ofReal |Profile (D.bAt ρ) ω t y - Profile (D.bAt ρ) ω t x| ≤
        ENNReal.ofReal (4 * (passageTime ω x y : ℝ)) := by
  exact Wired.F717 P hP hμ hQ hC hJ hO Ms Xint D hD

/-- **The integral of the profile difference: `∫_0^{𝔏_ρ} (a_{ρ,t}(y) - a_{ρ,t}(x)) dt = (B_{ρ-} - B_{ρ+})(x, y)`**. For data `D` with `IsMarkedVarParam`, almost surely, for every
`ρ ∈ 𝒥_int^+(ω)` and all vertices `x, y`: `∫_0^{D.L ω ρ} (a_{ρ,t}(y) - a_{ρ,t}(x)) dt = B_{ρ-}(x, y) - B_{ρ+}(x, y)` (`O.Bm ρ ω x y - O.Bp ρ ω x y`). Uses: `marked_additive_dominated_lipschitz` (Lipschitz, additivity), `marked_endpoint_cocycles`
(`b_{ρ,0} = B_{ρ+}`, `b_{ρ,𝔏_ρ} = B_{ρ-}`), `marked_goodTimes_full_measure` (`a.e.` differentiability), the fundamental theorem of calculus for Lipschitz (absolutely continuous) functions
(`intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, or `LipschitzOnWith.ae_differentiableWithinAt`), `AhlbergHoffman.A2.PartB.CornerFlux.derivative_integrals`. Proof: by additivity `a_{ρ,t}(y) - a_{ρ,t}(x) = ∂_t b_{ρ,t}(x, y)`
for almost every `t` (`marked_goodTimes_full_measure`), and `t ↦ b_{ρ,t}(x, y)` is Lipschitz, hence absolutely continuous, so the integral is `b_{ρ,𝔏_ρ}(x, y) - b_{ρ,0}(x, y) = B_{ρ-}(x, y) - B_{ρ+}(x, y)` (`marked_endpoint_cocycles`). -/
theorem marked_integral_profile_sub_eq (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xint D) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ x y : Vertex,
      ∫ t in (0 : ℝ)..D.L ω ρ, (Profile (D.bAt ρ) ω t y - Profile (D.bAt ρ) ω t x) =
        O.Bm ρ ω x y - O.Bp ρ ω x y := by
  exact Wired.F718 P hP hμ hQ hC hJ hO Ms Xint D hD

end AhlbergHoffman.A2.PartF
