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
# Covariance of the variation parametrization and the divergence dichotomy

Two parts of the variation-parametrization lemma: the covariance under `θ_z` (the reparametrization `r_{ρ,z}` and the
invariance of the measure), and the endpoint-divergence sets `D_±(ω, ρ)` (root independence, monotonicity, the dichotomy).
The measurability and covariance of `t^±` and `D_±` are in `VarParamGraph.lean`.

Conventions: those of `VarParam.lean`. The data are `D : MarkedVarData` with `hD : IsMarkedVarParam P μ C J O Ms Xint D`; `a_{ρ,t} = Profile (D.bAt ρ) ω t`,
`m_{ρ,z} = mShift (D.bAt ρ) ω z`, `r_{ρ,z} = rParam (D.lAt ρ) (D.bAt ρ) ω z`, `𝒟_ρ(ω) = D.goodTimes ω ρ`, `K_ρ(ω) = varNodes C J O ω ρ`, `D_±(ω, ρ) = D.divPlus/divMinus C J O ω ρ`
(root `0`), `‖z‖₁ = z.1.natAbs + z.2.natAbs`, `(θ_z ω)_e = ω_{e+z}` is `latticeShift z ω`, `g - z` and `g + z` are the vertexwise translates of a ray. The
covariance statements are used with `D.L (latticeShift z ω) ρ`, `D.b (latticeShift z ω) ρ`: they are meaningful because `𝒥_int^+(θ_z ω) = 𝒥_int^+(ω)` almost surely, for any
`Xint` (the clause `∃ z', (θ_{z'} ω, ρ) ∈ Xint` is invariant under `ω ↦ θ_z ω` by `θ_{z'} θ_z = θ_{z + z'}`; anchoring, global coalescence and `B_{ρ+} ≠ B_{ρ-}` are
invariant by the covariance of `O`) and the specification `hD` holds at `θ_z ω` almost surely (`hP.ergodic.1`: `P` is `θ_z`-invariant); the proofs use this without
repeating it. The statements that use the anchoring of `𝒥_int^+` take the constants of clause (vii) with `Ms = M_*`, `A₀ > 6 μ(e₁)` as in `AnchoredExcess.lean`;
`marked_dichotomy` also takes `Xint ⊆ palmIntPlus μ C J t₀ H₀ O` (through `exists_mem_varNodes_Ioo`).

The statement "`(ω, ρ, t, s) ↦ (θ_z ω, ρ, r_{ρ,z}(t), (s - a_{ρ,t}(z))/m_{ρ,z}(t))` preserves `P(dω) ∑_{ρ ∈ 𝒥_int^+(ω)} 1_{0<t<𝔏_ρ(ω)} dt ds`" is stated as an identity of lower
integrals of arbitrary measurable functions (`marked_lintegral_markedShift`): it needs no measurability of `𝒥_int^+` and no `Measure.bind`. The translated profile law `TransAt`,
which the proof that `S` preserves the measure on `Σ_var` needs, is `marked_transAt_of_mem_goodTimes` (`PartB.CornerFlux.Cur.TransAt (D.lAt ρ) (D.bAt ρ) z ω t` for `ρ ∈ 𝒥_int^+(ω)`, `t ∈ 𝒟_ρ(ω)`), together with
`marked_rParam_image_goodTimes` (`r_{ρ,z}(t) ∈ 𝒟_ρ(θ_z ω)`) and `marked_rParam_comp` (`r_{ρ,w}^{θ_z ω} ∘ r_{ρ,z}^ω = r_{ρ,z+w}^ω`, for the iterates of `S`).

Remarks. (1) `r_{ρ,z}(𝒟_ρ(ω)) = 𝒟_ρ(θ_z ω)` needs `r_{ρ,w}^{θ_z ω} ∘ r_{ρ,z}^ω = r_{ρ,z+w}^ω` (to show that `r_{ρ,z}(t)` satisfies
`r'_{ρ,w} = m_{ρ,w}` at the shifted time for all `w`, and for the converse inclusion): `marked_rParam_comp`. (2) The halves `0 ∉ D_+` and
`𝔏_ρ ∉ D_-` need `F_y^+(G_{ρ+}(y)) = 0`, `F_y^-(G_{ρ-}(y)) = 0` (a ray calibrated by its own cocycle has zero excess): `marked_endpoints_mem_div`. (3) The choice of
`k₀` in the monotonicity of `D_+` uses the divergence `(B_{ρ+} - B_{r⋆})(0, z) → +∞` along `G_{ρ+}(0)` (`tendsto_oneSided_sub_rStar`). The statement for `D_-` is not
obtained by a lattice symmetry of the data; its ingredients are the
mirror four-end step (with the monotonicity of `F^-`) and the mirror quadruple `(G_{ρ-}, G_{r⋆}, g_n, h_m)`, both covered by four-end nonalternation
(`AhlbergHoffman.A2.PartA.sum_abs_busemann_sub_le`). They are `fourEnd_busemann_inequality_minus` (the `-` end of `fourEnd_busemann_inequality`) and `divMinus_downSet` (`D_-`). (4) The dichotomy is false
without `K_ρ ∩ (0, 𝔏_ρ) ≠ ∅` (`exists_mem_varNodes_Ioo`): for `K_ρ = {0, 𝔏_ρ}` one has `t^- = 0`, `t^+ = 𝔏_ρ` and `0 ∈ D_- ∖ D_+`, `𝔏_ρ ∈ D_+ ∖ D_-` (`marked_endpoints_mem_div`);
`marked_dichotomy` takes the hypotheses of `exists_mem_varNodes_Ioo`. The two cases of
the proof (`V_ρ(g) ≤ l`, `V_ρ(g) ≥ r`) are the intermediate claims `exists_mem_divPlus_inter_divMinus_of_not_mem_divPlus` and
`exists_mem_divPlus_inter_divMinus_of_not_mem_divMinus` (some `V_ρ(g'') ∈ D_+ ∩ D_-`), stated separately.

The sets `D_±` and the points `t^±` are `MarkedVarData.divPlus`, `divMinus`, `tMinus`, `tPlus`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-- **`m_{ρ,z} ∈ [2^{-‖z‖₁}, 2^{‖z‖₁}]` almost everywhere and `r_{ρ,z}` is an increasing bi-Lipschitz bijection.**
For data `D` with `IsMarkedVarParam` and `z ∈ ℤ²`, almost surely, for every `ρ ∈ 𝒥_int^+(ω)`: for Lebesgue-a.e. `t ∈ (0, 𝔏_ρ(ω))`, `2^{-‖z‖₁} ≤ m_{ρ,z}(t) ≤ 2^{‖z‖₁}`; the map `r_{ρ,z}`
is a bijection `[0, 𝔏_ρ(ω)] → [0, 𝔏_ρ(θ_z ω)]` (`BijOn`); and for `0 ≤ s ≤ t ≤ 𝔏_ρ(ω)`, `2^{-‖z‖₁}(t - s) ≤ r_{ρ,z}(t) - r_{ρ,z}(s) ≤ 2^{‖z‖₁}(t - s)` (so it is strictly increasing and bi-Lipschitz).
Uses: `marked_goodTimes_full_measure` (`∑_e c_e |∂_t b_{ρ,t}(e)| = 1` a.e.; the identity `r_{ρ,z}(t) = ∫_0^t m_{ρ,z}` is the definition `rParam`), `marked_varValue_shift` (the endpoint values `r_{ρ,z}(0) = 0`,
`r_{ρ,z}(𝔏_ρ(ω)) = 𝔏_ρ(θ_z ω)`), `marked_additive_dominated_lipschitz` (Lipschitz, so `m_{ρ,z}` is locally integrable), `AhlbergHoffman.A2.PartB.CornerFlux.Marked.speed_bounds` (the per-`ω` analogue), `PartB.CornerFlux.edgeCoeff`
(`2^{-‖z‖₁} c_e ≤ c_{e-z} ≤ 2^{‖z‖₁} c_e`). Proof: `‖x - z‖₁ ∈ [‖x‖₁ - ‖z‖₁, ‖x‖₁ + ‖z‖₁]` gives `2^{-‖z‖₁} c_e ≤ c_{e-z} ≤ 2^{‖z‖₁} c_e` for every edge `e`; multiplying by `|∂_t b_{ρ,t}(e)|` and summing,
`2^{-‖z‖₁} ∑_e c_e |∂_t b| ≤ m_{ρ,z}(t) ≤ 2^{‖z‖₁} ∑_e c_e |∂_t b|`, and the sum is `1` for almost every `t` (`marked_goodTimes_full_measure`). Integrating, `r_{ρ,z}(t) - r_{ρ,z}(s) = ∫_s^t m_{ρ,z}` lies in the stated window: `r_{ρ,z}`
is continuous, strictly increasing and bi-Lipschitz on `[0, 𝔏_ρ(ω)]`, so it is a bijection onto `[r_{ρ,z}(0), r_{ρ,z}(𝔏_ρ(ω))] = [0, 𝔏_ρ(θ_z ω)]` (intermediate value theorem and `marked_varValue_shift`). -/
theorem marked_rParam_bilipschitz (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xint D) (z : Vertex) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
      (∀ᵐ t ∂(volume.restrict (Ioo 0 (D.L ω ρ))),
        ((2 : ℝ) ^ (z.1.natAbs + z.2.natAbs))⁻¹ ≤ mShift (D.bAt ρ) ω z t ∧
          mShift (D.bAt ρ) ω z t ≤ (2 : ℝ) ^ (z.1.natAbs + z.2.natAbs)) ∧
      BijOn (rParam (D.lAt ρ) (D.bAt ρ) ω z) (Icc 0 (D.L ω ρ)) (Icc 0 (D.L (latticeShift z ω) ρ)) ∧
      ∀ s ∈ Icc 0 (D.L ω ρ), ∀ t ∈ Icc 0 (D.L ω ρ), s ≤ t →
        ((2 : ℝ) ^ (z.1.natAbs + z.2.natAbs))⁻¹ * (t - s) ≤
            rParam (D.lAt ρ) (D.bAt ρ) ω z t - rParam (D.lAt ρ) (D.bAt ρ) ω z s ∧
          rParam (D.lAt ρ) (D.bAt ρ) ω z t - rParam (D.lAt ρ) (D.bAt ρ) ω z s ≤
            (2 : ℝ) ^ (z.1.natAbs + z.2.natAbs) * (t - s) := by
  exact Wired.F719 P hP hμ hQ hC hJ hO Ms Xint D hD z

/-- **The cocycle identity of the reparametrizations.** For data `D` with `IsMarkedVarParam` and `z, w ∈ ℤ²`, almost
surely, for every `ρ ∈ 𝒥_int^+(ω)` and `t ∈ [0, 𝔏_ρ(ω)]`: `r_{ρ,w}^{θ_z ω}(r_{ρ,z}^ω(t)) = r_{ρ,z+w}^ω(t)`. Uses: `marked_rParam_bilipschitz`, `marked_b_covariant`
(`b^{θ_z ω}_{ρ, r_{ρ,z}(t)}(x, y) = b^ω_{ρ,t}(x + z, y + z)`), `marked_goodTimes_full_measure`
(differentiability a.e. and `r' = m`), `AhlbergHoffman.A2.PartB.CornerFlux.Cur.rParam_rParam` (the per-`ω` analogue, `Current/Round.lean`), `Cur.ae_deriv_chain`, `PartB.CornerFlux.shiftEdge`, `tsum_edgeAdd`-type reindexing of
`∑_e c_{e - z - w}`. Proof: both sides are Lipschitz in `t` on `[0, 𝔏_ρ(ω)]` and vanish at `t = 0`; for almost every `t` the chain rule (`r_{ρ,z}` is bi-Lipschitz with `r'_{ρ,z} = m_{ρ,z}` a.e.,
and `b^{θ_z ω}_{ρ,r_{ρ,z}(t)}(e) = b^ω_{ρ,t}(e + z)`, `marked_b_covariant`) gives `m_{ρ,w}^{θ_z ω}(r_{ρ,z}(t)) r'_{ρ,z}(t) = ∑_e c_{e-w} |∂_t b^ω_{ρ,t}(e + z)| = ∑_e c_{e-z-w} |∂_t b^ω_{ρ,t}(e)| = m_{ρ,z+w}^ω(t)`
(the weights satisfy `c_{(e - w)} ∘ (· - z)`: reindex `e ↦ e - z`); two Lipschitz functions with the same derivative a.e. and the same value at `0` coincide. -/
theorem marked_rParam_comp (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xint D) (z w : Vertex) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ t ∈ Icc 0 (D.L ω ρ),
      rParam (D.lAt ρ) (D.bAt ρ) (latticeShift z ω) w (rParam (D.lAt ρ) (D.bAt ρ) ω z t) =
        rParam (D.lAt ρ) (D.bAt ρ) ω (z + w) t := by
  exact Wired.F720 P hP hμ hQ hC hJ hO Ms Xint D hD z w

/-- **`r_{ρ,z}(V_ρ^ω(g)) = V_ρ^{θ_z ω}(g - z)`.** For data `D` with `IsMarkedVarParam` and `z ∈ ℤ²`, almost surely, for every
`ρ ∈ 𝒥_int^+(ω)`, every ray `g ∈ 𝒯_ρ(ω)` and every `t ≥ 0` with `V_ρ^ω(g) = t` (`varValue C J O ω ρ g = ofReal t`): `V_ρ^{θ_z ω}(g - z) = ofReal (r_{ρ,z}(t))` (the translate `g - z` lies in `𝒯_ρ(θ_z ω)`, `countable_covariant_varFamily`).
Uses: `countable_covariant_varFamily` (covariance of `𝒯_ρ`), the covariance of `B_{ρ±}`, `G_{ρ±}` (the Busemann function of `g - z` in `θ_z ω` is `B_g(· + z, · + z)`, `R418.isBusemann_unique`), `marked_variation_identity` (the edgewise identity
`Var_{[0, V_ρ(g)]} b_{ρ,·}(e) = Var_{𝒯_ρ ∩ [G_{ρ+}, g]} B_·(e)`, from its proof), `marked_goodTimes_full_measure` (`Var = ∫ |∂ b|`), Tonelli for sums in `[0, ∞]`. Proof: by `marked_goodTimes_full_measure` and Tonelli, `r_{ρ,z}(t) = ∫_0^t ∑_e c_{e-z} |∂_v b_{ρ,v}(e)| dv =
∑_e c_{e-z} Var_{[0,t]} b_{ρ,·}(e)`, and for `t = V_ρ^ω(g)` the edgewise identity of `marked_variation_identity` turns this into `∑_e c_{e-z} Var_{𝒯_ρ(ω) ∩ [G_{ρ+}, g]} B_·(e)`. On the other side, covariance (`countable_covariant_varFamily`, the covariance of `B_{ρ±}` and `G_{ρ±}`, the cut order is
translation invariant) identifies the chains of `𝒯_ρ(θ_z ω)` below `g - z` (`⪯` at the root `0`, equivalently at any root, by `PartD.endsLE_congr`) with the translates of the chains of `𝒯_ρ(ω)` below `g`, and the Busemann
cocycles `B^{θ_z ω}_{g'-z}(e) = B^ω_{g'}(e + z)`; thus `V_ρ^{θ_z ω}(g - z) = ∑_e c_e Var_{𝒯_ρ(ω) ∩ [G_{ρ+}(z), g]} B_·(e + z)`, which after the reindexing `e ↦ e - z` is `∑_e c_{e-z} Var_{𝒯_ρ(ω) ∩ [G_{ρ+}(z), g]} B_·(e)`
and equals the previous expression because the chains start at the same end (coalescence of `G_{ρ+}(z)` and `G_{ρ+}(0)`). -/
theorem marked_varValue_shift (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xint D) (z : Vertex) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ g ∈ varFamily C J O ω ρ, ∀ t : ℝ, 0 ≤ t →
      varValue C J O ω ρ g = ENNReal.ofReal t →
        varValue C J O (latticeShift z ω) ρ (fun n => g n - z) =
          ENNReal.ofReal (rParam (D.lAt ρ) (D.bAt ρ) ω z t) := by
  exact Wired.F721 P hP hμ hQ hC hJ hO Ms Xint D hD z

/-- **`r_{ρ,z}(K_ρ(ω)) = K_ρ(θ_z ω)`.** For data `D` with `IsMarkedVarParam` and `z ∈ ℤ²`, almost surely, for every `ρ ∈ 𝒥_int^+(ω)`,
`r_{ρ,z} '' K_ρ(ω) = K_ρ(θ_z ω)` (`varNodes`). Uses: `marked_rParam_bilipschitz` (continuity, monotonicity, endpoints), `marked_varValue_shift` (`r_{ρ,z}(V^ω(g)) = V^{θ_z ω}(g - z)`),
`countable_covariant_varFamily` (every ray of `𝒯_ρ(θ_z ω)` is a translate `g - z` of a ray of `𝒯_ρ(ω)`),
`varNodes_endpoints_mem`, `marked_length_eq_toReal_varLength` (`K_ρ` is a compact subset of `[0, 𝔏_ρ]`). Proof: by `marked_varValue_shift` and `countable_covariant_varFamily`, `r_{ρ,z}` maps the set `V_ρ^ω(𝒯_ρ(ω))` of values onto `V_ρ^{θ_z ω}(𝒯_ρ(θ_z ω))` (every ray of `𝒯_ρ(θ_z ω)` is `g - z`
for a ray `g` of `𝒯_ρ(ω)`, and values of `V_ρ` are real by `sum_varLength_le`); `r_{ρ,z}` is continuous on the compact `K_ρ(ω) = cl V_ρ^ω(𝒯_ρ)` (`marked_rParam_bilipschitz`), so `r_{ρ,z}(cl S) = cl r_{ρ,z}(S)`, which is `K_ρ(θ_z ω)`. -/
theorem marked_rParam_image_varNodes (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xint D) (z : Vertex) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
      rParam (D.lAt ρ) (D.bAt ρ) ω z '' varNodes C J O ω ρ = varNodes C J O (latticeShift z ω) ρ := by
  exact Wired.F722 P hP hμ hQ hC hJ hO Ms Xint D hD z

/-- **`b^{θ_z ω}_{ρ,r_{ρ,z}(t)}(x, y) = b^ω_{ρ,t}(x + z, y + z)`.** For data `D` with `IsMarkedVarParam` and `z ∈ ℤ²`, almost surely, for every
`ρ ∈ 𝒥_int^+(ω)`, every `t ∈ [0, 𝔏_ρ(ω)]` and all vertices `x, y`: `D.b (θ_z ω) ρ (r_{ρ,z}(t)) x y = D.b ω ρ t (x + z) (y + z)`. Uses: `marked_rParam_bilipschitz`, `marked_varValue_shift`,
`marked_rParam_image_varNodes`, `countable_covariant_varFamily`, the covariance of `B_{ρ±}`, `G_{ρ±}`, `marked_additive_dominated_lipschitz` (continuity in `t` and
gap-affinity, `hD.continuous_on_nodes`, `hD.affine_on_gaps`), the specification `hD.at_family` at `ω` and at `θ_z ω`. Proof: for `t = V_ρ^ω(g)`, `g ∈ 𝒯_ρ(ω)`, `r_{ρ,z}(t) = V_ρ^{θ_z ω}(g - z)` (`marked_varValue_shift`), so `at_family` at `θ_z ω`
gives `b^{θ_z ω}_{ρ,r(t)} = B^{θ_z ω}_{g-z}`, whose value at `(x, y)` is `B_g(x + z, y + z) = b^ω_{ρ,t}(x + z, y + z)` (Busemann functions of translated rays). Both sides are continuous in `t` on `K_ρ(ω)`
(`r_{ρ,z}` is continuous and maps `K_ρ(ω)` onto `K_ρ(θ_z ω)`, `marked_rParam_image_varNodes`) and agree on the dense set of values, hence on `K_ρ(ω)`; across a gap `(l, r)` of `K_ρ(ω)` the image `(r_{ρ,z}(l), r_{ρ,z}(r))` is a gap of `K_ρ(θ_z ω)` (`marked_rParam_image_varNodes` and monotonicity of `r_{ρ,z}`); on the gap each `v ↦ b_{ρ,v}(e)` is affine, so `∂_v b_{ρ,v}(e)` is constant, `m_{ρ,z}` is constant there and `r_{ρ,z}` is affine on `[l, r]`; hence
both sides are affine functions of `t` (resp. of `s = r_{ρ,z}(t)`) on the gap that agree at its two endpoints, and so agree throughout. -/
theorem marked_b_covariant (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xint D) (z : Vertex) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ t ∈ Icc 0 (D.L ω ρ), ∀ x y : Vertex,
      D.b (latticeShift z ω) ρ (rParam (D.lAt ρ) (D.bAt ρ) ω z t) x y = D.b ω ρ t (x + z) (y + z) := by
  exact Wired.F723 P hP hμ hQ hC hJ hO Ms Xint D hD z

/-- **`r_{ρ,z}(𝒟_ρ(ω)) = 𝒟_ρ(θ_z ω)`.** For data `D` with `IsMarkedVarParam` and `z ∈ ℤ²`, almost surely, for every `ρ ∈ 𝒥_int^+(ω)`,
`r_{ρ,z} '' 𝒟_ρ(ω) = 𝒟_ρ(θ_z ω)` (`D.goodTimes`). Uses: `marked_rParam_bilipschitz`, `marked_rParam_comp`, `marked_b_covariant`, `marked_goodTimes_full_measure` (full measure of `𝒟_ρ`),
`AhlbergHoffman.A2.PartE.ae_rParam_mem_goodTimes_route`, `PartE.ae_goodTimes_covariant_route` (the
single-slope analogues for `VarData`, with the same proofs). Proof: let `t ∈ 𝒟_ρ(ω)` and `s = r_{ρ,z}(t)`; `s ∈ (0, 𝔏_ρ(θ_z ω))` (`marked_rParam_bilipschitz`), `r_{ρ,z}` has derivative `m_{ρ,z}(t) ≥ 2^{-‖z‖₁} > 0` at `t`
and a bi-Lipschitz inverse, so `r_{ρ,z}^{-1}` is differentiable at `s` with derivative `1/m_{ρ,z}(t)`. From `marked_b_covariant`, `b^{θ_z ω}_{ρ,s}(e) = b^ω_{ρ,r^{-1}(s)}(e + z)` near `s`, so every `b^{θ_z ω}_{ρ,·}(e)` is differentiable at `s`
with `∂_s b^{θ_z ω}_s(e) = ∂_t b^ω_t(e + z)/m_{ρ,z}(t)`; hence `∑_e c_e |∂_s b^{θ_z ω}_s(e)| = ∑_e c_{e-z} |∂_t b^ω_t(e)|/m_{ρ,z}(t) = 1` (reindex `e ↦ e - z`, the definition of `m_{ρ,z}`), and for every `w`,
`m^{θ_z ω}_{ρ,w}(s) = m^ω_{ρ,z+w}(t)/m_{ρ,z}(t)`. Finally `r_{ρ,w}^{θ_z ω} = r_{ρ,z+w}^ω ∘ r_{ρ,z}^{-1}` on `[0, 𝔏_ρ(θ_z ω)]` (`marked_rParam_comp`) is differentiable at `s` with derivative `m^ω_{ρ,z+w}(t)/m_{ρ,z}(t) = m^{θ_z ω}_{ρ,w}(s)`,
because `r_{ρ,z+w}^ω` has derivative `m^ω_{ρ,z+w}(t)` at the good time `t`. So `r_{ρ,z}(𝒟_ρ(ω)) ⊆ 𝒟_ρ(θ_z ω)`; conversely apply this at `θ_z ω` (almost surely in the full event, `P` is `θ_z`-invariant) with the shift `-z`, `θ_{-z} θ_z ω = ω`, and
`r_{ρ,-z}^{θ_z ω} ∘ r_{ρ,z}^ω = r_{ρ,0}^ω = id` on `[0, 𝔏_ρ(ω)]` (`marked_rParam_comp` with `w = -z`, `r_{ρ,0}(t) = ∫_0^t ∑_e c_e |∂_v b_{ρ,v}(e)| dv = t` by the variation identity, `marked_goodTimes_full_measure`). -/
theorem marked_rParam_image_goodTimes (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xint D) (z : Vertex) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
      rParam (D.lAt ρ) (D.bAt ρ) ω z '' D.goodTimes ω ρ = D.goodTimes (latticeShift z ω) ρ := by
  exact Wired.F724 P hP hμ hQ hC hJ hO Ms Xint D hD z

/-- **The translated profile law at the good times.** For data `D` with `IsMarkedVarParam` and `z ∈ ℤ²`,
almost surely, for every `ρ ∈ 𝒥_int^+(ω)` and every `t ∈ 𝒟_ρ(ω)`: `PartB.CornerFlux.Cur.TransAt (D.lAt ρ) (D.bAt ρ) z ω t`, i.e. `0 < m_{ρ,z}(t)`, `0 < r_{ρ,z}(t) < 𝔏_ρ(θ_z ω)` and
`a^{θ_z ω}_{ρ, r_{ρ,z}(t)}(x) = (a^ω_{ρ,t}(x + z) - a^ω_{ρ,t}(z))/m_{ρ,z}(t)` for every vertex `x`. This is the `TransAt` input of the proof that `S` and `S⁻¹` preserve the measure on `Σ_var`.
Uses: `marked_rParam_bilipschitz` (`m_{ρ,z}(t) ≥ 2^{-‖z‖₁} > 0` at a good time, `0 < r_{ρ,z}(t) < r_{ρ,z}(𝔏_ρ) = 𝔏_ρ(θ_z ω)` by strict monotonicity), `marked_b_covariant`, `AhlbergHoffman.A2.PartB.CornerFlux.Cur.ae_transAt` (the per-`ω` analogue),
`Cur.ae_deriv_chain`. Proof: positivity and the window are `marked_rParam_bilipschitz`. By `marked_b_covariant`, `b^{θ_z ω}_{ρ,s}(0, x) = b^ω_{ρ,r^{-1}(s)}(z, x + z) = b^ω_{ρ,r^{-1}(s)}(0, x + z) - b^ω_{ρ,r^{-1}(s)}(0, z)` (additivity, `marked_additive_dominated_lipschitz`) for `s` near `r_{ρ,z}(t)`; at the good time `t` the
inverse `r_{ρ,z}^{-1}` is differentiable at `s = r_{ρ,z}(t)` with derivative `1/m_{ρ,z}(t)` (the same argument as in the proof of `marked_rParam_image_goodTimes`) and every `b^ω_{ρ,·}(0, x)` is differentiable at `t`, so the chain rule gives
`a^{θ_z ω}_{ρ,s}(x) = (a_t(x + z) - a_t(z))/m_{ρ,z}(t)`. -/
theorem marked_transAt_of_mem_goodTimes (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xint D) (z : Vertex) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ t ∈ D.goodTimes ω ρ,
      Cur.TransAt (D.lAt ρ) (D.bAt ρ) z ω t := by
  exact Wired.F725 P hP hμ hQ hC hJ hO Ms Xint D hD z

/-- The map `(ω, ρ, t, s) ↦ (θ_z ω, ρ, r_{ρ,z}(t), (s - a_{ρ,t}(z))/m_{ρ,z}(t))` preserves `P(dω) ∑_{ρ ∈ 𝒥_int^+(ω)} 1_{0<t<𝔏_ρ(ω)} dt ds`. For data `D` with
`IsMarkedVarParam`, `z ∈ ℤ²` and every measurable `f : Config × Slope × ℝ × ℝ → [0, ∞]`: `∫⁻ ω, ∑_{ρ ∈ 𝒥_int^+(ω)} ∫⁻_{(0, 𝔏_ρ(ω)) × ℝ} f(θ_z ω, ρ, r_{ρ,z}(t), (s - a_{ρ,t}(z))/m_{ρ,z}(t)) d(t, s) dP =
∫⁻ ω, ∑_{ρ ∈ 𝒥_int^+(ω)} ∫⁻_{(0, 𝔏_ρ(ω)) × ℝ} f(ω, ρ, t, s) d(t, s) dP` (sums over the subtype of slopes, in `[0, ∞]`; `volume` the product Lebesgue measure on `ℝ²`; lower integrals, so no measurability of `𝒥_int^+` is
needed). Uses: `marked_rParam_bilipschitz` (bi-Lipschitz bijection, `m_{ρ,z} > 0` a.e.), `marked_goodTimes_full_measure` (`r'_{ρ,z} = m_{ρ,z}` at good times, full measure), `marked_b_covariant`,
`marked_transAt_of_mem_goodTimes`, `hP.ergodic.1` (`P` is `θ_z`-invariant), the covariance of `B_{ρ±}`, `G_{ρ±}`, `MeasureTheory.MeasurePreserving.lintegral_comp_emb`,
`MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul`, `AhlbergHoffman.A2.PartB.CornerFlux.measurePreserving_markedShift` (the single-slope version, `Marked.lean`). Proof: fix `ω` in the full event and `ρ ∈ 𝒥_int^+(ω)`. For fixed `t` the map
`s ↦ (s - a_{ρ,t}(z))/m_{ρ,z}(t)` is an affine bijection of `ℝ` with Jacobian `m_{ρ,z}(t)⁻¹` (`m_{ρ,z}(t) > 0` for almost every `t`, `marked_rParam_bilipschitz`), so `∫⁻_s f(θ_z ω, ρ, τ, (s - a)/m) ds = m_{ρ,z}(t) F(τ)` with `F(τ) =
∫⁻_{s'} f(θ_z ω, ρ, τ, s') ds'`, which is measurable in `τ` (Tonelli, `f` measurable). Then `∫⁻_{(0,𝔏_ρ(ω))} m_{ρ,z}(t) F(r_{ρ,z}(t)) dt = ∫⁻_{(0, 𝔏_ρ(θ_z ω))} F(τ) dτ` by the change of variables for the increasing bi-Lipschitz bijection
`r_{ρ,z}` with `r'_{ρ,z} = m_{ρ,z}` a.e. (`marked_rParam_bilipschitz`, `marked_goodTimes_full_measure`). So the inner term at `(ω, ρ)` for the left side is `G(θ_z ω, ρ) := ∫⁻_{(0,𝔏_ρ(θ_z ω)) × ℝ} f(θ_z ω, ρ, τ, s') d(τ, s')`, the inner term of the right side
is `G(ω, ρ)`, and `𝒥_int^+(θ_z ω) = 𝒥_int^+(ω)` almost surely (see the module docstring), so the left side is `∫⁻ S(θ_z ω) dP(ω)` with `S(ω') = ∑_{ρ ∈ 𝒥_int^+(ω')} G(ω', ρ)`, equal to `∫⁻ S dP` because `θ_z` is a
measurable equivalence preserving `P` (the identity holds for every function `S`, measurable or not). -/
theorem marked_lintegral_markedShift (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xint D) (z : Vertex)
    (f : Config × Slope × ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, (∑' ρ : jumpSetIntPlus P μ J O Ms Xint ω,
      ∫⁻ p in Ioo 0 (D.L ω ρ) ×ˢ (univ : Set ℝ),
        f (latticeShift z ω, ρ, rParam (D.lAt ρ) (D.bAt ρ) ω z p.1,
          (p.2 - Profile (D.bAt ρ) ω p.1 z) / mShift (D.bAt ρ) ω z p.1)) ∂P) =
    ∫⁻ ω, (∑' ρ : jumpSetIntPlus P μ J O Ms Xint ω,
      ∫⁻ p in Ioo 0 (D.L ω ρ) ×ˢ (univ : Set ℝ), f (ω, ρ, p.1, p.2)) ∂P := by
  exact Wired.F726 P hP hμ hQ hC hJ hO Ms Xint D hD z f hf

/-- **Root independence of `D_±`.** For data `D` with `IsMarkedVarParam`, almost surely, for every `ρ ∈ 𝒥_int^+(ω)` and every
`u ∈ K_ρ(ω)`: `u ∈ D_+(ω, ρ)` iff `(B_{ρ+} - b_{ρ,u})(x, z) → +∞` as `z → G_{ρ+}(x)` (along the vertices `G_{ρ+}(x)_m`, `divergesAlong`) for every `x ∈ ℤ²`, and `u ∈ D_-(ω, ρ)` iff
`(B_{ρ-} - b_{ρ,u})(x, z) → +∞` along `G_{ρ-}(x)` for every `x`. Uses: the global coalescence of `G_{ρ±}`, `marked_additive_dominated_lipschitz` (additivity of `B_{ρ±}` and of `b_{ρ,u}`, `u ∈ [0, 𝔏_ρ]`,
`marked_length_eq_toReal_varLength`), `hD`. Proof: the definition of
`D_±` uses the root `0`, so `⟸` is `x = 0`. For `⟹`, fix `x`; by global coalescence `G_{ρ±}(x)` and `G_{ρ±}(0)` share a tail: `G(x)_{k+j} = G(0)_{k'+j}` for all `j`; along it
`(B_{ρ±} - b_{ρ,u})(x, z) = (B_{ρ±} - b_{ρ,u})(x, 0) + (B_{ρ±} - b_{ρ,u})(0, z)` by additivity, the first term is a constant, so divergence along `G(0)` (the shifted sequence of vertices) is divergence of the same function along `G(x)`. -/
theorem marked_mem_div_iff_forall_root (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xint D) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ u ∈ varNodes C J O ω ρ,
      (u ∈ D.divPlus C J O ω ρ ↔
        ∀ x : Vertex, divergesAlong (O.Gp ρ ω x) (fun w => O.Bp ρ ω x w - D.b ω ρ u x w)) ∧
      (u ∈ D.divMinus C J O ω ρ ↔
        ∀ x : Vertex, divergesAlong (O.Gm ρ ω x) (fun w => O.Bm ρ ω x w - D.b ω ρ u x w)) := by
  exact Wired.F727 P hP hμ hQ hC hJ hO Ms Xint D hD

/-- **`V_ρ(g) ∈ D_± ⟺ F_y^±(g) = +∞`.** For data `D` with `IsMarkedVarParam`, almost surely, for every `ρ ∈ 𝒥_int^+(ω)`, every ray
`g ∈ 𝒯_ρ(ω)` rooted at `y = g 0` and every `t ≥ 0` with `V_ρ(g) = t`: `t ∈ D_+(ω, ρ) ⟺ F_y^+(g) = +∞` and `t ∈ D_-(ω, ρ) ⟺ F_y^-(g) = +∞` (`canonExcessPlus`, `canonExcessMinus` at the root `g 0`, with `h : g ∈ rays ω (g 0)`).
Uses: `marked_mem_div_iff_forall_root` (root independence: the divergence can be tested at the root `y = g 0`), `B_{ρ±}(y, z) = T_ω(y, z)` for `z` on `G_{ρ±}(y)` (from `B_{G_{ρ±}(y)} = B_{ρ±}` and tightness,
`oneSided_isCalibratedGraph`), `varValue_oneSided_eq`, `marked_additive_dominated_lipschitz` (`b_{ρ,V_ρ(g)} = B_g`,
`hD.at_family`), `varNodes_endpoints_mem`. Proof: `V_ρ(g) = ofReal t` with `t ∈ [0, 𝔏_ρ]` (`varNodes_endpoints_mem`) lies in `K_ρ` and `b_{ρ,t} = B_g` (`at_family`), so by `marked_mem_div_iff_forall_root` `t ∈ D_+` iff `(B_{ρ+} - B_g)(y, G_{ρ+}(y)_m) → +∞`; on `G_{ρ+}(y)` one has `B_{ρ+}(y, z) = T_ω(y, z)`, so `(B_{ρ+} -
B_g)(y, z) = T_ω(y, z) - B_g(y, z) = d_{B_g}(y, z)` (`rayDefect`). The sequence `m ↦ d_{B_g}(y, G_{ρ+}(y)_m)` is nondecreasing (`d(y, z') - d(y, z) = T(z, z') - B_g(z, z') ≥ 0` for `z, z'` consecutive on a geodesic, by domination
`B_g ≤ T`), so it tends to `+∞` iff its supremum `F_y^+(g) = sup_{z ∈ V(G_{ρ+}(y))} d_{B_g}(y, z)` is `+∞` (`canonExcessPlus_eq_iSup_nat`); the same for `-`. -/
theorem marked_mem_div_iff_canonExcess_eq_top (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xint D) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ g (hg : g ∈ varFamily C J O ω ρ), ∀ t : ℝ, 0 ≤ t →
      varValue C J O ω ρ g = ENNReal.ofReal t →
        (t ∈ D.divPlus C J O ω ρ ↔ canonExcessPlus O ω (g 0) ρ g hg.1 = ⊤) ∧
        (t ∈ D.divMinus C J O ω ρ ↔ canonExcessMinus O ω (g 0) ρ g hg.1 = ⊤) := by
  exact Wired.F728 P hP hμ hQ hC hJ hO Ms Xint D hD

/-- **`0 ∈ D_- ∖ D_+` and `𝔏_ρ ∈ D_+ ∖ D_-`.** Assume A2 with the constants `t₀, δ₀, γ` of clause (vii), `Ms = M_*` and `A₀ > 6 μ(e₁)`.
For data `D` with `IsMarkedVarParam`, almost surely, for every `ρ ∈ 𝒥_int^+(ω)`: `0 ∈ D_-(ω, ρ)`, `0 ∉ D_+(ω, ρ)`, `D.L ω ρ ∈ D_+(ω, ρ)` and `D.L ω ρ ∉ D_-(ω, ρ)`. Uses: `marked_mem_div_iff_canonExcess_eq_top`,
`boundary_divergence_left` and `boundary_divergence_right` (`F_x^+(G_{ρ-}(x)) = +∞` if `ρ` is
anchored on the left at `x` and `G_{ρ+}(x) ≠ G_{ρ-}(x)`, `F_x^-(G_{ρ+}(x)) = +∞` if anchored on the right), the strict end order `G_{ρ+}(0) ≠ G_{ρ-}(0)`, `varValue_oneSided_eq` (`V_ρ(G_{ρ+}(0)) = 0`, `V_ρ(G_{ρ-}(0)) = 𝔏_ρ`),
`marked_length_eq_toReal_varLength`
(`D.L ω ρ = 𝔏_ρ`), `oneSided_isCalibratedGraph` (`G_{ρ±}(0)` is a ray, tight for `B_{ρ±}`), `jumpSetIntPlus` (two-sided anchoring at `x = 0`). Proof: `G_{ρ+}(0) ≠ G_{ρ-}(0)` (strict end order), and `ρ ∈ 𝒥_int^+(ω)` is anchored on both sides at `0`, so
`boundary_divergence_right` gives
`F_0^-(G_{ρ+}(0)) = +∞` and `boundary_divergence_left` gives `F_0^+(G_{ρ-}(0)) = +∞`; by `marked_mem_div_iff_canonExcess_eq_top` with `g = G_{ρ+}(0)` (`V_ρ = 0`) `0 ∈ D_-`, and with `g = G_{ρ-}(0)` (`V_ρ = 𝔏_ρ`) `𝔏_ρ ∈ D_+`. For the other halves: `F_0^+(G_{ρ+}(0)) = sup_z d_{B_{G_{ρ+}(0)}}(0, z)
= 0` because `B_{G_{ρ+}(0)} = B_{ρ+}` is tight along `G_{ρ+}(0)` (`B_{ρ+}(0, z) = T_ω(0, z)` for `z` on the ray, so every defect is `0`), hence `≠ +∞` and `0 ∉ D_+` by `marked_mem_div_iff_canonExcess_eq_top`; likewise `F_0^-(G_{ρ-}(0)) = 0` and `𝔏_ρ ∉ D_-`. -/
theorem marked_endpoints_mem_div (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1) (hA₀ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (Xint : Set (Config × Slope)) (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xint D) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
      (0 ∈ D.divMinus C J O ω ρ ∧ 0 ∉ D.divPlus C J O ω ρ) ∧
      (D.L ω ρ ∈ D.divPlus C J O ω ρ ∧ D.L ω ρ ∉ D.divMinus C J O ω ρ) := by
  exact Wired.F729 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ Xint D hD

/-- **`D_+(ω, ρ)` is an up-set in `K_ρ(ω)`.** For data `D` with `IsMarkedVarParam`, almost surely, for every `ρ ∈ 𝒥_int^+(ω)` and all
`u₁, u₂ ∈ K_ρ(ω)`: if `u₁ < u₂` and `u₁ ∈ D_+(ω, ρ)` then `u₂ ∈ D_+(ω, ρ)`. Uses: `fourEnd_busemann_inequality` (for rays `γ ⪯ γ'` in `𝓘_ρ(x)`, `γ ≠ γ'`, `γ ≠ G_{ρ+}(x)`, `z ∈ V(G_{ρ+}(x))`: `(B_{ρ+} - B_{γ'})(x, z) ≥
min((B_{ρ+} - B_γ)(x, z), (B_{ρ+} - B_{r⋆})(x, z))`), `tendsto_oneSided_sub_rStar` (`(B_{ρ+} - B_{r⋆})(x, z) → +∞` along `G_{ρ+}(x)`, `ρ ∈ D_sm ∩ int(J)`, via `jumpSet_subset_smooth_acc`), `labelRays_eq_endInterval`,
`marked_additive_dominated_lipschitz` (`b_{ρ,V_ρ(g_n)} = B_{g_n}`,
continuity of `t ↦ b_{ρ,t}(0, z)` on `K_ρ`), `varValue_oneSided_eq`, `varNodes_endpoints_mem`, `countable_covariant_varFamily`, `marked_mem_div_iff_canonExcess_eq_top`. Proof: fix `K > 0` and choose `k₀` with `(B_{ρ+} - b_{ρ,u₁})(0, z) > K + 1` (as `u₁ ∈ D_+`) and `(B_{ρ+} - B_{r⋆})(0, z) > K + 1` (`tendsto_oneSided_sub_rStar`) for every `z = G_{ρ+}(0)_k`,
`k ≥ k₀`. Fix one `z = G_{ρ+}(0)_k`, `k ≥ k₀`. Since `K_ρ = cl V_ρ(𝒯_ρ)`, take `g_n, h_m ∈ 𝒯_ρ` with `V_ρ(g_n) → u₁`, `V_ρ(h_m) → u₂`; as `b_{ρ,V_ρ(g_n)} = B_{g_n} → b_{ρ,u₁}` pointwise (`marked_additive_dominated_lipschitz`), choose `n` (depending on `z`)
with `V_ρ(g_n) < (u₁ + u₂)/2` and `(B_{ρ+} - B_{g_n})(0, z) > K`, which forces `end(G_{ρ+}) ≺ end(g_n)` (the difference is positive and `B_{ρ+}(0, z) = T_ω(0, z)` on `G_{ρ+}(0)`, `oneSided_isCalibratedGraph`). For all large `m`, `V_ρ(h_m) > (u₁ + u₂)/2 > V_ρ(g_n)`,
which forces `end(g_n) ≺ end(h_m)` (`V_ρ` is nondecreasing in `⪯`, and a strict inequality forces a strict order). Replacing `g_n, h_m` by the rays from `0` with the same ends (all-root representatives; Busemann functions depend only on the end) and
`ρ`-labels `ρ` (`labelRays_eq_endInterval`), `fourEnd_busemann_inequality` for the strictly counterclockwise quadruple `(G_{ρ+}(0), g_n, h_m, G_{r⋆}(0))` at `(0, z)` gives `(B_{ρ+} - B_{h_m})(0, z) ≥ min((B_{ρ+} - B_{g_n})(0, z), (B_{ρ+} - B_{r⋆})(0, z)) > K`. Letting `m → ∞` (`marked_additive_dominated_lipschitz`),
`(B_{ρ+} - b_{ρ,u₂})(0, z) ≥ K` for every `z = G_{ρ+}(0)_k`, `k ≥ k₀`; as `K` is arbitrary, `(B_{ρ+} - b_{ρ,u₂})(0, G_{ρ+}(0)_k) → +∞`, i.e. `u₂ ∈ D_+`. -/
theorem divPlus_upSet (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xint D) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
      ∀ u₁ ∈ varNodes C J O ω ρ, ∀ u₂ ∈ varNodes C J O ω ρ, u₁ < u₂ →
        u₁ ∈ D.divPlus C J O ω ρ → u₂ ∈ D.divPlus C J O ω ρ := by
  exact Wired.F730 P hP hμ hQ hC hJ hO Ms Xint D hD

/-- **`D_-(ω, ρ)` is a down-set in `K_ρ(ω)`.** For data `D` with `IsMarkedVarParam`, almost surely, for every `ρ ∈ 𝒥_int^+(ω)` and all
`u₁, u₂ ∈ K_ρ(ω)`: if `u₁ < u₂` and `u₂ ∈ D_-(ω, ρ)` then `u₁ ∈ D_-(ω, ρ)`. Uses: `jumpSet_subset_smooth_acc` (`ρ ∈ 𝒥(ω) ⊆ D_sm ∩ int J ∩ D_acc^- ∩ D_acc^+` almost surely, which the lemmas below require at `ρ ∈ 𝒥_int^+(ω)`),
`tendsto_oneSided_sub_rStar` (its second conjunct: `(B_{ρ-} - B_{r⋆})(x, z) → +∞` along `G_{ρ-}(x)`), `canonExcessMinus_anti` and the mirror of `fourEnd_busemann_inequality` (for rays
`γ ⪯ γ'` in `𝓘_ρ(x)`, `γ ≠ γ'`, `γ' ≠ G_{ρ-}(x)`, `z ∈ V(G_{ρ-}(x))`: `(B_{ρ-} - B_γ)(x, z) ≥ min((B_{ρ-} - B_{γ'})(x, z), (B_{ρ-} - B_{r⋆})(x, z))`, the four-end inequality for the strictly counterclockwise quadruple `(G_{ρ-}(x), G_{r⋆}(x), γ, γ')`; stated as
`fourEnd_busemann_inequality_minus`), `labelRays_eq_endInterval`, `marked_additive_dominated_lipschitz`, `varValue_oneSided_eq`, `varNodes_endpoints_mem`, `countable_covariant_varFamily`,
`marked_mem_div_iff_canonExcess_eq_top`. Proof: the argument of `divPlus_upSet` with the roles of the two ends exchanged: suppose `u₁ < u₂` in `K_ρ` and `u₂ ∈ D_-`; (`ρ ∈ 𝒥(ω) ⊆ D_sm ∩ int J ∩ D_acc^- ∩ D_acc^+` almost surely, `jumpSet_subset_smooth_acc`, so
`tendsto_oneSided_sub_rStar` applies) fix `K > 0`, `k₀` with `(B_{ρ-} - b_{ρ,u₂})(0, z) > K + 1`
and `(B_{ρ-} - B_{r⋆})(0, z) > K + 1` for `z = G_{ρ-}(0)_k`, `k ≥ k₀`; fix one such `z`, take `g_n, h_m ∈ 𝒯_ρ` with `V_ρ(g_n) → u₁`, `V_ρ(h_m) → u₂`, choose `m` (depending on `z`) with `V_ρ(h_m) > (u₁ + u₂)/2` and `(B_{ρ-} - B_{h_m})(0, z) > K`
(forcing `end(h_m) ≺ end(G_{ρ-})`), then for large `n` `V_ρ(g_n) < (u₁ + u₂)/2 < V_ρ(h_m)` forces `end(g_n) ≺ end(h_m)`, and the mirror four-end inequality for `(G_{ρ-}, G_{r⋆}, g_n, h_m)` at `(0, z)` gives `(B_{ρ-} - B_{g_n})(0, z) ≥
min((B_{ρ-} - B_{h_m})(0, z), (B_{ρ-} - B_{r⋆})(0, z)) > K`; letting `n → ∞`, `(B_{ρ-} - b_{ρ,u₁})(0, z) ≥ K`, whence `u₁ ∈ D_-`. -/
theorem divMinus_downSet (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xint D) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
      ∀ u₁ ∈ varNodes C J O ω ρ, ∀ u₂ ∈ varNodes C J O ω ρ, u₁ < u₂ →
        u₂ ∈ D.divMinus C J O ω ρ → u₁ ∈ D.divMinus C J O ω ρ := by
  exact Wired.F731 P hP hμ hQ hC hJ hO Ms Xint D hD

/-- **The left case of the dichotomy.** Assume A2 with the constants `t₀, δ₀, γ`, `Ms = M_*`, `A₀ > 6 μ(e₁)`. For data `D` with `IsMarkedVarParam`, almost surely, for every
`ρ ∈ 𝒥_int^+(ω)`, every ray `g ∈ 𝒯_ρ(ω)` and every `t ∈ (0, 𝔏_ρ(ω))` with `V_ρ(g) = t` and `t ∉ D_+(ω, ρ)`: the set `D_+(ω, ρ) ∩ D_-(ω, ρ)` is nonempty (it contains `V_ρ(g'')` for the ray `g''` of the proof). Uses: `jumpSet_subset_smooth_acc`
(`ρ ∈ 𝒥(ω) ⊆ D_sm ∩ int J ∩ D_acc^- ∩ D_acc^+` almost surely, which the lemmas below require at `ρ ∈ 𝒥_int^+(ω)`), `marked_mem_div_iff_canonExcess_eq_top` (`t ∉ D_+ ⟺ F_y^+(g) < ∞`,
`V_ρ(g'') ∈ D_± ⟺ F_y^±(g'') = +∞`), `no_ray_between_of_finite_excess`, `exists_ray_above_of_finite_excess`, `single_exception_recovery_plus` (`F_y^+(h) < ∞` for `G_{ρ+}(y) ≺ h ≺ G_{ρ-}(y)` makes `h` the immediate successor of `G_{ρ+}(y)` and a limit from above in `𝓘_ρ(y)`),
`monotone_and_divergent_at_extremes` (`F_y^-(min_⪯ C) = +∞` for a `ρ`-admissible
cylinder `C` when `ρ` is anchored on the right at `y`), `labelRays_eq_endInterval` (`𝓘_ρ(y) = [G_{ρ+}(y), G_{ρ-}(y)]`), `varValue_oneSided_eq`, `varNodes_endpoints_mem`, the strict end order of `G_{ρ+}` and `G_{ρ-}`, the cut cylinders
(`PartD.exists_max_min_cyl`: order-convex compact cylinders with min and max, `PartD.mem_cyl_of_endsLE`, forks of two distinct rays are finite),
`jumpSetIntPlus` (two-sided anchoring at `y`). Proof: `g` is not `G_{ρ±}(y')` (as `0 < V_ρ(g) < 𝔏_ρ`, `varValue_oneSided_eq`) and not coalescent with either, so `g` is a cylinder extreme in `𝓘_ρ(y)` with `G_{ρ+}(y) ≺ g ≺ G_{ρ-}(y)` strictly (`V_ρ > 0` forces `end(g) ≠ end(G_{ρ+})`,
`V_ρ < 𝔏_ρ` forces `end(g) ≠ end(G_{ρ-})`). By `marked_mem_div_iff_canonExcess_eq_top`, `t ∉ D_+` gives `F_y^+(g) < ∞`; by `exists_ray_above_of_finite_excess` (applicable since `ρ ∈ 𝒥(ω) ⊆ D_sm ∩ int J ∩ D_acc^- ∩ D_acc^+` almost surely, `jumpSet_subset_smooth_acc`) with `m` past the forks of `g` with `G_{ρ±}(y)` and `G_{r⋆}(y)` there is `w ∈ Cyl_y(g[0, m]) ∩ 𝓘_ρ(y)` with `g ≺ w`, and `w ≺ G_{ρ-}(y)` since `w` agrees with
`g` on `m` steps. Take `m₁` past the forks of `w` with `g`, `G_{ρ±}(y)`, `G_{r⋆}(y)`: `C = Cyl_y(w[0, m₁])` is order-convex, nonempty, compact, contained in `(g, G_{ρ-}(y)) ⊆ 𝓘_ρ(y)`, hence `ρ`-admissible (`IsAdmissibleCyl`), and `g'' = min_⪯ C`
belongs to `𝒯_ρ(ω)` with `G_{ρ+}(y) ≺ g ≺ g'' ≺ G_{ρ-}(y)`. Since `g` lies strictly between `G_{ρ+}(y)` and `g''`, `no_ray_between_of_finite_excess` forbids `F_y^+(g'') < ∞` (it would make `g''` the immediate successor of `G_{ρ+}(y)`), so `F_y^+(g'') = +∞`; by `monotone_and_divergent_at_extremes` `F_y^-(g'') = +∞`
(`g'' = min_⪯ C`). By `marked_mem_div_iff_canonExcess_eq_top`, `V_ρ(g'') ∈ D_+ ∩ D_-`. -/
theorem exists_mem_divPlus_inter_divMinus_of_not_mem_divPlus (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {O : OneSided} (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ)
    (Ms : ℝ) (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1) (hA₀ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (Xint : Set (Config × Slope)) (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xint D) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ g ∈ varFamily C J O ω ρ, ∀ t : ℝ,
      0 < t → t < D.L ω ρ → varValue C J O ω ρ g = ENNReal.ofReal t → t ∉ D.divPlus C J O ω ρ →
        (D.divPlus C J O ω ρ ∩ D.divMinus C J O ω ρ).Nonempty := by
  exact Wired.F732 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ Xint D hD

/-- **The right case of the dichotomy** (the mirror of `exists_mem_divPlus_inter_divMinus_of_not_mem_divPlus`). Assume A2 with the constants `t₀, δ₀, γ`, `Ms = M_*`, `A₀ > 6 μ(e₁)`. For data `D` with `IsMarkedVarParam`,
almost surely, for every `ρ ∈ 𝒥_int^+(ω)`, every ray `g ∈ 𝒯_ρ(ω)` and every `t ∈ (0, 𝔏_ρ(ω))` with `V_ρ(g) = t` and `t ∉ D_-(ω, ρ)`: the set `D_+(ω, ρ) ∩ D_-(ω, ρ)` is nonempty. Uses: `jumpSet_subset_smooth_acc` (`ρ ∈ 𝒥(ω) ⊆ D_sm ∩ int J ∩ D_acc^- ∩ D_acc^+` almost surely,
which the lemmas below require at `ρ ∈ 𝒥_int^+(ω)`), `marked_mem_div_iff_canonExcess_eq_top`, `single_exception_recovery_minus` (`F_y^-(h) < ∞` makes `h` the
immediate predecessor of `G_{ρ-}(y)` and a limit from below in `𝓘_ρ(y)`), `monotone_and_divergent_at_extremes` (`F_y^+(max_⪯ C) = +∞` for a `ρ`-admissible cylinder `C` when `ρ` is anchored on the left at `y`), `labelRays_eq_endInterval`, `varValue_oneSided_eq`,
`varNodes_endpoints_mem`, the strict end order of `G_{ρ+}` and `G_{ρ-}`, the cut cylinders, `jumpSetIntPlus` (two-sided
anchoring). Proof: as `exists_mem_divPlus_inter_divMinus_of_not_mem_divPlus` with the order reversed (`ρ ∈ 𝒥(ω) ⊆ D_sm ∩ int J ∩ D_acc^- ∩ D_acc^+` almost surely, `jumpSet_subset_smooth_acc`): `t ∉ D_-` gives `F_y^-(g) < ∞` (`marked_mem_div_iff_canonExcess_eq_top`);
`single_exception_recovery_minus` gives `w ∈ Cyl_y(g[0, m]) ∩ 𝓘_ρ(y)` with `G_{ρ+}(y) ≺ w ≺ g` (a limit from below), a deep `ρ`-admissible cylinder `C = Cyl_y(w[0, m₁]) ⊆ (G_{ρ+}(y), g)` and
`g'' = max_⪯ C ∈ 𝒯_ρ(ω)` with `G_{ρ+}(y) ≺ g'' ≺ g ≺ G_{ρ-}(y)`. By `monotone_and_divergent_at_extremes`, `F_y^+(g'') = +∞` (`g'' = max_⪯ C`), and by `single_exception_recovery_minus` with `g` strictly between `g''` and `G_{ρ-}(y)`, `F_y^-(g'') = +∞`.
By `marked_mem_div_iff_canonExcess_eq_top`, `V_ρ(g'') ∈ D_+ ∩ D_-`. -/
theorem exists_mem_divPlus_inter_divMinus_of_not_mem_divMinus (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {O : OneSided} (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ)
    (Ms : ℝ) (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1) (hA₀ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (Xint : Set (Config × Slope)) (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xint D) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ g ∈ varFamily C J O ω ρ, ∀ t : ℝ,
      0 < t → t < D.L ω ρ → varValue C J O ω ρ g = ENNReal.ofReal t → t ∉ D.divMinus C J O ω ρ →
        (D.divPlus C J O ω ρ ∩ D.divMinus C J O ω ρ).Nonempty := by
  exact Wired.F733 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ Xint D hD

/-- **The divergence dichotomy.** Assume A2 with the constants `t₀, δ₀, γ`, `Ms = M_*`, `A₀ > 6 μ(e₁)` and `Xint ⊆ 𝒳_int^+` (`palmIntPlus`). For data `D` with
`IsMarkedVarParam`, almost surely, for every `ρ ∈ 𝒥_int^+(ω)`, every `t ∈ [0, 𝔏_ρ(ω)]` and any proofs `hl`, `hr` of the domains (`K_ρ ∩ [0, t] ≠ ∅`, `K_ρ ∩ [t, 𝔏_ρ] ≠ ∅`, which exist by `marked_length_eq_toReal_varLength`): either `{t^-, t^+} ⊆ D_+(ω, ρ)` or `{t^-, t^+} ⊆ D_-(ω, ρ)`,
where `t^- = tMinus … t hl = max(K_ρ ∩ [0, t])` and `t^+ = tPlus … t hr = min(K_ρ ∩ [t, 𝔏_ρ])`. Uses: `marked_length_eq_toReal_varLength`, `exists_mem_varNodes_Ioo`, `divPlus_upSet`, `divMinus_downSet`,
`exists_mem_divPlus_inter_divMinus_of_not_mem_divPlus`, `exists_mem_divPlus_inter_divMinus_of_not_mem_divMinus`, `marked_mem_div_iff_canonExcess_eq_top`, `varNodes_endpoints_mem`, `tMinus_mem`, `tPlus_mem`.
Proof: suppose neither inclusion holds; set `l = t^- ∈ K_ρ`,
`r = t^+ ∈ K_ρ`, so `0 ≤ l ≤ t ≤ r ≤ 𝔏_ρ` and `K_ρ ∩ (l, r) = ∅` (`tMinus_mem`, `tPlus_mem`, maximality and minimality). Then `l ∉ D_+` (if `l ∈ D_+` then `r ∈ D_+` by `divPlus_upSet`, giving `{l, r} ⊆ D_+`) and `r ∉ D_-` (if `r ∈ D_-` then `l ∈ D_-` by `divMinus_downSet`, giving
`{l, r} ⊆ D_-`). By `exists_mem_varNodes_Ioo` `K_ρ ∩ (0, 𝔏_ρ) ≠ ∅`; as `K_ρ = cl V_ρ(𝒯_ρ)`, some `g ∈ 𝒯_ρ(ω)` has `s = V_ρ(g) ∈ (0, 𝔏_ρ)` (an open interval meeting the closure meets the set). Since `s ∈ K_ρ` and `K_ρ ∩ (l, r) = ∅`, `s ≤ l` or `s ≥ r`.
If `s ≤ l`: `s ∉ D_+` (else `l ∈ D_+` by `divPlus_upSet`, or `s = l ∈ D_+`), so `exists_mem_divPlus_inter_divMinus_of_not_mem_divPlus` gives `u'' ∈ D_+ ∩ D_-`; `u'' ∈ D_+` and `l ∉ D_+` force `u'' > l` (`divPlus_upSet`), `u'' ∈ D_-` and `r ∉ D_-` force `u'' < r` (`divMinus_downSet`), and `u'' ∈ K_ρ` (`D_± ⊆ K_ρ`) lies in `K_ρ ∩ (l, r) = ∅`,
a contradiction. If `s ≥ r`: `s ∉ D_-` (else `r ∈ D_-` by `divMinus_downSet`), so `exists_mem_divPlus_inter_divMinus_of_not_mem_divMinus` gives `u'' ∈ D_+ ∩ D_-` and the same contradiction. -/
theorem marked_dichotomy (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1) (hA₀ : 6 * μ.1 (toPlane (1, 0)) < A₀) {H₀ : ℝ}
    (Xint : Set (Config × Slope)) (hXint : Xint ⊆ palmIntPlus μ C J t₀ H₀ O)
    (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xint D) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ t ∈ Icc 0 (D.L ω ρ),
      ∀ (hl : (varNodes C J O ω ρ ∩ Icc 0 t).Nonempty)
        (hr : (varNodes C J O ω ρ ∩ Icc t (D.L ω ρ)).Nonempty),
        ({tMinus C J O ω ρ t hl, tPlus D C J O ω ρ t hr} : Set ℝ) ⊆ D.divPlus C J O ω ρ ∨
          ({tMinus C J O ω ρ t hl, tPlus D C J O ω ρ t hr} : Set ℝ) ⊆ D.divMinus C J O ω ρ := by
  exact Wired.F734 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ Xint hXint D hD

end AhlbergHoffman.A2.PartF
