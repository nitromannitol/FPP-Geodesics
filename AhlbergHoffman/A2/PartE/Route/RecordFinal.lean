/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Route.RecordDefectBounds
public import AhlbergHoffman.A2.PartE.Route.RecordSteps
public import AhlbergHoffman.A2.PartE.Route.RecordBirkhoff
public import AhlbergHoffman.A2.PartE.Route.RecordContradiction
public import AhlbergHoffman.A2.PartE.Route.GapEmptiness

/-!
# The record-return chain as stated

The forms in `Route.RecordDefectBounds`, `Route.RecordBirkhoff` and `Route.RecordContradiction` take the
conclusions of other record-return lemmas as hypotheses. With the record step (`recordStep_spec_route`),
the record returns (`lineVertex_iterate_inducedMap_route`) and the telescoping identity
(`sum_recordDefect_iterate_route`) of `Route.RecordSteps` they hold as stated:

* `recordDefect_bounds_route`, `integrable_recordDefect_route` (from the record step);
* `recordDefect_ae_eq_zero_route` (from the bounds, the integrability and the telescoping identity);
* `edgeDefect_lineVertex_eq_zero_route`, `lineVertex_eq_Ga_route` and
  `plusMeasure_sigmaSet_eq_zero_route` (from the record returns, the telescoping identity and the vanishing of the defect);
* `false_of_isContourEvent_route` (`Route.GapEmptiness`, from `plusMeasure_sigmaSet_eq_zero_route` for both signs `σ`).
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-- **The defect `D_Ũ` and its pointwise bound.** For `P_σ`-almost every `χ ∈ Ũ`, with `r = r_Ũ(χ)`: `D_Ũ(χ) ≥ 0`,
`D_Ũ(χ) = T_ω(w_0, w_r) - B_a^ω(w_0, w_r)`, `D_Ũ(χ) ≤ 2 T_ω(w_0, w_r)`, and
`T_ω(w_0, w_r) ≤ T_ω(0, y_0(χ)) + ∑_{j<r} T_{ω_j}(0, z_1(S^j χ)) + T_{ω_r}(0, y_0(S^r χ))` where `ω_j` is the environment of
`S^j χ`. The argument: `D_Ũ = ∑_{k<K_Ũ} Δ_a(ℓ_k, ℓ_{k+1}) = T - B_a ≥ 0` along the geodesic segment from `w_0 = ℓ_0` to
`w_r = ℓ_{K_Ũ}` (the record step and the defect along a tight trajectory), `|B_a| ≤ T` gives `D_Ũ ≤ 2T`; the triangle inequality along `w_0 → 0 → z_r → w_r` with `w_r = z_r + y_0(S^r χ)`,
`z_r = ∑_{j<r} z_1(S^j χ)` (cocycle) and the covariance `T_{θ_z ω}(x - z, y - z) = T_ω(x, y)`, `ω_j = θ_{z_j(χ)} ω`. The
three terms are then bounded by `W_{K_{R_0}}(ω)`, `W_{K_2}(ω_j)` and `W_{K_{R_0}}(ω_r)` (`‖y_0‖₁ ≤ R_0` on `Ũ ⊆ U`,
`z_1 ∈ K_1`); this last step is done in the integrability of `D_Ũ`. -/
theorem recordDefect_bounds_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) (hR₀ : 0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀)) :
    ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀ →
      0 ≤ recordDefect D G Gm Ga Gb Ω u σ R₀ ξ ∧
      recordDefect D G Gm Ga Gb Ω u σ R₀ ξ = (passageTime ξ.ω (wPos D G σ ξ 0) (wPos D G σ ξ (returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ : ℕ)) : ℝ) -
        D.b ξ.ω 0 (wPos D G σ ξ 0) (wPos D G σ ξ (returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ : ℕ)) ∧
      recordDefect D G Gm Ga Gb Ω u σ R₀ ξ ≤ 2 * (passageTime ξ.ω (wPos D G σ ξ 0) (wPos D G σ ξ (returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ : ℕ)) : ℝ) ∧
      (passageTime ξ.ω (wPos D G σ ξ 0) (wPos D G σ ξ (returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ : ℕ)) : ℝ) ≤
        (passageTime ξ.ω 0 (y0 D G σ ξ) : ℝ) +
          (∑ j ∈ Finset.range (returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ),
            (passageTime ((crossStep D)^[j] ξ).ω 0 (zPos D ((crossStep D)^[j] ξ) 1) : ℝ)) +
          (passageTime ((crossStep D)^[returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ] ξ).ω 0
            (y0 D G σ ((crossStep D)^[returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ] ξ)) : ℝ) :=
  recordDefect_bounds_route_of_recordStep P hP hD hΩ σ R₀
    (recordStep_spec_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀ hR₀)

/-- **`D_Ũ ∈ L¹(P_Ũ)`**, i.e. `∫_Ũ D_Ũ dP_σ <
∞`. The argument: by the pointwise bound for the defect, `0 ≤ D_Ũ ≤ 2 T_ω(0, y_0(χ)) + 2 ∑_{j<r_Ũ(χ)} T_{ω_j}(0, z_1(S^j χ)) + 2 T_{ω_r}(0, y_0(S_Ũ χ))`,
where `T(0, y_0) ≤ ∑_{‖x‖₁ ≤ R_0} T(0, x)` on `Ũ ⊆ U`; the first and third terms have the same `P_σ`-integral over `Ũ` (invariance of
`P_σ|_Ũ` under `S_Ũ`) and are finite by the integrability of passage times with `P_σ ≤ P_+ / P_+(Σ_σ)`; the middle term is bounded by the integral over `Σ_σ` of
`T(0, z_1)` (the excursion towers of `Ũ` are disjoint in `Σ_σ`: the weighted Kac inequality with `T = S`, `r = r_Ũ`, which needs no inverse), finite by the integrability of passage times since
`z_1 ∈ K_1`. This is the estimate `(96/M(Σ_σ)) E[W_{K_{R_0}} W_{K_2}] + (48/M(Σ_σ)) E[W_{K_2}²] < ∞` (with the
cell-form constant `4 W_{K_1}` of the weight bound). -/
theorem integrable_recordDefect_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) (hR₀ : 0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀)) :
    Integrable (recordDefect D G Gm Ga Gb Ω u σ R₀) ((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀]) :=
  integrable_recordDefect_route_of_recordStep P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀
    (recordStep_spec_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀ hR₀)

/-- **The defect vanishes:** `E_{P_Ũ}[D_Ũ | 𝓘_{S_Ũ}] = 0` `P_Ũ`-almost surely, hence `D_Ũ = 0` `P_Ũ`-almost surely. The argument:
`(Ũ, S_Ũ, P_Ũ)` is a measure-preserving system with `D_Ũ ∈ L¹` and `r_Ũ ∈ L¹`; Birkhoff's theorem gives
`q⁻¹ ñ_q → E[r_Ũ | 𝓘] < ∞` and `q⁻¹ ∑_{i<q} D_Ũ(S_Ũ^i χ) → E[D_Ũ | 𝓘]` almost surely, and by the telescoping identity and the vanishing of the asymptotic defect `q⁻¹ ∑_{i<q} D_Ũ(S_Ũ^i χ) =
(ñ_q/q) · ñ_q⁻¹ [T - B_a] → E[r_Ũ | 𝓘] · 0 = 0`; then `E[D_Ũ] = E[E[D_Ũ | 𝓘]] = 0` with `D_Ũ ≥ 0` forces `D_Ũ = 0` almost surely. -/
theorem recordDefect_ae_eq_zero_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) (hR₀ : 0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀)) :
    ((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀])[recordDefect D G Gm Ga Gb Ω u σ R₀ | MeasurableSpace.invariants (inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))] =ᵐ[(sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀]] 0 ∧
      ∀ᵐ ξ ∂((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀]), recordDefect D G Gm Ga Gb Ω u σ R₀ ξ = 0 :=
  recordDefect_ae_eq_zero_route_of_h183_h186_h188 P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀ hR₀
    (recordDefect_bounds_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀ hR₀) (integrable_recordDefect_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀ hR₀)
    (sum_recordDefect_iterate_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀ hR₀)

/-- **Zero-defect edges.** For
`P_Ũ`-almost every `χ`, `Δ_a(ℓ_k(χ), ℓ_{k+1}(χ); ω) = 0`, i.e. `ω_{ℓ_kℓ_{k+1}} = B_a^ω(ℓ_k, ℓ_{k+1})`, for every `k ≥ 0`. The
argument: `D_Ũ = 0` almost surely and `S_Ũ` preserves `P_Ũ`, so `D_Ũ(S_Ũ^i χ) = 0` for all `i ≥ 0` at almost
every `χ`; by the telescoping identity `∑_{k<K̃_q} Δ_a(ℓ_k, ℓ_{k+1}) = 0` for every `q`, and `Δ_a ≥ 0` with `K̃_q ≥ q → ∞` gives
`Δ_a(ℓ_k, ℓ_{k+1}) = 0` for every `k`. -/
theorem edgeDefect_lineVertex_eq_zero_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) (hR₀ : 0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀)) :
    ∀ᵐ ξ ∂((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀]), ∀ k : ℕ,
      edgeDefect D ξ.ω (lineVertex D G σ ξ k) (lineVertex D G σ ξ (k + 1)) (fieldRay_adj G ξ.ω (sideTime D ξ σ) (wPos D G σ ξ 0) k) = 0 :=
  edgeDefect_lineVertex_eq_zero_route_of_h187_h188_h190 P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀
    (lineVertex_iterate_inducedMap_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀ hR₀) (sum_recordDefect_iterate_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀ hR₀)
    (recordDefect_ae_eq_zero_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀ hR₀)

/-- **The forward ray from `ℓ_0(χ)` is
`G_a`.** For `P_Ũ`-almost every `χ`, `ℓ_k(χ) = G_a(ℓ_0(χ); ω)_k` for every `k ≥ 0`, i.e. `γ_{u_σ(ω)}(ℓ_0(χ); ω) = G_a(ℓ_0(χ); ω)`.
The argument: every edge `(ℓ_k, ℓ_{k+1})` has zero defect, so by the lemma that a zero-defect edge is the first step of `G_a` (at `P_Ũ`-almost every `χ`, via `π_Ω # P_+ ≪ P`)
`G_a(ℓ_k) = (ℓ_k)` followed by `G_a(ℓ_{k+1})`; induction on `k` (`G_a(ℓ_j)_k = ℓ_{j+k}` for all `j`) gives the claim. -/
theorem lineVertex_eq_Ga_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) (hR₀ : 0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀)) :
    ∀ᵐ ξ ∂((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀]), ∀ k : ℕ, lineVertex D G σ ξ k = Ga ξ.ω (wPos D G σ ξ 0) k :=
  lineVertex_eq_Ga_route_of_h187_h188_h190 P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀
    (lineVertex_iterate_inducedMap_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀ hR₀) (sum_recordDefect_iterate_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀ hR₀)
    (recordDefect_ae_eq_zero_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀ hR₀)

/-- **`P_+(Σ_σ) = 0` for each sign `σ`.** The argument: if `P_+(Σ_σ) > 0`, the record returns of `S_U` along `L_*^σ(χ)` give an integrable defect `D_Ũ ≥ 0` with zero conditional mean, so `D_Ũ = 0` almost surely; then the forward ray of `L_*^σ(χ)` from `ℓ_0(χ)` is `G_a(ℓ_0(χ))`, so `e^σ(χ) = end(G_a)`, contradicting `end(G_a) ≺ e^+(χ) ≺ e^-(χ)`. -/
theorem plusMeasure_sigmaSet_eq_zero_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool) :
    plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ) = 0 :=
  plusMeasure_sigmaSet_eq_zero_route_of_h187_h188_h190 P hP hab hGm hGa hGb hD hG hΩ hμ hu σ
    (fun hpos R₀ hR₀ => lineVertex_iterate_inducedMap_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀ hR₀)
    (fun hpos R₀ hR₀ => sum_recordDefect_iterate_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀ hR₀)
    (fun hpos R₀ hR₀ => recordDefect_ae_eq_zero_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀ hR₀)

/-- **The contradiction.** Assume A2,
let `J = (a, b)` be a component of `𝒮 \ D` with canonical families `G_{-a}`, `G_a`, `G_b`, and suppose given
variation data `D` (`IsVarParam`; it forces `𝒪_J ≠ ∅` almost surely), contour graphs `𝒢`
(`IsContourGraph`) and the event `Ω = Ω_**` (`IsContourEvent`). Then `False`. The
argument: with the shape norm `μ` (`exists_isShapeNorm_of_assumptionA2`) and `u = u_J` (`exists_isGapDirection`),
`(Σ_cross^+, S, P_+)` is a probability
space (`isProbabilityMeasure_plusMeasure`); the pocket-exit step gives `P_+(Σ_- ∪ Σ_+) = 1`
(`plusMeasure_compl_sigmaSet_union`) while the record-return step gives `P_+(Σ_σ) = 0` for both signs
(`plusMeasure_sigmaSet_eq_zero`). -/
theorem false_of_isContourEvent_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω) :
    False :=
  false_of_isContourEvent_route_of_sigma P hP hab hGm hGa hGb hD hG hΩ
    fun hμ _ hu σ => plusMeasure_sigmaSet_eq_zero_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ

end AhlbergHoffman.A2.PartE
