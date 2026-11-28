/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.PartF.Core.Constants
public import AhlbergHoffman.A2.PartD.Core.Fusion
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.A2.Statements.OtherEdges
public import AhlbergHoffman.A2.Statements.GeodesicLength
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import AhlbergHoffman.A2.PartF.Wired

/-!
# No finite maximal path-detour cost

The theorem that there is no finite maximal path-detour cost, and the steps of its proof. The proof is the single-edge
resampling argument used for the canonical excess, with the detour cost in place of the excess.
Conventions of the statements:

* the translation to `x = 0` uses the covariance of `D_max` under lattice shifts; the steps are stated at `x = 0`, `k₀ = |P_*|` (`Pstar : List Vertex`, the
  vertices after the root), window `M ∈ [0, ∞)`, `δ₀` from `IsA2Constants`;
* `E₁, E₂ ⊆ Config × (ℤ → ℤ²)` are introduced by their defining equations (`hE₁`, `hE₂`: notation for the
  displayed sets, not assumptions; the two sets are determined by the data);
* the almost-sure event `Ω₁` is not a datum; the Borel full event `Ω_mod` is a datum `Ωm`
  with `P Ωm = 1`. The Borel modification data `(Ωm, A, B₂, qs, qo)` (`A = Ã_M ∩ Ω_mod`, `qs = q̃_*`, `qo = q̃_out`,
  `B₂` the Borel version of `π_Ω(E₂)` on `Ω_mod`) is data with a specification, and `exists_detourBorelModification` proves that such data exist;
* the lowering `ω ↦ ω'` of one edge is `PartD.lowerEdge ω e s` (`Function.update ω e s`), and `Δ_e = ω_e - s`;
* the deterministic steps (`exists_heavy_edges_on_arm`, `detourInfty_lowerEdge`, `lowered_config_leaves_window`,
  `usesEdge_of_detourInfty_gt`, `short_segment_of_mem_out_selection`, `measurable_outSelection`) are stated for an arbitrary slope set `I` and prefix, since the chart is
  not used by them; the chart enters only through the Borel measurability of the graph of `Qbi`.

Selection. The proof needs only `P`-a.e. measurable selectors, not universally measurable ones; they are then replaced
by Borel modifications on a full event. `exists_aemeasurable_detourSelectors` states the selectors in the
`P`-a.e. form (`PartA.exists_aemeasurable_fixed_witness`, the repository's analytic-set selection, is exactly this
statement); Jankov–von Neumann for all finite measures is not in the repository and is not needed.
Modification. The output set `S_out(ω')` is defined for `ω' ∈ Ω_mod ∩ π_Ω(E₂)`, whose measurability needs the
Borel modification of `π_Ω(E₂)` as well (`B₂`), not only `Ã_M, q̃_*, q̃_out`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-- For a rational bin `I₀ = (α, β)_J`, a window `M` and
`δ₀` of `IsA2Constants`, the sets `E₁ = {(ω, q) : q ∈ Qbi_{0,I₀,P_*}(ω), Δ_∞^{+,k₀}(q; ω) ∈ (M - δ₀/4, M + δ₀/4)}`
and `E₂ = {…, Δ_∞ ∈ (M + δ₀/4, ∞)}` are Borel on a Borel full event `Ω₁` (there is a Borel `Ω₁` with `P Ω₁ = 1` such that
`E₁ ∩ (Ω₁ × paths)` and `E₂ ∩ (Ω₁ × paths)` are Borel; the graph of `Qbi` is Borel only
there); the projections `π_Ω(E₁)`, `π_Ω(E₂)` and `A_M^raw = {D_max ∈ [M, M + δ₀/4)}` are universally measurable,
which is used here only as null measurability for `P`; and `A_M^raw ⊆ π_Ω(E₁)`. Uses: the Borel measurability of `Δ_∞`,
the Borel measurability of the graph of `Qbi_{0,I₀,P_*}` in `Config × (ℤ → ℤ²)` over a Borel full
event, `AhlbergHoffman.nullMeasurableSet_image_fst` (Lusin: projections of Borel sets are universally
measurable). Proof: on `Ω₁`, `E₁, E₂` are the intersection of the Borel graph of `Qbi` with preimages of open intervals
under the Borel map `Δ_∞`; the projections of these Borel sets are analytic, hence universally measurable, and
differ from `π_Ω(E₁)`, `π_Ω(E₂)` by subsets of the `P`-null set `Ω₁ᶜ`. `A_M^raw`: `D_max ≥ M` iff for all `k` some
`q ∈ Qbi` has `Δ_∞(q) ∈ (M - 1/k, ∞)` finite (a countable intersection of projections of Borel sets, analytic), and
`D_max < M + δ₀/4` iff not `D_max ≥ M + δ₀/4`, the complement of a countable intersection of analytic sets
`⋂_k π(Δ_∞ ∈ (M + δ₀/4 - 1/k, ∞))`: so `A_M^raw ∩ Ω₁` is analytic ∩ coanalytic, null measurable. The inclusion
`A_M^raw ⊆ π_Ω(E₁)` (for every `ω`): `D_max ≥ M > M - δ₀/4` is a supremum of finite values, so some finite
`Δ_∞(q) > M - δ₀/4`, and `Δ_∞(q) ≤ D_max < M + δ₀/4`. -/
theorem measurableSet_detourWindowSets (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {J : Chart} (hJ : IsChart P μ Q J) {α β : Slope} (hI : IsRationalBin μ Q J α β)
    (Pstar : List Vertex) (hPstar : IsSimplePathFrom 0 Pstar)
    {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (M : ℝ) (hM : 0 ≤ M)
    (E₁ E₂ : Set (Config × (ℤ → Vertex)))
    (hE₁ : E₁ = {p | ∃ h : p.2 ∈ Qbi p.1 0 (J.openBin μ α β) Pstar,
      detourInfty p.1 p.2 (Qbi.isBigeodesic h) Pstar.length ∈
        Set.Ioo (((M - δ₀ / 4 : ℝ)) : EReal) (((M + δ₀ / 4 : ℝ)) : EReal)})
    (hE₂ : E₂ = {p | ∃ h : p.2 ∈ Qbi p.1 0 (J.openBin μ α β) Pstar,
      detourInfty p.1 p.2 (Qbi.isBigeodesic h) Pstar.length ∈
        Set.Ioo (((M + δ₀ / 4 : ℝ)) : EReal) ⊤}) :
    (∃ Ω₁ : Set Config, MeasurableSet Ω₁ ∧ P Ω₁ = 1 ∧
      MeasurableSet (E₁ ∩ Prod.fst ⁻¹' Ω₁) ∧ MeasurableSet (E₂ ∩ Prod.fst ⁻¹' Ω₁)) ∧
      NullMeasurableSet (Prod.fst '' E₁) P ∧ NullMeasurableSet (Prod.fst '' E₂) P ∧
      NullMeasurableSet {ω | detourMax ω 0 (J.openBin μ α β) Pstar ∈
        Set.Ico ((M : ℝ) : EReal) (((M + δ₀ / 4 : ℝ)) : EReal)} P ∧
      {ω | detourMax ω 0 (J.openBin μ α β) Pstar ∈
        Set.Ico ((M : ℝ) : EReal) (((M + δ₀ / 4 : ℝ)) : EReal)} ⊆ Prod.fst '' E₁ := by
  exact Wired.F410 P hP hμ hQ hJ hI Pstar hPstar hc M hM E₁ E₂ hE₁ hE₂

/-- There are `P`-a.e. measurable selectors
`q_* : Config → ℤ → ℤ²` and `q_out` of `E₁` and `E₂`: for `P`-a.e. `ω`, `ω ∈ π_Ω(E₁) → (ω, q_*(ω)) ∈ E₁` and
`ω ∈ π_Ω(E₂) → (ω, q_out(ω)) ∈ E₂`. Universally measurable selectors are not needed; only `P`-measurability is used
(see the module docstring). Uses: `measurableSet_detourWindowSets`, `PartA.exists_aemeasurable_fixed_witness` (the
repository's `P`-a.e. Jankov–von Neumann: for Borel `E ⊆ Config × Y`, `Y` standard Borel nonempty, an `AEMeasurable` `f`
with `∀ᵐ ω, (∃ y, (ω, y) ∈ E) → (ω, f ω) ∈ E`). Proof: apply the cited lemma to `E₁` and `E₂` (`ℤ → ℤ²` is standard Borel
and nonempty); the null-measurability of the projections is `measurableSet_detourWindowSets`. -/
theorem exists_aemeasurable_detourSelectors (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {J : Chart} (hJ : IsChart P μ Q J) {α β : Slope} (hI : IsRationalBin μ Q J α β)
    (Pstar : List Vertex) (hPstar : IsSimplePathFrom 0 Pstar)
    {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (M : ℝ) (hM : 0 ≤ M)
    (E₁ E₂ : Set (Config × (ℤ → Vertex)))
    (hE₁ : E₁ = {p | ∃ h : p.2 ∈ Qbi p.1 0 (J.openBin μ α β) Pstar,
      detourInfty p.1 p.2 (Qbi.isBigeodesic h) Pstar.length ∈
        Set.Ioo (((M - δ₀ / 4 : ℝ)) : EReal) (((M + δ₀ / 4 : ℝ)) : EReal)})
    (hE₂ : E₂ = {p | ∃ h : p.2 ∈ Qbi p.1 0 (J.openBin μ α β) Pstar,
      detourInfty p.1 p.2 (Qbi.isBigeodesic h) Pstar.length ∈
        Set.Ioo (((M + δ₀ / 4 : ℝ)) : EReal) ⊤}) :
    ∃ qs qo : Config → ℤ → Vertex, AEMeasurable qs P ∧ AEMeasurable qo P ∧
      ∀ᵐ ω ∂P, (ω ∈ Prod.fst '' E₁ → (ω, qs ω) ∈ E₁) ∧ (ω ∈ Prod.fst '' E₂ → (ω, qo ω) ∈ E₂) := by
  exact Wired.F411 P hP hμ hQ hJ hI Pstar hPstar hc M hM E₁ E₂ hE₁ hE₂

/-- **The Borel modification data of the window `M`.** There are a
Borel set `Ω_mod` (`Ωm`) with `P Ωm = 1`, a Borel set `A` with `A = Ωm ∩ A_M^raw` (`A = Ã_M ∩ Ω_mod` with
`Ã_M = A_M^raw` on `Ω_mod`), a Borel set `B₂` agreeing with `π_Ω(E₂)` on `Ωm`, and Borel maps `q_*` (`qs`), `q_out`
(`qo`) with `(ω, q_*(ω)) ∈ E₁` for `ω ∈ A` and `(ω, q_out(ω)) ∈ E₂` for `ω ∈ Ωm ∩ B₂`. Uses: `measurableSet_detourWindowSets`, `exists_aemeasurable_detourSelectors`,
`MeasureTheory.NullMeasurableSet.exists_measurable_superset_ae_eq` / `AEMeasurable.mk`. Proof: take Borel
versions `B₁'`, `B₂` of the null-measurable sets `A_M^raw`, `π_Ω(E₂)` (`measurableSet_detourWindowSets`) and Borel versions `qs`, `qo` of the
a.e. selectors (`exists_aemeasurable_detourSelectors`); the union of the four null exceptional sets (`P`-null by these two
results and the choice of the versions) is contained in a Borel null set whose complement is `Ωm` (`exists_measurable_superset_of_null`); put
`A := Ωm ∩ B₁'`. For `ω ∈ A`, `ω ∈ A_M^raw ⊆ π_Ω(E₁)` (`measurableSet_detourWindowSets`) so `(ω, qs ω) ∈ E₁`. -/
theorem exists_detourBorelModification (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {J : Chart} (hJ : IsChart P μ Q J) {α β : Slope} (hI : IsRationalBin μ Q J α β)
    (Pstar : List Vertex) (hPstar : IsSimplePathFrom 0 Pstar)
    {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (M : ℝ) (hM : 0 ≤ M)
    (E₁ E₂ : Set (Config × (ℤ → Vertex)))
    (hE₁ : E₁ = {p | ∃ h : p.2 ∈ Qbi p.1 0 (J.openBin μ α β) Pstar,
      detourInfty p.1 p.2 (Qbi.isBigeodesic h) Pstar.length ∈
        Set.Ioo (((M - δ₀ / 4 : ℝ)) : EReal) (((M + δ₀ / 4 : ℝ)) : EReal)})
    (hE₂ : E₂ = {p | ∃ h : p.2 ∈ Qbi p.1 0 (J.openBin μ α β) Pstar,
      detourInfty p.1 p.2 (Qbi.isBigeodesic h) Pstar.length ∈
        Set.Ioo (((M + δ₀ / 4 : ℝ)) : EReal) ⊤}) :
    ∃ (Ωm A B₂ : Set Config) (qs qo : Config → ℤ → Vertex),
      MeasurableSet Ωm ∧ P Ωm = 1 ∧ MeasurableSet A ∧ MeasurableSet B₂ ∧ Measurable qs ∧ Measurable qo ∧
        A = Ωm ∩ {ω | detourMax ω 0 (J.openBin μ α β) Pstar ∈
          Set.Ico ((M : ℝ) : EReal) (((M + δ₀ / 4 : ℝ)) : EReal)} ∧
        (∀ ω ∈ Ωm, ω ∈ B₂ ↔ ω ∈ Prod.fst '' E₂) ∧
        (∀ ω ∈ A, (ω, qs ω) ∈ E₁) ∧ (∀ ω ∈ Ωm ∩ B₂, (ω, qo ω) ∈ E₂) := by
  exact Wired.F412 P hP hμ hQ hJ hI Pstar hPstar hc M hM E₁ E₂ hE₁ hE₂

/-- **The events `C_n`.** Under A2 with constants `t₀, δ₀, γ` of
`IsA2Constants`, there are `L ≥ 0` and Borel events `C_n` with `P(C_n) → 1` such that on `C_n`: geodesic paths between
points of `K_{2n}` have at most `L · 2n` edges (A2 (vi)) and every geodesic path from `∂K_n` to `∂K_{2n}` contains more
than `γ n` edges `e` with `ω_e > t₀` (A2 (vii)(b)). Uses: `hP.linearGeodesicLength` (A2 (vi)),
`hc` (A2 (vii)(b)); compare `PartE.exists_excess_heavy_edge_events_route`. Proof: `C_n` is the intersection of the event
of A2 (vi) at scale `2n` (with the constant `2L'`, `L'` from (vi), made nonnegative) and the event of (vii)(b); each has
probability tending to `1` (so does the intersection: `P(C_n^c) ≤ P(·^c) + P(·^c)`), each is measurable (a countable
intersection over the countable family of walks of events `{walkCost ω p = passageTime ω x y}`-type conditions, with
`passageTime` a countable infimum of coordinate sums). The heavy-edge count `> γ n` follows from `> γ |p|` and
`|p| ≥ ‖y - x‖_1 ≥ n` for a path from `∂K_n` to `∂K_{2n}` (`γ > 0`). -/
theorem exists_detourGoodEvents (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) :
    ∃ (L : ℝ) (C : ℕ → Set Config), 0 ≤ L ∧ (∀ n, MeasurableSet (C n)) ∧
      Tendsto (fun n => P (C n)) atTop (𝓝 1) ∧
      ∀ (n : ℕ) (ω : Config), ω ∈ C n →
        (∀ x y : Vertex, max |x.1| |x.2| ≤ ((2 * n : ℕ) : ℤ) → max |y.1| |y.2| ≤ ((2 * n : ℕ) : ℤ) →
          ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p → (p.length : ℝ) ≤ L * ((2 * n : ℕ) : ℝ)) ∧
        (∀ x y : Vertex, max |x.1| |x.2| = (n : ℤ) → max |y.1| |y.2| = ((2 * n : ℕ) : ℤ) →
          ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p →
            γ * n < (p.darts.countP fun d => t₀ < (ω ⟨d.edge, d.edge_mem⟩ : ℝ) : ℕ)) := by
  exact Wired.F413 P hP hc

/-- **The eligible heavy edges of a bigeodesic arm.** Let `n ≥ 1`
and let `ω` be such that every geodesic path from `∂K_n` to `∂K_{2n}` has more than `γ n` heavy edges (`ω_e > t₀`; the
second clause of `C_n`, `exists_detourGoodEvents`). If `q ∈ Qbi_{0,I,P_*}(ω)` then there is a finite set `F` of more than `γ n` edges, each
outside `E(K_n)`, inside `E(K_{2n})`, with `ω_e > t₀`, traversed by `q⁺` at a step index `j ≥ n`:
`e = {q_j, q_{j+1}}`, `n ≤ j`. Uses: `exists_detourGoodEvents` (the hypothesis `hheavy` is its clause on `C_n`). Proof: `y_n` the
first hit of `q⁺` on `∂K_{2n}` (exists: `q` is injective, so leaves the finite box) and `x_n` the last visit of
`q⁺[0, y_n]` to `∂K_n`. After `x_n` the path stays outside `K_n` (re-entering `K_n` would cross `∂K_n`), so the edges
of `q⁺[x_n, y_n]` are not in `E(K_n)`; before `y_n` it stays in `K_{2n}`, so they lie in `E(K_{2n})`; the indices are
`≥ ‖x_n‖_∞ = n` (each step changes `‖·‖_∞` by at most `1`). The segment is a geodesic path (a segment of a bigeodesic,
simple since `q` is injective) from `∂K_n` to `∂K_{2n}`, so by `hheavy` it has more than `γ n` heavy edges; they are
distinct edges (simple path), giving `F`. -/
theorem exists_heavy_edges_on_arm (ω : Config) {t₀ γ : ℝ} (n : ℕ) (hn : 0 < n)
    (hheavy : ∀ x y : Vertex, max |x.1| |x.2| = (n : ℤ) → max |y.1| |y.2| = ((2 * n : ℕ) : ℤ) →
      ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p →
        γ * n < (p.darts.countP fun d => t₀ < (ω ⟨d.edge, d.edge_mem⟩ : ℝ) : ℕ))
    {I : Set Slope} {Pstar : List Vertex} {q : ℤ → Vertex} (hq : q ∈ Qbi ω 0 I Pstar) :
    ∃ F : Finset Edge, γ * n < (F.card : ℝ) ∧
      ∀ e ∈ F, ¬ PartB.IsBoxEdge n e ∧ PartB.IsBoxEdge (2 * n) e ∧ t₀ < (ω e : ℝ) ∧
        ∃ j : ℕ, n ≤ j ∧ s(q j, q (j + 1)) = (e : Sym2 Vertex) := by
  exact Wired.F414 ω n hn hheavy hq

/-- **The conditional redraw lands in the good event.** Under A2 (vii)(a)
(`hc`) and a Borel event `Ω_mod` of full measure, for every edge `e`, almost surely
`P(Ω_mod ∩ {ω'_e < t₀ - δ₀} | (ω_f)_{f ≠ e}) > δ₀`. (With `ω_e > t₀` on an eligible edge, such a redraw gives
`Δ_e = ω_e - ω'_e > δ₀`.) Uses: only `hc`. Proof: `1_{Ω_mod ∩ S} = 1_S` `P`-a.e. since
`P(Ω_mod^c) = 0`, so the conditional expectations agree a.e. (`condExp_congr_ae`), and the conditional expectation of
`1_S`, `S = {ω'_e < t₀ - δ₀}`, exceeds `δ₀` a.e. by `hc`. -/
theorem redraw_condExp_landing_gt (P : Measure Config) [IsProbabilityMeasure P] {t₀ δ₀ γ : ℝ}
    (hc : IsA2Constants P t₀ δ₀ γ) {Ωm : Set Config} (hΩm : MeasurableSet Ωm) (h1 : P Ωm = 1) (e : Edge) :
    ∀ᵐ ω ∂P, δ₀ < condExp (otherEdges e) P
      ((Ωm ∩ {ω' : Config | (ω' e : ℝ) < t₀ - δ₀}).indicator fun _ => (1 : ℝ)) ω := by
  exact Wired.F415 P hc hΩm h1 e

/-- **Lowering an edge on the arm raises the detour
cost by exactly the drop.** Let `q ∈ Qbi_{0,I,P_*}(ω)` (injective bigeodesic, prefix `P_*`, `k₀ = |P_*|`), `e` an edge with
`e = {q_j, q_{j+1}}` for some `j ≥ k₀`, and `ω' = lowerEdge ω e s` with `s < ω_e`. Then `q ∈ Qbi_{0,I,P_*}(ω')` and
`Δ_∞^{+,k₀}(q; ω') = Δ_∞^{+,k₀}(q; ω) + (ω_e - s)` in `[-∞, ∞]`. Uses: the monotone convergence `Δ_{m,k₀} → Δ_∞`,
`Δ_{m,k₀} ≥ 0`, `AhlbergHoffman.R418.exists_isBusemann`. Proof: (a) `q` stays a bigeodesic in `ω'`: a segment `q[a, b]` containing `e`
is still a geodesic (a competitor, replaced by its loop erasure `Walk.bypass`, is a path using `e` at most once, and
`T_{ω'}(w) ≥ T_ω(w) - [e ∈ w](ω_e - s)`), and every segment is contained in one containing `e`; (b) the slope is
unchanged: `T_ω - (ω_e - s) ≤ T_{ω'} ≤ T_ω` (a simple geodesic uses `e` once), so the Busemann functions of the ray
`q⁺` in `ω` and `ω'` (both exist, `exists_isBusemann`) differ by at most `2 (ω_e - s)`, which does not affect the
cofinite limit defining `BusemannLinearTo`; (c) for `m > j`, every competitor `(r, s', π)` of `Δ_{m,k₀}` satisfies
`e ∉ E(π)` (as `e ∈ E(q⁺[k₀, m])`) and `e ∈ E(q[-r, s'])` exactly once (`q` injective), so the summand
`T(π) - T(q[-r, s'])` increases by exactly `ω_e - s` for each competitor; hence `Δ_{m,k₀}(q; ω') = Δ_{m,k₀}(q; ω) +
(ω_e - s)` for `m > j` (`⊤ + c = ⊤`), and `Δ_∞ = lim_m` is read along `m > j`. -/
theorem detourInfty_lowerEdge {I : Set Slope} {Pstar : List Vertex} (ω : Config) (e : Edge) (s : ℝ≥0)
    (hs : s < ω e) {q : ℤ → Vertex} (hq : q ∈ Qbi ω 0 I Pstar) {j : ℕ} (hj : Pstar.length ≤ j)
    (hje : s(q j, q (j + 1)) = (e : Sym2 Vertex)) :
    ∃ hq' : q ∈ Qbi (PartD.lowerEdge ω e s) 0 I Pstar,
      detourInfty (PartD.lowerEdge ω e s) q (Qbi.isBigeodesic hq') Pstar.length =
        detourInfty ω q (Qbi.isBigeodesic hq) Pstar.length + ((((ω e : ℝ) - (s : ℝ) : ℝ)) : EReal) := by
  exact Wired.F416 ω e s hs hq hj hje

/-- **The redrawn configuration leaves the window.**
Let `(ω, q) ∈ E₁` (so `Δ_∞(q; ω) ∈ (M - δ₀/4, M + δ₀/4)`), `e = {q_j, q_{j+1}}` with `j ≥ k₀`, `s < ω_e` with
`ω_e - s > δ₀`, and `ω' = lowerEdge ω e s`. Then `(ω', q) ∈ E₂`, `D_max(0; I, P_*; ω') ≥ M + 3δ₀/4`, and `ω'` does not
lie in `A_M^raw = {D_max ∈ [M, M + δ₀/4)}`. Uses: `detourInfty_lowerEdge`. Proof: by `detourInfty_lowerEdge`, `Δ_∞(q; ω') = Δ_∞(q; ω) + (ω_e - s)`
is a finite real number in `(M - δ₀/4 + δ₀, ∞) = (M + 3δ₀/4, ∞)`, hence in `(M + δ₀/4, ∞)`, so `(ω', q) ∈ E₂`
(`q ∈ Qbi ω'` by `detourInfty_lowerEdge`); `D_max(ω')` is the `sSup` of a set containing `Δ_∞(q; ω')` (finite), so
`D_max(ω') ≥ M + 3δ₀/4 ≥ M + δ₀/4`, and `ω' ∉ A_M^raw`. -/
theorem lowered_config_leaves_window {I : Set Slope} {Pstar : List Vertex} {M δ₀ : ℝ} (hδ : 0 < δ₀)
    (E₁ E₂ : Set (Config × (ℤ → Vertex)))
    (hE₁ : E₁ = {p | ∃ h : p.2 ∈ Qbi p.1 0 I Pstar,
      detourInfty p.1 p.2 (Qbi.isBigeodesic h) Pstar.length ∈
        Set.Ioo (((M - δ₀ / 4 : ℝ)) : EReal) (((M + δ₀ / 4 : ℝ)) : EReal)})
    (hE₂ : E₂ = {p | ∃ h : p.2 ∈ Qbi p.1 0 I Pstar,
      detourInfty p.1 p.2 (Qbi.isBigeodesic h) Pstar.length ∈
        Set.Ioo (((M + δ₀ / 4 : ℝ)) : EReal) ⊤})
    (ω : Config) (q : ℤ → Vertex) (hω : (ω, q) ∈ E₁) (e : Edge) (s : ℝ≥0) (hs : s < ω e)
    (hΔ : δ₀ < (ω e : ℝ) - (s : ℝ)) {j : ℕ} (hj : Pstar.length ≤ j)
    (hje : s(q j, q (j + 1)) = (e : Sym2 Vertex)) :
    (PartD.lowerEdge ω e s, q) ∈ E₂ ∧
      (((M + 3 * δ₀ / 4 : ℝ)) : EReal) ≤ detourMax (PartD.lowerEdge ω e s) 0 I Pstar ∧
      PartD.lowerEdge ω e s ∉ {ω' | detourMax ω' 0 I Pstar ∈
        Set.Ico ((M : ℝ) : EReal) (((M + δ₀ / 4 : ℝ)) : EReal)} := by
  exact Wired.F417 hδ E₁ E₂ hE₁ hE₂ ω q hω e s hs hΔ hj hje

/-- **The out-selection traverses the lowered edge.** Let `ω` be a
configuration with `D_max^{+,k₀}(0; I, P_*; ω) < M + δ₀/4` (the event `A`), `e` an edge, `s ≤ ω_e`,
`ω' = lowerEdge ω e s`, and `q' ∈ Qbi_{0,I,P_*}(ω')` with `Δ_∞^{+,k₀}(q'; ω') ∈ (M + δ₀/4, ∞)`. Then `q'` traverses
`e`: `e ∈ E(q')`. Uses: `Δ_{m,k₀} ≥ 0`. Proof: suppose `e ∉ E(q')`. Then `q' ∈ Qbi_{0,I,P_*}(ω)`: a segment of `q'`
avoiding `e` is a geodesic of `ω ≥ ω'` since `T_ω(w) ≥ T_{ω'}(w)` for every competitor `w` and the segment has equal
costs; the slope is unchanged (bounded perturbation `|T_ω - T_{ω'}| ≤ ω_e - s`, as in step (b) of `detourInfty_lowerEdge`). Every simple competitor
traverses `e` at most once, so `T_ω(π) - (ω_e - s) ≤ T_{ω'}(π) ≤ T_ω(π)` while `T_ω(q'[-r, s']) = T_{ω'}(q'[-r, s'])`;
taking the infimum and `m → ∞`: `Δ_∞(q'; ω) - (ω_e - s) ≤ Δ_∞(q'; ω') ≤ Δ_∞(q'; ω)`. If `Δ_∞(q'; ω) = ∞` the left side
forces `Δ_∞(q'; ω') = ∞`; otherwise `q' ∈ Qbi(ω)` with a finite cost, so `Δ_∞(q'; ω) ≤ D_max(ω) < M + δ₀/4` and
`Δ_∞(q'; ω') ≤ Δ_∞(q'; ω) < M + δ₀/4`: both contradict `Δ_∞(q'; ω') ∈ (M + δ₀/4, ∞)`. -/
theorem usesEdge_of_detourInfty_gt {I : Set Slope} {Pstar : List Vertex} {M δ₀ : ℝ} (ω : Config) (e : Edge)
    (s : ℝ≥0) (hs : s ≤ ω e) (hD : detourMax ω 0 I Pstar < (((M + δ₀ / 4 : ℝ)) : EReal))
    {q' : ℤ → Vertex} (hq' : q' ∈ Qbi (PartD.lowerEdge ω e s) 0 I Pstar)
    (h1 : (((M + δ₀ / 4 : ℝ)) : EReal) <
      detourInfty (PartD.lowerEdge ω e s) q' (Qbi.isBigeodesic hq') Pstar.length)
    (h2 : detourInfty (PartD.lowerEdge ω e s) q' (Qbi.isBigeodesic hq') Pstar.length < ⊤) :
    UsesEdge q' e := by
  exact Wired.F418 ω e s hs hD hq' h1 h2

/-- **The segment of the
out-selection through the lowered edge is short.** Let `L ≥ 0`, `n ∈ ℕ`, and `ω` such that every geodesic path between
points of `K_{2n}` has at most `L · 2n` edges (the first clause of `C_n`, `exists_detourGoodEvents`). Let `e` be an edge of `E(K_{2n})`,
`s ≤ ω_e`, `ω' = lowerEdge ω e s`, and `q'` an injective bigeodesic of `ω'` traversing `e`. Then, with `a` the first
and `b` the last visit of `q'` to `K_{2n}` (`q'_a`, `q'_b ∈ K_{2n}`, all earlier and later vertices outside), the segment
`q'[a, b]` has `b - a ≤ 4 L n + 1` edges and contains `e` (`e = {q'_i, q'_{i+1}}` with `a ≤ i < b`). Uses:
`exists_detourGoodEvents`. Proof: `q'` injective, so it visits the finite `K_{2n}` finitely often and `a`, `b` exist; both endpoints of `e` lie
in `K_{2n}`, so the index `i` of `e` lies in `[a, b)`. The prefix `q'[a, i]` and the suffix `q'[i+1, b]` are
`ω'`-geodesics avoiding `e` (a simple path uses `e` once), hence `ω`-geodesics: for a competitor `w`,
`T_ω(w) ≥ T_{ω'}(w) ≥ T_{ω'}(prefix) = T_ω(prefix)`. They are simple geodesic paths between points of `K_{2n}`
(as `grid.Walk`s, `Walk` of `raySegment` type), so each has at most `2Ln` edges; hence
`b - a ≤ 2Ln + 1 + 2Ln`. -/
theorem short_segment_of_mem_out_selection {L : ℝ} (hL : 0 ≤ L) (ω : Config) (n : ℕ)
    (hgeo : ∀ x y : Vertex, max |x.1| |x.2| ≤ ((2 * n : ℕ) : ℤ) → max |y.1| |y.2| ≤ ((2 * n : ℕ) : ℤ) →
      ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p → (p.length : ℝ) ≤ L * ((2 * n : ℕ) : ℝ))
    (e : Edge) (s : ℝ≥0) (hs : s ≤ ω e) (he : PartB.IsBoxEdge (2 * n) e) {q' : ℤ → Vertex}
    (hinj : Function.Injective q') (hbi : IsBigeodesic (PartD.lowerEdge ω e s) q') (hu : UsesEdge q' e) :
    ∃ a b : ℤ, (max |(q' a).1| |(q' a).2| ≤ ((2 * n : ℕ) : ℤ) ∧
        ∀ i < a, ((2 * n : ℕ) : ℤ) < max |(q' i).1| |(q' i).2|) ∧
      (max |(q' b).1| |(q' b).2| ≤ ((2 * n : ℕ) : ℤ) ∧
        ∀ i, b < i → ((2 * n : ℕ) : ℤ) < max |(q' i).1| |(q' i).2|) ∧
      ((b - a : ℤ) : ℝ) ≤ 4 * L * n + 1 ∧
      ∃ i : ℤ, a ≤ i ∧ i < b ∧ s(q' i, q' (i + 1)) = (e : Sym2 Vertex) := by
  exact Wired.F419 hL ω n hgeo e s hs he hinj hbi hu

/-- **The output selection is measurable and
small.** For Borel `Ω_mod`, `B₂` and a Borel map `q_out : Config → ℤ → ℤ²`, let `S n e` be the set of `ω'` in
`Ω_mod ∩ B₂` such that, with `a` the first and `b` the last visit of `q_out(ω')` to `K_{2n}`, `b - a ≤ 4 L n + 1` and
`e ∈ E(q_out(ω')[a, b])` (the event `e ∈ S_out(ω')`, `S_out(ω') := E(q_out(ω')[z_first, z_last])` when `ω' ∈ Ω_mod ∩ B₂`
and the length is `≤ 4 L n + 1`, and `∅` otherwise). Then every `S n e` is Borel and, for every `ω'`, every finite set
`F` of edges with `ω' ∈ S n e` for all `e ∈ F` has `|F| ≤ 4 L n + 1`. Uses: only `L ≥ 0`. Proof:
measurability: each coordinate `ω' ↦ q_out(ω')_i` is Borel into the discrete `ℤ²`, so the sets
`{q_out(ω')_i ∈ K_{2n}}` are Borel, and `S n e` is a countable union over `(a, b, i)` of finite and countable
intersections of such sets (`MeasurableSet.iUnion`, `MeasurableSet.iInter`). Size: for fixed `ω'` the indices `a, b`
are unique (first and last visit), each edge of `F` is `{q_i, q_{i+1}}` for some `a ≤ i < b`, and distinct edges have
distinct indices, so `|F| ≤ b - a ≤ 4 L n + 1`. -/
theorem measurable_outSelection {L : ℝ} (hL : 0 ≤ L) {Ωm B₂ : Set Config} (hΩm : MeasurableSet Ωm)
    (hB₂ : MeasurableSet B₂) {qo : Config → ℤ → Vertex} (hqo : Measurable qo)
    (S : ℕ → Edge → Set Config)
    (hS : ∀ n e, S n e = {ω' | ω' ∈ Ωm ∧ ω' ∈ B₂ ∧ ∃ a b : ℤ,
      (max |(qo ω' a).1| |(qo ω' a).2| ≤ ((2 * n : ℕ) : ℤ) ∧
        ∀ i < a, ((2 * n : ℕ) : ℤ) < max |(qo ω' i).1| |(qo ω' i).2|) ∧
      (max |(qo ω' b).1| |(qo ω' b).2| ≤ ((2 * n : ℕ) : ℤ) ∧
        ∀ i, b < i → ((2 * n : ℕ) : ℤ) < max |(qo ω' i).1| |(qo ω' i).2|) ∧
      ((b - a : ℤ) : ℝ) ≤ 4 * L * n + 1 ∧
      ∃ i : ℤ, a ≤ i ∧ i < b ∧ s(qo ω' i, qo ω' (i + 1)) = (e : Sym2 Vertex)}) :
    (∀ (n : ℕ) (e : Edge), MeasurableSet (S n e)) ∧
      ∀ (n : ℕ) (ω' : Config) (F : Finset Edge), (∀ e ∈ F, ω' ∈ S n e) →
        (F.card : ℝ) ≤ 4 * L * n + 1 := by
  exact Wired.F420 hL hΩm hB₂ hqo S hS

/-- **The window event `A` is null.** Under A2 with the constants of
`IsA2Constants`, the events `C_n` of `exists_detourGoodEvents` (data `L`, `C` with its properties as hypotheses) and the
modification data `(Ωm, A, B₂, qs, qo)` of `exists_detourBorelModification` (as hypotheses), `P A = 0`. Uses:
`exists_detourBorelModification` (existence of the data), `exists_detourGoodEvents` (existence of `L, C`),
`exists_heavy_edges_on_arm`, `redraw_condExp_landing_gt`, `lowered_config_leaves_window`, `usesEdge_of_detourInfty_gt`,
`short_segment_of_mem_out_selection`, `measurable_outSelection`, `measurableSet_detourWindowSets`,
`AhlbergHoffman.A2.PartB.measure_eq_zero_of_resampling_count` (I8), `PartB.condExp_indicator_le_of_lower`,
`PartB.Transfer.exists_measurable_full_subset` / `condExp_indicator_union_compl_ae_eq`, `PartB.Transfer.card_le_of_prefixEdgeEvent`.
Proof: apply `measure_eq_zero_of_resampling_count` with `a = γ`, `b = 4 L + 1`, `p = δ₀`, the Borel event `A`, the events `C' n := if k₀ < n then C n
else ∅` (`k₀ := Pstar.length`: its count clause ranges over every `n`, while (I8) is needed only for
`n > k₀`; `C' n` is measurable by cases and `P (C' n) → 1` since `C' n = C n` for `n > k₀`), the eligible sets
`elig n e = {ω | ∃ j ≥ n, e = {qs(ω)_j, qs(ω)_{j+1}} ∧ ω_e > t₀ ∧ e ∈ E(K_{2n})}` (Borel: `qs` Borel; empty for `n ≤ k₀`)
and the output sets `R n e = (S n e) ∩ Aᶜ` (`S` of `measurable_outSelection` for `qo`; empty for `n ≤ k₀`; `R n e ⊆ Aᶜ`).
For `n ≤ k₀`, `hcount` and `hcond` are trivial since `A ∩ C' n = ∅` (and `hsum` at `n = 0` needs `R 0 e = ∅`). For
`n > k₀`: `hcount`: for `ω ∈ A ∩ C n`, `(ω, qs ω) ∈ E₁` (`exists_detourBorelModification`), so `qs ω ∈ Qbi_{0,I₀,P_*}(ω)` and `exists_heavy_edges_on_arm` gives `> γ n` edges
`e ∉ E(K_n)` with `ω ∈ elig n e`. `hsum`: `measurable_outSelection` gives `|F| ≤ 4 L n + 1 ≤ (4 L + 1) n` for `n ≥ 1`. `hcond`: for
`ω ∈ A ∩ C n ∩ elig n e` and every `s < t₀ - δ₀` with `ω' = lowerEdge ω e s ∈ Ωm`: `ω' ∈ π_Ω(E₂) ∩ Ωm`, so
`ω' ∈ B₂` and by `lowered_config_leaves_window` `(ω', qs ω) ∈ E₂`, `ω' ∉ A`; `q' = qo ω'` has `(ω', q') ∈ E₂`
(`exists_detourBorelModification`) and `ω ∈ A` gives
`D_max(ω) < M + δ₀/4`, so `usesEdge_of_detourInfty_gt` gives `e ∈ E(q')`; then `short_segment_of_mem_out_selection` (with `ω ∈ C n`) gives `b - a ≤ 4 L n + 1` and `e ∈ S_out(ω')`,
i.e. `ω' ∈ R n e`. Then `PartB.condExp_indicator_le_of_lower` with `c = t₀ - δ₀` and `δ = δ₀` (the lower bound is
clause 2 of `IsA2Constants`, or `redraw_condExp_landing_gt`), `I = A ∩ C' n ∩ elig n e` and target `R n e ∪ Ωmᶜ`, followed by
`PartB.Transfer.condExp_indicator_union_compl_ae_eq` with `G = Ωm`, gives
`δ₀ · P[1_{A ∩ C' n ∩ elig n e} | other edges] ≤ P[1_{R n e} | other edges]` a.e., which is `hcond`. -/
theorem measure_detourWindowEvent_eq_zero (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {J : Chart} (hJ : IsChart P μ Q J) {α β : Slope} (hI : IsRationalBin μ Q J α β)
    (Pstar : List Vertex) (hPstar : IsSimplePathFrom 0 Pstar)
    {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (M : ℝ) (hM : 0 ≤ M)
    (E₁ E₂ : Set (Config × (ℤ → Vertex)))
    (hE₁ : E₁ = {p | ∃ h : p.2 ∈ Qbi p.1 0 (J.openBin μ α β) Pstar,
      detourInfty p.1 p.2 (Qbi.isBigeodesic h) Pstar.length ∈
        Set.Ioo (((M - δ₀ / 4 : ℝ)) : EReal) (((M + δ₀ / 4 : ℝ)) : EReal)})
    (hE₂ : E₂ = {p | ∃ h : p.2 ∈ Qbi p.1 0 (J.openBin μ α β) Pstar,
      detourInfty p.1 p.2 (Qbi.isBigeodesic h) Pstar.length ∈
        Set.Ioo (((M + δ₀ / 4 : ℝ)) : EReal) ⊤})
    (L : ℝ) (hL : 0 ≤ L) (C : ℕ → Set Config) (hCmeas : ∀ n, MeasurableSet (C n))
    (hCtend : Tendsto (fun n => P (C n)) atTop (𝓝 1))
    (hCgeo : ∀ (n : ℕ) (ω : Config), ω ∈ C n →
      ∀ x y : Vertex, max |x.1| |x.2| ≤ ((2 * n : ℕ) : ℤ) → max |y.1| |y.2| ≤ ((2 * n : ℕ) : ℤ) →
        ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p → (p.length : ℝ) ≤ L * ((2 * n : ℕ) : ℝ))
    (hCheavy : ∀ (n : ℕ) (ω : Config), ω ∈ C n →
      ∀ x y : Vertex, max |x.1| |x.2| = (n : ℤ) → max |y.1| |y.2| = ((2 * n : ℕ) : ℤ) →
        ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p →
          γ * n < (p.darts.countP fun d => t₀ < (ω ⟨d.edge, d.edge_mem⟩ : ℝ) : ℕ))
    (Ωm A B₂ : Set Config) (qs qo : Config → ℤ → Vertex)
    (hΩm : MeasurableSet Ωm) (hΩm1 : P Ωm = 1) (hA : MeasurableSet A) (hB₂ : MeasurableSet B₂)
    (hqs : Measurable qs) (hqo : Measurable qo)
    (hAdef : A = Ωm ∩ {ω | detourMax ω 0 (J.openBin μ α β) Pstar ∈
      Set.Ico ((M : ℝ) : EReal) (((M + δ₀ / 4 : ℝ)) : EReal)})
    (hB₂_def : ∀ ω ∈ Ωm, ω ∈ B₂ ↔ ω ∈ Prod.fst '' E₂)
    (hqsE : ∀ ω ∈ A, (ω, qs ω) ∈ E₁) (hqoE : ∀ ω ∈ Ωm ∩ B₂, (ω, qo ω) ∈ E₂) :
    P A = 0 := by
  exact Wired.F421 P hP hμ hQ hJ hI Pstar hPstar hc M hM E₁ E₂ hE₁ hE₂ L hL C hCmeas hCtend hCgeo hCheavy Ωm A B₂ qs qo hΩm hΩm1 hA hB₂ hqs hqo hAdef hB₂_def hqsE hqoE

/-- **Every window is null.** For every
`M ≥ 0`, `P(A_M^raw) = 0` where `A_M^raw = {ω : D_max^{+,k₀}(0; I₀, P_*; ω) ∈ [M, M + δ₀/4)}` (outer measure: the set
is only universally measurable). Uses: `exists_detourBorelModification`, `exists_detourGoodEvents`, `measure_detourWindowEvent_eq_zero`. Proof: take the
data `(Ωm, A, B₂, qs, qo)` of `exists_detourBorelModification` and `(L, C)` of `exists_detourGoodEvents`;
`measure_detourWindowEvent_eq_zero` gives `P A = 0`; `A = Ωm ∩ A_M^raw` with `P(Ωm^c) = 0`, so `A_M^raw ⊆ A ∪ Ωm^c` is
null. -/
theorem measure_detourWindow_eq_zero (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {J : Chart} (hJ : IsChart P μ Q J) {α β : Slope} (hI : IsRationalBin μ Q J α β)
    (Pstar : List Vertex) (hPstar : IsSimplePathFrom 0 Pstar)
    {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (M : ℝ) (hM : 0 ≤ M) :
    P {ω | detourMax ω 0 (J.openBin μ α β) Pstar ∈
      Set.Ico ((M : ℝ) : EReal) (((M + δ₀ / 4 : ℝ)) : EReal)} = 0 := by
  exact Wired.F422 P hP hμ hQ hJ hI Pstar hPstar hc M hM

/-- **No finite maximal path-detour
cost.** For every `x ∈ ℤ²`, rational bin `I₀ = (α₀, β₀)_J`, integer `k₀ ≥ 0` and finite simple path `P_*` from `x` of
length `k₀` (`Pstar : List Vertex`, `k₀ = |Pstar|`), `P(D_max^{+,k₀}(x; I₀, P_*; ω) ∈ [0, ∞)) = 0`. The standing
contradiction hypothesis is part of `IsChart`. Uses: `measure_detourWindow_eq_zero`, the covariance of `D_max` under
lattice shifts, and `D_max = ⊥ ∨ D_max ≥ 0`. Proof: let
`δ₀` be the constant of A2 (vii) (`hP.downwardFiniteEnergy`). Translate: by the covariance of `D_max` under lattice shifts and the translation invariance of
`P` (`hP.ergodic.1 x`), `P{D_max(x; I₀, P_*) ∈ [0, ∞)} = P{D_max(0; I₀, P_* - x) ∈ [0, ∞)}` and
`P_* - x` is a simple path from `0` of the same length. For `x = 0`: `D_max ∈ [0, ∞)` implies `D_max ∈ [jδ₀/4, (j+1)δ₀/4)`
for some `j ∈ ℕ` (the values lie in `[0, ∞)`), so the event is contained in the countable union of the windows
`A_{jδ₀/4}^raw`, each null by `measure_detourWindow_eq_zero` (`measure_iUnion_null`). -/
theorem measure_detourMax_mem_Ico_eq_zero (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {J : Chart} (hJ : IsChart P μ Q J) {α β : Slope} (hI : IsRationalBin μ Q J α β)
    (x : Vertex) (Pstar : List Vertex) (hPstar : IsSimplePathFrom x Pstar) :
    P {ω | detourMax ω x (J.openBin μ α β) Pstar ∈ Set.Ico (0 : EReal) ⊤} = 0 := by
  exact Wired.F423 P hP hμ hQ hJ hI x Pstar hPstar

end AhlbergHoffman.A2.PartF
