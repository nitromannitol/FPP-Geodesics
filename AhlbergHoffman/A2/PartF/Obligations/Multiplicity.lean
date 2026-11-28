/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.PartF.Core.Constants
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.OtherEdges
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import AhlbergHoffman.A2.PartF.Wired

/-!
# Finite vertex slope multiplicity

Almost surely, at every vertex only finitely many bigeodesic slopes lie in `int(J)`. The proof bounds the expected
number of slopes carried by a heavy edge.

The coupling `(ω', ω)` is a probability measure `ν` on `Config × Config` (data with a specification,
`exists_redrawCoupling`): both marginals equal `P` and the two configurations agree off `e₀`; the pathwise steps
(`coneHeight_le_add_two_of_lowering`, `excess_gt_of_lowering`) are stated for every such `ν` and hold `ν`-almost surely.
The heavy-edge count
`N_{e₀}(H₀)` is `heavyEdgeCount` (a `ℝ≥0∞`-valued cardinality, so its finiteness in expectation is a
conclusion). The partitions `Π_j` are the `Q`-exhaustion partitions (not mesh `→ 0`): `qs` is an
enumeration of `Q ∩ J` with `qs 0 = ρ_ℓ`, `qs 1 = ρ_r`, and the cells of `Π_j` are the pairs of consecutive points of
`{qs 0, …, qs (j-1)}` in `r`-order. The constants `t₀, δ₀, γ` of clause (vii) of assumption A2 are `IsA2Constants`. Standing
data throughout: shape norm, slope net, canonical data, chart.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-- **The event `A^I_{e₀}(H₀)` is Borel.** There is a Borel
event `Ω₁` of full measure such that for every `H₀ ≥ 1`, every edge `e₀ ∋ 0` and every rational bin `I = (α, β)_J`
the set `Ω₁ ∩ A^I_{e₀}(H₀)` (`edgeBinEvent`: `max_{u ∈ K₁(0)} H_J(u; ω) ≤ H₀`, `ω_{e₀} > t₀`, and `∃ q ∈ Qbi_{0,I}(ω)`
with `e₀ ∈ E(q)`) is Borel. Uses: the Borel measurability of the nonemptiness of `Qbi_{0,I}(ω)` through a fixed edge `e ∋ 0`,
`coneHeight_covariant_measurable` (`H_J(z; ·)` is Borel). Proof: `ω ↦ coneHeight C J ω u` is Borel for each `u` (a
countable supremum of Borel coordinate functions of the measurable rays `C.G r ω u`, `r ∈ {±ρ_ℓ, ±ρ_r}`), so the
heavy-cone event `{ω_{e₀} > t₀, ∀ u ∈ K₁(0), H_J(u; ω) ≤ H₀}` (a finite intersection) is Borel, and the nonemptiness
event with edge `e₀ ∋ 0` is Borel on the common full event `Ω₁` of that measurability statement. -/
theorem exists_measurableSet_edgeBinEvent (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) :
    ∃ Ω₁ : Set Config, MeasurableSet Ω₁ ∧ (∀ᵐ ω ∂P, ω ∈ Ω₁) ∧
      ∀ H₀ : ℝ, 1 ≤ H₀ → ∀ e₀ : Edge, (0 : Vertex) ∈ (e₀ : Sym2 Vertex) → ∀ α β : Slope,
        IsRationalBin μ Q J α β → MeasurableSet (Ω₁ ∩ edgeBinEvent C J t₀ H₀ e₀ (J.openBin μ α β)) := by
  exact Wired.F330 P hP hμ hQ hC hJ hc

/-- **The coupling by conditional redraw of `ω_{e₀}`.** Under
A2 with the constants `t₀, δ₀`, for every edge `e₀` there is a probability measure `ν` on `Config × Config` (the law of
`(ω', ω)`) such that both marginals are `P`, `ω'_f = ω_f` for `f ≠ e₀` `ν`-almost surely, the two `e₀`-coordinates are
conditionally independent given `(ω_f)_{f ≠ e₀}` with the conditional law of `ω_{e₀}` (for measurable `A, B`:
`ν(A × B) = ∫ P(A | 𝓕_{≠e₀}) P(B | 𝓕_{≠e₀}) dP`), and, by clause (vii)(a), for every Borel `A`,
`δ₀ P(A) ≤ ν{ω' ∈ A, ω_{e₀} < t₀ - δ₀}` (conditional probability `> δ₀` of the event `ω_{e₀} < t₀ - δ₀` given `ω'`).
Uses: `IsA2Constants` (clause (vii)(a): `δ₀ < P(ω_e < t₀ - δ₀ | 𝓕_{≠e})` a.s.), `AhlbergHoffman.A2.otherEdges`,
`MeasureTheory.Measure.condKernel` / `ProbabilityTheory.condDistrib` (regular conditional distributions on the Polish
space `ℝ≥0`). Proof: write `Config ≃ᵐ ℝ≥0 × (Edge∖{e₀} → ℝ≥0)`, let `κ` be the regular conditional law of `ω_{e₀}`
given the other coordinates (kernel on the Polish space `ℝ≥0`), and let `ν` be the law of `((o, a), (o, b))` with `o ~ P_{≠e₀}`
and `a, b` independent draws from `κ(o)`. The marginals are `P` (disintegration), the sections agree off `e₀`
by construction, the displayed formula is Fubini for the product kernel `κ ⊗ κ`, and the last inequality follows by
taking `B = {ω_{e₀} < t₀ - δ₀}` and `P(B | 𝓕_{≠e₀}) > δ₀` a.s. -/
theorem exists_redrawCoupling (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (e₀ : Edge) :
    ∃ ν : Measure (Config × Config), IsProbabilityMeasure ν ∧ ν.map Prod.fst = P ∧ ν.map Prod.snd = P ∧
      (∀ᵐ p ∂ν, ∀ f : Edge, f ≠ e₀ → p.1 f = p.2 f) ∧
      (∀ A B : Set Config, MeasurableSet A → MeasurableSet B →
        (ν {p | p.1 ∈ A ∧ p.2 ∈ B}).toReal =
          ∫ ω, condExp (otherEdges e₀) P (A.indicator fun _ => (1 : ℝ)) ω *
            condExp (otherEdges e₀) P (B.indicator fun _ => (1 : ℝ)) ω ∂P) ∧
      ∀ A : Set Config, MeasurableSet A →
        ENNReal.ofReal δ₀ * P A ≤ ν {p | p.1 ∈ A ∧ (p.2 e₀ : ℝ) < t₀ - δ₀} := by
  exact Wired.F331 P hP hc e₀

/-- **A bigeodesic through a lowered edge persists.**
Let `ω, ω'` be configurations with `ω_f = ω'_f` for `f ≠ e₀` and `ω_{e₀} ≤ ω'_{e₀}` (in the application `ω_{e₀} = ω'_{e₀} - d`,
`d > δ₀`), and `q ∈ Qbi_{x,I,P_*}(ω')` a bigeodesic traversing `e₀`. Then `q ∈ Qbi_{x,I,P_*}(ω)`, and the slopes of `q⁺` and
of `q⁻` are unchanged: a functional `ρ` is the Busemann slope of the forward (resp. backward) ray in `ω` iff in `ω'`.
(Deterministic; no almost-sure event is needed: the slope exists because both rays have Busemann functions.) Uses:
`AhlbergHoffman.A2.PartB.Transfer.isGeodesic_update_of_mem_edges`, `AhlbergHoffman.A2.PartB.Transfer.walkCost_update_eq_of_mem_edges`,
`AhlbergHoffman.A2.PartE.passageTime_update_ray_of_edge` (lowering an edge of a geodesic keeps it geodesic),
`AhlbergHoffman.R418.exists_isBusemann`, `AhlbergHoffman.Bigeo.Part1.eq_of_busemannLinearTo_of_finite` (equal slope when
the cocycles differ by a bounded amount). Proof: `T_ω ≤ T_{ω'} ≤ T_ω + d` everywhere (`d = ω'_{e₀} - ω_{e₀}`), as a
minimizing path is simple (weights `≥ 0`) and uses `e₀` at most once. A segment of `q` containing `e₀` has
`T_ω(seg) = T_{ω'}(seg) - d = T_{ω'}(x, y) - d ≤ T_ω(x, y)`, so it is a geodesic of `ω`; every segment of `q` is contained in one that
contains `e₀` (`q` is bi-infinite), and subsegments of geodesics are geodesics, so `q` is a bigeodesic of `ω` (and
injective, with the same prefix). The Busemann functions `B^ω, B^{ω'}` of `q^±` exist (rays) and
`|B^ω(0, y) - B^{ω'}(0, y)| ≤ 2d`, a bounded difference, which does not change the asymptotic slope. -/
theorem qbi_of_lowering {ω ω' : Config} {e₀ : Edge} (hoff : ∀ f : Edge, f ≠ e₀ → ω f = ω' f)
    (hle : ω e₀ ≤ ω' e₀) {x : Vertex} {I : Set Slope} {pfx : List Vertex} {q : ℤ → Vertex}
    (hq : q ∈ Qbi ω' x I pfx) (he : UsesEdge q e₀) :
    q ∈ Qbi ω x I pfx ∧
      (∀ ρ : Slope, BusemannLinearTo ω (fun n : ℕ => q n) ρ ↔ BusemannLinearTo ω' (fun n : ℕ => q n) ρ) ∧
      (∀ ρ : Slope, BusemannLinearTo ω (fun n : ℕ => q (-(n : ℤ))) ρ ↔
        BusemannLinearTo ω' (fun n : ℕ => q (-(n : ℤ))) ρ) := by
  exact Wired.F332 hoff hle hq he

/-- **Existence of the covariant Borel family `B_I`.** For a rational bin `I = (α, β)_J` and a parameter `H ≥ 1` (the
multiplicity bound uses `H = H₀ + 2`), there is a `θ_{ℓ(H)e₁}`-covariant Borel event family `B_I(x)`, `x ∈ Λ_H` (`IsBinEventFamily`) with
`B_I(0) = {ω ∈ Ω₁ : H_J(0; ω) ≤ H, Sbi(0; ω) ∩ I ≠ ∅}` almost surely, i.e. for almost every `ω`,
`ω ∈ B_I(0) ↔ H_J(0; ω) ≤ H ∧ Sbi(0; ω) ∩ I ≠ ∅`. Uses: the Borel measurability of `{Qbi_{0,I} ≠ ∅}` on `Ω₁`, and
`Sbi(0; ω) ∩ I ≠ ∅ ↔ Qbi_{0,I}(ω) ≠ ∅` (`mem_bigeoSlopes_iff_Qbi_nonempty`), `coneHeight_covariant_measurable` (`H_J` is
Borel and `H_J(z; ω) = H_J(0; θ_z ω)` on `Ω₁`), `AhlbergHoffman.A2.PartD.exists_invariant_measurableSet_of_ae` (a
translation-invariant Borel full event inside an almost-sure event). Proof: take an invariant Borel full event `Ω₁'` on which
the covariance of `H_J` holds for all `z ∈ ℤ²` and on which `{Qbi_{0,I} ≠ ∅}` is Borel; put
`B_I(0) := Ω₁' ∩ {H_J(0; ·) ≤ H} ∩ {Qbi_{0,I} ≠ ∅}` and `B_I(x) := θ_x⁻¹ B_I(0)` for all `x`. These are Borel
(`latticeShift` is measurable), `B_I(x) = θ_x⁻¹ B_I(0)` by definition, and `B_I(x) ⊆ {H_J(x; ·) ≤ H, Sbi(x; ·) ∩ I ≠ ∅}`
by covariance of `H_J` on `Ω₁'` and the (deterministic) covariance `bigeoSlopes ω x = bigeoSlopes (θ_x ω) 0`. -/
theorem exists_isBinEventFamily_coneHeight (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {α β : Slope} (hαβ : IsRationalBin μ Q J α β) {H : ℝ} (hH : 1 ≤ H) :
    ∃ B : Vertex → Set Config, IsBinEventFamily C J H (J.openBin μ α β) B ∧
      ∀ᵐ ω ∂P, (ω ∈ B 0 ↔ coneHeight C J ω 0 ≤ (H : EReal) ∧
        (bigeoSlopes ω 0 ∩ J.openBin μ α β).Nonempty) := by
  exact Wired.F333 P hP hμ hQ hC hJ hαβ hH

/-- **The lowered configuration has cone height at
most `H₀ + 2`.** Let `ν` be a coupling of `ω'` and `ω` (both marginals `P`, equal off `e₀ ∋ 0`; `exists_redrawCoupling`). Then `ν`-almost
surely, if `ω' ∈ A^I_{e₀}(H₀)` and `ω_{e₀} < t₀ - δ₀`, then `H_J(0; ω) ≤ H₀ + 2` and `Sbi(0; ω) ∩ I ≠ ∅` (so `ω ∈ B_I(0)` of
parameter `H₀ + 2`). Uses: `qbi_of_lowering` (a witness `q ∈ Qbi_{0,I}(ω')` through `e₀` stays in `Qbi_{0,I}(ω)`, so
`Sbi(0; ω) ∩ I ≠ ∅`), `ae_bigeodesic_smooth_reduction` and `AhlbergHoffman.A2.fixed_slope_uniqueness` (for a fixed
`s ∈ D`, a.s. `G_s(x)` is the unique ray from `x` linear to `s`, at every `x`), `ae_ray_mem_Qplus_of_label_mem_arc` and
`ae_ray_mem_Qminus_of_neg_label_mem_arc` (the rays of `ω'`
lie in the cones `Q^±(·, H₀)` at the vertices of `K₁(0)`), `AhlbergHoffman.A2.PartB.Transfer.isGeodesic_update_of_mem_edges`
(a ray avoiding the raised edge stays a ray). Proof: `ω_{e₀} < t₀ - δ₀ < t₀ < ω'_{e₀}`, so `ω ≤ ω'` with the edges equal
off `e₀`, and both marginals are `P`, so `ν`-a.s. `ω, ω'` lie in the full events of the canonical data, of fixed-slope uniqueness and `Ω₁`. For each of the four
boundary slopes `s ∈ {±ρ_ℓ, ±ρ_r} ⊆ Q` (`Q` is `D₄`-closed): if `G_s(0; ω)` avoids `e₀`, it is a ray of `ω'` (raising `e₀`
keeps geodesics that avoid it) linear to `s` (bounded change of the cocycle), hence equals `G_s(0; ω')` by uniqueness,
which lies in `Q^±(0, H₀)` because `H_J(0; ω') ≤ H₀`; if it traverses `e₀ = {0, v}` it does so at its first step
(rays are simple), its tail from `v` avoids `e₀` and equals `G_s(v; ω')`, contained in `Q^±(v, H₀) ⊆ Q^±(0, H₀ + 2)` since
`v ∈ K₁(0)`, `max_{u ∈ K₁(0)} H_J(u; ω') ≤ H₀` and `s_J = 1/3` (`|v_i| ≤ 1`). Hence `H_J(0; ω) ≤ H₀ + 2`. -/
theorem coneHeight_le_add_two_of_lowering (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) {α β : Slope} (hαβ : IsRationalBin μ Q J α β)
    {H₀ : ℝ} (hH₀ : 1 ≤ H₀) {e₀ : Edge} (h0 : (0 : Vertex) ∈ (e₀ : Sym2 Vertex))
    {ν : Measure (Config × Config)} (hν₁ : ν.map Prod.fst = P) (hν₂ : ν.map Prod.snd = P)
    (hag : ∀ᵐ p ∂ν, ∀ f : Edge, f ≠ e₀ → p.1 f = p.2 f) :
    ∀ᵐ p ∂ν, p.1 ∈ edgeBinEvent C J t₀ H₀ e₀ (J.openBin μ α β) → (p.2 e₀ : ℝ) < t₀ - δ₀ →
      coneHeight C J p.2 0 ≤ ((H₀ + 2 : ℝ) : EReal) ∧ (bigeoSlopes p.2 0 ∩ J.openBin μ α β).Nonempty := by
  exact Wired.F334 P hP hμ hQ hC hJ hc hαβ hH₀ h0 hν₁ hν₂ hag

/-- **The crossing excess exceeds `δ₀`.** Let
`B_I` be a family with parameter `H₀ + 2` (`IsBinEventFamily` with `B_I(0) = {H_J(0) ≤ H₀ + 2,
Sbi(0) ∩ I ≠ ∅}` almost surely; `exists_isBinEventFamily_coneHeight`) and `ν` a coupling as in `coneHeight_le_add_two_of_lowering`. Then `ν`-almost surely, if `ω' ∈ A^I_{e₀}(H₀)` and
`ω_{e₀} < t₀ - δ₀`: `ω ∈ B_I(0)`, the crossing excess `X_I(0; ω)` (parameter `H₀ + 2`) exists, and every value of it is
`> δ₀`. Uses: `coneHeight_le_add_two_of_lowering`, `qbi_of_lowering`, `ae_exists_isFirstReturn` (the first return exists, so `X_I(0; ω)` has a value),
`exists_mem_G_alpha_inter_forwardRay`, `exists_mem_G_neg_beta_inter_backwardRay` and `crossingSum_eq_triExcess_add_bDefect`/`isCrossingExcess_nonneg_and_eq`
(the telescoping statements with parameter `H₀ + 2` and spacing `ℓ₂ = ℓ(H₀ + 2)`: `w^±` and the crossing identity), `coneSeparation`
(`G_α(y)[y, w⁺]` and `G_{-β}(y)[y, w⁻]` avoid `K₁(0) ⊇ {0, v}`, hence `e₀`),
`AhlbergHoffman.A2.PartB.Transfer.walkCost_update_eq_of_mem_edges`. Proof: `ω ∈ B_I(0)` by `coneHeight_le_add_two_of_lowering` and the
specification of `B_I`; pick `q ∈ Qbi_{0,I}(ω')` with `e₀ ∈ E(q)` (definition of `A^I_{e₀}(H₀)`), `q ∈ Qbi_{0,I}(ω)` by `qbi_of_lowering`, and
`w^± ∈ G_α(y; ω) ∩ q⁺`, `G_{-β}(y; ω) ∩ q⁻` outside `K₁(0)` by `exists_mem_G_alpha_inter_forwardRay`/`exists_mem_G_neg_beta_inter_backwardRay` (applied in `ω`, `y = y_I(0; ω)`). The two ray segments
`G_α(y; ω)[y, w⁺]`, `G_{-β}(y; ω)[y, w⁻]` avoid `e₀`, so, being geodesics of `ω ≤ ω'` avoiding the raised edge,
`T_ω(y, w^±) = T_{ω'}(y, w^±)`, whereas `e₀ ∈ E(q[w⁻, w⁺])` gives `T_ω(w⁻, w⁺) = T_{ω'}(w⁻, w⁺) - d`, `d = ω'_{e₀} - ω_{e₀} > δ₀`
(`ω'_{e₀} > t₀`, `ω_{e₀} < t₀ - δ₀`). So `Δ^ω(y; w⁻, w⁺) = Δ^{ω'}(y; w⁻, w⁺) + d ≥ d > δ₀` (triangle inequality in `ω'`),
and by the crossing identity `X_I(0; ω) ≥ Δ^ω > δ₀`. -/
theorem excess_gt_of_lowering (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) {α β : Slope} (hαβ : IsRationalBin μ Q J α β)
    {H₀ : ℝ} (hH₀ : 1 ≤ H₀) {e₀ : Edge} (h0 : (0 : Vertex) ∈ (e₀ : Sym2 Vertex))
    {B : Vertex → Set Config} (hB : IsBinEventFamily C J (H₀ + 2) (J.openBin μ α β) B)
    (hB0 : ∀ᵐ ω ∂P, (ω ∈ B 0 ↔ coneHeight C J ω 0 ≤ ((H₀ + 2 : ℝ) : EReal) ∧
      (bigeoSlopes ω 0 ∩ J.openBin μ α β).Nonempty))
    {ν : Measure (Config × Config)} (hν₁ : ν.map Prod.fst = P) (hν₂ : ν.map Prod.snd = P)
    (hag : ∀ᵐ p ∂ν, ∀ f : Edge, f ≠ e₀ → p.1 f = p.2 f) :
    ∀ᵐ p ∂ν, p.1 ∈ edgeBinEvent C J t₀ H₀ e₀ (J.openBin μ α β) → (p.2 e₀ : ℝ) < t₀ - δ₀ →
      p.2 ∈ B 0 ∧ (∃ v : ℝ, IsCrossingExcess (H₀ + 2) C α β B 0 p.2 v) ∧
        ∀ v : ℝ, IsCrossingExcess (H₀ + 2) C α β B 0 p.2 v → δ₀ < v := by
  exact Wired.F335 P hP hμ hQ hC hJ hc hαβ hH₀ h0 hB hB0 hν₁ hν₂ hag

/-- **The coupling step**: integrating over the coupling,
`δ₀ P(A^I_{e₀}(H₀)) ≤ P(ω ∈ B_I(0), X_I(0; ω) > δ₀)`, where `B_I` is the family of `exists_isBinEventFamily_coneHeight` with parameter `H₀ + 2` and
`X_I(0)` (a Borel representative `X₀`, `exists_measurable_isCrossingExcess`) the crossing excess for that parameter. Uses: `exists_redrawCoupling` (the coupling `ν`),
`excess_gt_of_lowering`, `exists_measurableSet_edgeBinEvent` (the event `A^I_{e₀}(H₀)` is Borel modulo a null set), `exists_measurable_isCrossingExcess`. Proof: for the coupling `ν` of `exists_redrawCoupling` and the Borel full
event `Ω₁` of `exists_measurableSet_edgeBinEvent`, `δ₀ P(A) = δ₀ P(Ω₁ ∩ A) ≤ ν{ω' ∈ Ω₁ ∩ A, ω_{e₀} < t₀ - δ₀}` (the last clause of `exists_redrawCoupling`) `≤ ν{ω ∈ B_I(0), X₀(ω) > δ₀}`
(`excess_gt_of_lowering`, and `ν`-a.s. `X₀(ω)` is the crossing excess, the second marginal being `P`) `= P(B_I(0) ∩ {X₀ > δ₀})` (second marginal). -/
theorem mul_measure_edgeBinEvent_le (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) {α β : Slope} (hαβ : IsRationalBin μ Q J α β)
    {H₀ : ℝ} (hH₀ : 1 ≤ H₀) {e₀ : Edge} (h0 : (0 : Vertex) ∈ (e₀ : Sym2 Vertex))
    {B : Vertex → Set Config} (hB : IsBinEventFamily C J (H₀ + 2) (J.openBin μ α β) B)
    (hB0 : ∀ᵐ ω ∂P, (ω ∈ B 0 ↔ coneHeight C J ω 0 ≤ ((H₀ + 2 : ℝ) : EReal) ∧
      (bigeoSlopes ω 0 ∩ J.openBin μ α β).Nonempty))
    {X₀ : Config → ℝ} (hX₀m : Measurable X₀)
    (hX₀ : ∀ᵐ ω ∂P, IsCrossingExcess (H₀ + 2) C α β B 0 ω (X₀ ω)) :
    ENNReal.ofReal δ₀ * P (edgeBinEvent C J t₀ H₀ e₀ (J.openBin μ α β)) ≤ P (B 0 ∩ {ω | δ₀ < X₀ ω}) := by
  exact Wired.F336 P hP hμ hQ hC hJ hc hαβ hH₀ h0 hB hB0 hX₀m hX₀

/-- **The bin estimate.** For `H₀ ≥ 1`, an edge `e₀ ∋ 0` and a
rational bin `I = (α, β)_J`:
`P(A^I_{e₀}(H₀)) ≤ ℓ(H₀ + 2)(r(β) - r(α))/δ₀²`, i.e.
`δ₀ P(A^I_{e₀}(H₀)) ≤ P(B_I(0), X_I(0) > δ₀) ≤ E[X_I(0)]/δ₀ ≤ ℓ(H₀ + 2)(r(β) - r(α))/δ₀`. Uses: `mul_measure_edgeBinEvent_le`, `exists_isBinEventFamily_coneHeight` (the
family `B_I` for `H = H₀ + 2`), `exists_measurable_isCrossingExcess` and `integral_crossingExcess_le` (the telescoping bound with `H₀ + 2`: `E[X_I(0)] ≤ ℓ(H₀ + 2)(r(β) - r(α))`),
Markov's inequality. Proof: choose `B_I` (`exists_isBinEventFamily_coneHeight`, `H = H₀ + 2 ≥ 1`) and a Borel representative `X₀` of its crossing excess (`exists_measurable_isCrossingExcess`);
`mul_measure_edgeBinEvent_le` gives `δ₀ P(A) ≤ P(B_I(0) ∩ {X₀ > δ₀})`; Markov's inequality gives `P(X₀ > δ₀) ≤ δ₀⁻¹ ∫ X₀` as `X₀ ≥ 0` (`isCrossingExcess_nonneg_and_eq`); `integral_crossingExcess_le`
bounds `∫ X₀ ≤ ℓ(H₀ + 2)(r(β) - r(α))`; divide by `δ₀`. -/
theorem measure_edgeBinEvent_le (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) {α β : Slope} (hαβ : IsRationalBin μ Q J α β)
    {H₀ : ℝ} (hH₀ : 1 ≤ H₀) {e₀ : Edge} (h0 : (0 : Vertex) ∈ (e₀ : Sym2 Vertex)) :
    P (edgeBinEvent C J t₀ H₀ e₀ (J.openBin μ α β)) ≤
      ENNReal.ofReal ((ell (H₀ + 2) : ℝ) * (Chart.r β - Chart.r α) / δ₀ ^ 2) := by
  exact Wired.F337 P hP hμ hQ hC hJ hc hαβ hH₀ h0

/-- **The pathwise count**: `N_{e₀}(H₀; ω)` is the limit of the
occupied-bin counts of the `Q`-exhaustion partitions. Let `qs` enumerate `Q ∩ J` with `qs 0 = ρ_ℓ`, `qs 1 = ρ_r`, and let
`Π_j` be the partition of `J` cut at `qs 0, …, qs (j - 1)`: its cells are the pairs `(a, b)` of cut points with
`r(a) < r(b)` and no cut point strictly between. Almost surely, `N_{e₀}(H₀; ω) = sup_j N_j(ω)`, where `N_j(ω)` is the
indicator of `{ω_{e₀} > t₀, max_{u ∈ K₁(0)} H_J(u; ω) ≤ H₀}` times the number of cells `(a, b)` of `Π_j` with some
`q ∈ Qbi_{0,(a,b)_J}(ω)` through `e₀`. Uses: `ae_bigeodesic_smooth_reduction` (on `Ω₁`, `ρ(q⁺) ∈ D_sm` is not in
`Q`, so no slope sits on a cut point), `accumulation_sets` (`D_sm ∩ int(J) ⊆ D_acc^- ∩ D_acc^+`, so
a `Q`-point lies strictly between two distinct smooth slopes of `int(J)`), `chartR_strictMonoOn`, `chartR_homeomorph`, the fact that the slope of a
bigeodesic through `e₀` lies in `int(J)` iff it lies in some open bin. Proof: on `Ω₁` every slope `ρ ∈ slopesThroughEdge
μ J ω e₀` lies in `int(J) ∩ D_sm`, hence in the interior of exactly one cell of each `Π_j`; distinct cells hold distinct
slopes, so `N_j ≤ N`; the partitions refine (`Π_{j+1}` refines `Π_j`), so `N_j` is nondecreasing; for any finite set of
slopes (distinct smooth slopes of `int(J)`) some `j` separates them by a `Q`-point (accumulation from both sides), so
`sup_j N_j ≥` every finite subcount, hence `= N` (also when `N = ∞`). -/
theorem ae_heavyEdgeCount_eq_iSup (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) {H₀ : ℝ} (hH₀ : 1 ≤ H₀) {e₀ : Edge}
    (h0 : (0 : Vertex) ∈ (e₀ : Sym2 Vertex)) {qs : ℕ → Slope} (hqs : range qs = Q ∩ J.arc μ)
    (hq0 : qs 0 = J.ρl) (hq1 : qs 1 = J.ρr) :
    ∀ᵐ ω ∂P, heavyEdgeCount μ C J t₀ H₀ e₀ ω =
      ⨆ j : ℕ, (heavyConeEvent C J t₀ H₀ e₀).indicator (fun ω' : Config =>
        (({ab : Slope × Slope | ab.1 ∈ qs '' Iio j ∧ ab.2 ∈ qs '' Iio j ∧ Chart.r ab.1 < Chart.r ab.2 ∧
            (∀ c ∈ qs '' Iio j, ¬ (Chart.r ab.1 < Chart.r c ∧ Chart.r c < Chart.r ab.2)) ∧
            ∃ q ∈ Qbi₀ ω' 0 (J.openBin μ ab.1 ab.2), UsesEdge q e₀}.encard : ℕ∞) : ℝ≥0∞)) ω := by
  exact Wired.F338 P hP hμ hQ hC hJ hc hH₀ h0 hqs hq0 hq1

/-- **The expectation bound**:
`E[N_{e₀}(H₀)] ≤ ℓ(H₀ + 2)(r(ρ_r) - r(ρ_ℓ))/δ₀²` (`N_{e₀}(H₀)` is `heavyEdgeCount`, `ℝ≥0∞`-valued, and the lower integral
is the expectation as the count is almost surely equal to a Borel function). Uses: `measure_edgeBinEvent_le` (the bin estimate for the
cells), `ae_heavyEdgeCount_eq_iSup` (the count is the supremum of the cell counts), `exists_measurableSet_edgeBinEvent` (Borelness of the cell events modulo `Ω₁`),
`chartR_strictMonoOn`, `chartR_homeomorph` (`r` increasing on `J`: the `r`-lengths of the cells of any `Π_j` sum to at most
`r(ρ_r) - r(ρ_ℓ)`, as all cut points lie in `Q ∩ J` and `r(J) = [r(ρ_ℓ), r(ρ_r)]`), monotone convergence.
Proof: by `ae_heavyEdgeCount_eq_iSup`, `N = sup_j N_j` almost surely with `N_j` a finite sum of indicators of the events `A^{(a,b)}_{e₀}(H₀)` over the cells of
`Π_j`, a nondecreasing sequence of a.e.-Borel functions; `E[N_j] = ∑_{(a,b) ∈ Π_j} P(A^{(a,b)}_{e₀}(H₀)) ≤ ∑ ℓ(H₀ + 2)(r(b) - r(a))/δ₀² ≤
ℓ(H₀ + 2)(r(ρ_r) - r(ρ_ℓ))/δ₀²` by `measure_edgeBinEvent_le` and the telescoping of consecutive cut points; monotone convergence gives the bound for `N`. -/
theorem lintegral_heavyEdgeCount_le (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) {H₀ : ℝ} (hH₀ : 1 ≤ H₀) {e₀ : Edge}
    (h0 : (0 : Vertex) ∈ (e₀ : Sym2 Vertex)) :
    ∫⁻ ω, heavyEdgeCount μ C J t₀ H₀ e₀ ω ∂P ≤
      ENNReal.ofReal ((ell (H₀ + 2) : ℝ) * (Chart.r J.ρr - Chart.r J.ρl) / δ₀ ^ 2) := by
  exact Wired.F339 P hP hμ hQ hC hJ hc hH₀ h0

/-- **Every heavy edge carries finitely many slopes.**
Almost surely, for every edge `e` with `ω_e > t₀`, the set `{ρ ∈ int(J) : ∃ q bigeodesic through e with ρ(q⁺) = ρ}` is
finite. Uses: `lintegral_heavyEdgeCount_le` (finite expectation of `N_{e₀}(H₀)` for `e₀ ∋ 0`), `ae_heavyEdgeCount_eq_iSup`, `exists_measurableSet_edgeBinEvent` (measurability of the summands),
`ae_coneHeight_nonneg_lt_top` (`H_J(u; ω) < ∞` for every `u` on `Ω₁`), `coneHeight_covariant_measurable` (covariance `H_J(u; θ_z ω) = H_J(u + z; ω)`),
`MeasureTheory.ae_lt_top'`, `AhlbergHoffman.A2.latticeShift` (`θ_z` preserves `P`). Proof: for `e₀ ∋ 0` and `H₀ ∈ ℕ`,
by `ae_heavyEdgeCount_eq_iSup` and `exists_measurableSet_edgeBinEvent` `heavyEdgeCount μ C J t₀ H₀ e₀` is a.e. equal to a supremum of countably many a.e.-measurable
functions, hence `AEMeasurable` (`AEMeasurable.iSup`, `AEMeasurable.congr`); `lintegral_heavyEdgeCount_le` and `MeasureTheory.ae_lt_top'` then
give `N_{e₀}(H₀; ω) < ∞` almost surely (a finite lower integral alone does not suffice), i.e. if `ω_{e₀} > t₀`
and `max_{u ∈ K₁(0)} H_J(u; ω) ≤ H₀` then the slope set is finite. Since `H_J < ∞` on `Ω₁`, `max_{u ∈ K₁(0)} H_J(u; ω) ≤ H₀`
for some `H₀ ∈ ℕ`, so almost surely the slope set of every `e₀ ∋ 0` with `ω_{e₀} > t₀` is finite. For a general edge
`e = e₀ + z` use `slopesThroughEdge μ J ω e = slopesThroughEdge μ J (θ_z ω) (e - z)` (bigeodesics and Busemann slopes
translate; deterministic) and that `θ_z` preserves `P`; take the union over the countably many `(e, H₀)`. -/
theorem ae_finite_slopesThroughEdge (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) :
    ∀ᵐ ω ∂P, ∀ e : Edge, t₀ < (ω e : ℝ) → (slopesThroughEdge μ J ω e).Finite := by
  exact Wired.F340 P hP hμ hQ hC hJ hc

/-- **Finite slope multiplicity at every vertex.** Almost
surely, `Sbi(x; ω) ∩ int(J)` is finite simultaneously for every `x ∈ ℤ²`, and `Sbi(ω) ∩ int(J)` is countable. Uses:
`ae_finite_slopesThroughEdge`, `IsA2Constants` from `hP.downwardFiniteEnergy` (clause (vii)(b)), `AhlbergHoffman.A2.latticeShift`
(translation invariance). Proof: by contradiction, let
`p₀ = P(|Sbi(0; ω) ∩ int(J)| = ∞) > 0` (outer measure; the event `G_n` below is measurable, being a countable intersection of measurable events, so
`P*(S ∩ G_n) ≥ P*(S) - P(G_nᶜ)` by subadditivity). By (vii)(b)
pick `n ≥ 1` with `P(G_n) > 1 - p₀/2`, `G_n` the event that every geodesic from `∂K_n` to `∂K_{2n}` contains a heavy edge
(`γ |G| < #heavy` and `|G| ≥ 1`). On `{|Sbi(0) ∩ int(J)| = ∞} ∩ G_n` (outer probability `> p₀/2 > 0`) every bigeodesic `q`
through `0` has `q⁺` crossing from `∂K_n` to `∂K_{2n}`, so `q⁺` traverses a heavy edge of the finite set `E(K_{2n})`;
assigning to each of the infinitely many slopes `ρ ∈ Sbi(0) ∩ int(J)` such an edge, some single heavy edge carries infinitely
many slopes, contradicting `ae_finite_slopesThroughEdge`. Hence `|Sbi(0; ω) ∩ int(J)| < ∞` almost surely, and by translation invariance
(`bigeoSlopes ω x = bigeoSlopes (θ_x ω) 0`, `P` is `θ_x`-invariant) simultaneously for all `x`; the union over
`x ∈ ℤ²` of finite sets is countable. -/
theorem ae_finite_bigeoSlopes_inter_int (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) :
    ∀ᵐ ω ∂P, (∀ x : Vertex, (bigeoSlopes ω x ∩ J.int μ).Finite) ∧
      (bigeoSlopesAll ω ∩ J.int μ).Countable := by
  exact Wired.F341 P hP hμ hQ hC hJ

/-- **Finite vertex slope multiplicity.** For every `H₀ ≥ 1` and every edge
`e₀ ∋ 0`, `E[N_{e₀}(H₀)] ≤ ℓ(H₀ + 2)(r(ρ_r) - r(ρ_ℓ))/δ₀² < ∞`; consequently almost surely `|Sbi(x; ω) ∩ int(J)| < ∞`
simultaneously for every `x ∈ ℤ²` and `Sbi(ω) ∩ int(J)` is countable. This combines `lintegral_heavyEdgeCount_le` and
`ae_finite_bigeoSlopes_inter_int`. -/
theorem finite_vertex_slope_multiplicity (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) :
    (∀ H₀ : ℝ, 1 ≤ H₀ → ∀ e₀ : Edge, (0 : Vertex) ∈ (e₀ : Sym2 Vertex) →
      ∫⁻ ω, heavyEdgeCount μ C J t₀ H₀ e₀ ω ∂P ≤
          ENNReal.ofReal ((ell (H₀ + 2) : ℝ) * (Chart.r J.ρr - Chart.r J.ρl) / δ₀ ^ 2) ∧
        ∫⁻ ω, heavyEdgeCount μ C J t₀ H₀ e₀ ω ∂P < ∞) ∧
    ∀ᵐ ω ∂P, (∀ x : Vertex, (bigeoSlopes ω x ∩ J.int μ).Finite) ∧
      (bigeoSlopesAll ω ∩ J.int μ).Countable := by
  exact Wired.F342 P hP hμ hQ hC hJ hc

end AhlbergHoffman.A2.PartF
