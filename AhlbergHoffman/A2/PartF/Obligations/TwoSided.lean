/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.PartF.Core.Constants
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import AhlbergHoffman.A2.PartF.Wired

/-!
# Two-sided infinitude of the horizontal slope sets

Conventions. `Sbi(x; ω)` is `bigeoSlopes ω x`, `Sbi^heavy`, `A_{H₀}(x)`, `S_{H₀}(x, ρ; ω)` are `heavyBigeoSlopes`,
`heavyEventA`, `horizontalSet` (`PartF/Core/Qbi.lean`); `H₀ ∈ ℕ` is read as `H₀ ≥ 1` (see remark (1) below). "Two-sided infinite in `x + Λ`" is: infinitely many points
of the set with first coordinate `> x₁`, and infinitely many with first coordinate `< x₁`. The almost-sure events
`Ω₁, Ω_{1,fin}, Ω₂` do not appear: the statements are `∀ᵐ ω ∂P, …` (the invariant Borel full event is
the usual `∀ᵐ` convention). The events `E_right(I₀)`, `E_left(I₀)` at a vertex `x` are introduced by
the defining equations `hEr`, `hEl` for all charts `J`, canonical data `C`, parameters `H₀ ≥ 1`, vertices and rational
bins (notation for the displayed events, not assumptions; the dependence on `(J, C)` is needed by the reflection step
`exists_reflected_chart`). The families `B_I(y)` are `Bfam H₀ I y` with the defining equation `hBfam` (they are
covariant only almost surely, see `exists_crossingExcess_family`). The first return `y_I(0)` is the relation `IsFirstReturn`; `X_I(0)` is
`X α β` with the relation `IsCrossingExcess`; the Q-exhaustion partitions are given by an enumeration `qs` of
`Q ∩ [α₀, β₀]_J` (`hqs`, `hq0`, `hq1`) and the relation "`(α, β)_J` is a bin of `Π_j`" (`∃ a b < j, …`, written inline
as the cut-bin clause below).

Remarks. (1) `H₀ ∈ ℕ` must exclude `0` (reading `H₀ ≥ 1`): the proof applies results that require `H₀ ≥ 1`, among them
`telescoping_bound`. (2) The deduction of the two-sided infinitude from the nullity of the events `E_right`, `E_left`
needs a rational bin isolating `ρ` in the finite set `Sbi(x; ω) ∩ int(J)`,
`S_{H₀}(x, ρ) = S_{H₀}(y, ρ)` for `y ∈ S_{H₀}(x, ρ)`, and an iteration `y ↦ y'` (`two_sided_of_forall_not_Eright_Eleft`). (3) The translation covariance of
`E_right` (`E_right^{(x)} = θ_x⁻¹ E_right^{(0)}`) holds only almost surely, through the covariance of the canonical
families (`Eright_Eleft_latticeShift`). (4) The measurability of `ω ↦ sup_{q ∈ Qbi_{0,I₀}(ω)} Δ_∞^{+,0}(q; ω)`, needed to take an expectation,
is avoided: the lintegral of a non-measurable function is monotone, and the a.s. finiteness of the
supremum follows from the pointwise bound by the measurable `liminf_j X_{I_j}(0)` (`lintegral_sup_detourInfty_le`). (5) The horizontal
reflection replaces `J` by the reflected chart. The results for `J` apply to it, since every statement here is for an arbitrary
chart with `IsChart`, whose conditions (C1), (C2) are reflection
invariant by A2 (i). `exists_reflected_chart` states the existence of the reflected chart and canonical data (with the transport of
`E_left` to `E_right`) separately from the null statement `measure_Eleft_eq_zero`.

The finiteness of `Sbi(y; ω) ∩ int(J)`
on `Ω_{1,fin}` is `ae_finite_bigeoSlopes_inter_int`. The null statements below do not use the Borel property of `E_right`, `E_left`: the
reflection and the lattice shifts are measurable equivalences, which preserve the measure of every set, and the expectation
step avoids it (remark (4)).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-- **Two-sided infinitude of every realized bigeodesic
slope set on `Λ`.** Under A2 (and the standing contradiction hypothesis contained in `IsChart`), almost surely
`|Sbi(x; ω) ∩ int(J)| < ∞` for all `x ∈ ℤ²`, and simultaneously for every `H₀ ≥ 1`, every `x` with `ω ∈ A_{H₀}(x)` and
every `ρ ∈ Sbi^heavy(x; ω)` the horizontal set `S_{H₀}(x, ρ; ω)` has infinitely many points to the right of `x` and
infinitely many to the left. Uses: `two_sided_of_forall_not_Eright_Eleft`, `ae_notMem_Eright_Eleft`, `finite_vertex_slope_multiplicity` (a.s. finiteness of
`Sbi(x; ω) ∩ int(J)`, the first conjunct). Proof: the first conjunct is the almost-sure finiteness of the vertex slope
multiplicity; the second follows from `two_sided_of_forall_not_Eright_Eleft` on the a.s. event of `ae_notMem_Eright_Eleft`. -/
theorem two_sided_infinite (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) :
    ∀ᵐ ω ∂P, (∀ x : Vertex, (bigeoSlopes ω x ∩ J.int μ).Finite) ∧
      ∀ H₀ : ℕ, 1 ≤ H₀ → ∀ x : Vertex, ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) x →
        ∀ ρ ∈ heavyBigeoSlopes μ J t₀ ω x,
          {y | y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ ω ∧ x.1 < y.1}.Infinite ∧
          {y | y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ ω ∧ y.1 < x.1}.Infinite := by
  exact Wired.F430 P hP hμ hQ hC hJ hc

/-- **The two-sided infinitude follows from the
nullity of the events.** Almost surely: if `ω ∉ E_right^{(x)}(I₀) ∪ E_left^{(x)}(I₀)` for all `H₀ ≥ 1`, all `x` and all
rational bins `I₀ = (α, β)_J`, then for every `H₀ ≥ 1`, `x` with `ω ∈ A_{H₀}(x)` and `ρ ∈ Sbi^heavy(x; ω)` the set
`S_{H₀}(x, ρ; ω)` has infinitely many points on each side of `x`. Uses: `finite_vertex_slope_multiplicity`
(`Sbi(y; ω) ∩ int(J)` finite for all `y`), `ae_bigeodesic_smooth_reduction` (a.s. every `Sbi(y; ω) ⊆ D_sm`),
`accumulation_sets` (`D_sm ∩ int(J) ⊆ D_acc^- ∩ D_acc^+`), `chartR_homeomorph` (`r` injective on `J`). Proof: `ρ ∈ Sbi^heavy(x)
⊆ Sbi(x) ∩ int(J)` is in the finite set `Sbi(x; ω) ∩ int(J)` and in `D_sm`, which is disjoint from `Q` and accumulated
from both sides in `Q ∩ J`; as `r` is injective on `J`, choose `α, β ∈ Q ∩ J` with `r(α) < r(ρ) < r(β)` so close
that `(α, β)_J` contains no other slope of that finite set. Then `ω ∈ A_{H₀}(x)`, `Sbi(x) ∩ I₀ = {ρ}` and
`ρ ∈ Sbi^heavy(x)`, so `ω ∉ E_right^{(x)}(I₀)` forces a point `y¹ ∈ S_{H₀}(x, ρ)` with `y¹₁ > x₁`. Since
`y − y¹ ∈ Λ_{H₀} ⇔ y − x ∈ Λ_{H₀}`, `S_{H₀}(y¹, ρ) = S_{H₀}(x, ρ)`, and `ω ∈ A_{H₀}(y¹)`, `ρ ∈ Sbi^heavy(y¹)`, the same
argument at `y¹` (with a bin isolating `ρ` in `Sbi(y¹)`) gives `y² ∈ S_{H₀}(x, ρ)` with `y²₁ > y¹₁`; iterate for the right
side and use `E_left` for the left side. -/
theorem two_sided_of_forall_not_Eright_Eleft (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ)
    (Er El : Chart → Canon → ℕ → Vertex → Slope → Slope → Set Config)
    (hEr : ∀ J C H₀ x α β, Er J C H₀ x α β = {ω | ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) x ∧
      ∃ ρ₀, bigeoSlopes ω x ∩ J.openBin μ α β = {ρ₀} ∧ ρ₀ ∈ heavyBigeoSlopes μ J t₀ ω x ∧
        ∀ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ₀ ω, ¬ x.1 < y.1})
    (hEl : ∀ J C H₀ x α β, El J C H₀ x α β = {ω | ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) x ∧
      ∃ ρ₀, bigeoSlopes ω x ∩ J.openBin μ α β = {ρ₀} ∧ ρ₀ ∈ heavyBigeoSlopes μ J t₀ ω x ∧
        ∀ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ₀ ω, ¬ y.1 < x.1}) :
    ∀ᵐ ω ∂P, (∀ H₀ : ℕ, 1 ≤ H₀ → ∀ (x : Vertex) (α β : Slope), IsRationalBin μ Q J α β →
        ω ∉ Er J C H₀ x α β ∧ ω ∉ El J C H₀ x α β) →
      ∀ H₀ : ℕ, 1 ≤ H₀ → ∀ x : Vertex, ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) x →
        ∀ ρ ∈ heavyBigeoSlopes μ J t₀ ω x,
          {y | y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ ω ∧ x.1 < y.1}.Infinite ∧
          {y | y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ ω ∧ y.1 < x.1}.Infinite := by
  exact Wired.F431 P hP hμ hQ hC hJ hc Er El hEr hEl

/-- **The events at `x` are the
translates of the events at `0`.** Almost surely, for all `H₀ ≥ 1`, all vertices `x` and all rational bins,
`ω ∈ E_right^{(x)}(I₀) ⇔ θ_x ω ∈ E_right^{(0)}(I₀)` and likewise for `E_left`. Uses: `hC` (`IsCanon`: a.s.
translation covariance `G_r(θ_z ω)(x) = G_r(ω)(x + z) - z` of the canonical families, `PartF.IsCanon`),
`coneHeight_covariant_measurable` (`H_J(z; ω) = H_J(0; θ_z ω)`), the shift covariance of `Qbi`. Proof: for a.e. `ω`
(countably many `x, z`): `coneHeight C J (θ_x ω) u = coneHeight C J ω (u + x)` from the covariance of the four boundary
families; `bigeoSlopes (θ_x ω) 0 = bigeoSlopes ω x` and `Qbi₀` covariance by translating bigeodesics (with their walks,
`passageTime` and `BusemannLinearTo`); an edge `e ∋ x` with `ω_e > t₀` corresponds to `e - x ∋ 0` with
`(θ_x ω)_{e - x} = ω_e`; `horizontalSet … (θ_x ω) 0 ρ = horizontalSet … ω x ρ - x` (the lattice `Λ` is translation
invariant, `A_{H₀}`, `Sbi^heavy` covariant at every lattice point). The right-hand condition `¬ 0 < y'₁` is `¬ x₁ < y₁`
for `y = y' + x`. -/
theorem Eright_Eleft_latticeShift (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ)
    (Er El : Chart → Canon → ℕ → Vertex → Slope → Slope → Set Config)
    (hEr : ∀ J C H₀ x α β, Er J C H₀ x α β = {ω | ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) x ∧
      ∃ ρ₀, bigeoSlopes ω x ∩ J.openBin μ α β = {ρ₀} ∧ ρ₀ ∈ heavyBigeoSlopes μ J t₀ ω x ∧
        ∀ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ₀ ω, ¬ x.1 < y.1})
    (hEl : ∀ J C H₀ x α β, El J C H₀ x α β = {ω | ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) x ∧
      ∃ ρ₀, bigeoSlopes ω x ∩ J.openBin μ α β = {ρ₀} ∧ ρ₀ ∈ heavyBigeoSlopes μ J t₀ ω x ∧
        ∀ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ₀ ω, ¬ y.1 < x.1}) :
    ∀ᵐ ω ∂P, ∀ H₀ : ℕ, 1 ≤ H₀ → ∀ (x : Vertex) (α β : Slope), IsRationalBin μ Q J α β →
      (ω ∈ Er J C H₀ x α β ↔ latticeShift x ω ∈ Er J C H₀ 0 α β) ∧
      (ω ∈ El J C H₀ x α β ↔ latticeShift x ω ∈ El J C H₀ 0 α β) := by
  exact Wired.F432 P hP hμ hQ hC hJ hc Er El hEr hEl

/-- **The telescoping bound applied to the bins.** Under the
standing data, for `H₀ ≥ 1` there are Borel functions `X α β` (`X_I(0)` for the rational bin `I = (α, β)_J`) such that for every
rational bin: `X α β ≥ 0` and `X α β ω = X_I(0)(ω)` (`IsCrossingExcess` for the family `B_I(y) = {ω ∈ A_{H₀}(y) :
Sbi^heavy(y; ω) ∩ I ≠ ∅}`, with the first return `y_I(0)`) for a.e. `ω`, and
`E[X α β] ≤ ℓ(H₀) (r(β) - r(α))` (the telescoping bound). Uses: `telescoping_bound`,
`IsCrossingExcess`, `ae_exists_isFirstReturn` (the first return `y_I(0)` is a.s. finite
on `B_I(0)`), `coneHeight_covariant_measurable` (a.s. covariance of `coneHeight`), `exists_measurableSet_edgeBinEvent` (the bin clause is Borel modulo `Ω₁`),
`AhlbergHoffman.A2.PartD.exists_invariant_measurableSet_of_ae`. Proof: check the premises of `telescoping_bound`: `B_I(y) ⊆ {H_J(y) ≤ H₀, Sbi(y) ∩ I ≠ ∅}`
since `A_{H₀}(y)` bounds `max_{K_1(y)} H_J`; `B_I` is Borel on a full event and `θ_{ℓ e₁}`-covariant (`B_I(y) = θ_y⁻¹ B_I(0)`) only
almost surely, so replace `B_I` by the exactly covariant family obtained by intersecting with the full invariant event
(`PartD.exists_invariant_measurableSet_of_ae`); the `y ∈ Λ` form of `IsBinEventFamily` then holds and the two
families have a.s. the same first returns (countably many `y`). Apply `telescoping_bound` to this family. -/
theorem exists_crossingExcess_family (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ)
    (Bfam : ℝ → Set Slope → Vertex → Set Config)
    (hBfam : ∀ H₀ I y, Bfam H₀ I y = {ω | ω ∈ heavyEventA μ C J t₀ H₀ y ∧
      (heavyBigeoSlopes μ J t₀ ω y ∩ I).Nonempty})
    (H₀ : ℕ) (hH₀ : 1 ≤ H₀) :
    ∃ X : Slope → Slope → Config → ℝ, ∀ α β : Slope, IsRationalBin μ Q J α β →
      Measurable (X α β) ∧
      (∀ᵐ ω ∂P, 0 ≤ X α β ω ∧
        IsCrossingExcess (H₀ : ℝ) C α β (Bfam (H₀ : ℝ) (J.openBin μ α β)) 0 ω (X α β ω)) ∧
      ∫⁻ ω, ENNReal.ofReal (X α β ω) ∂P ≤
        ENNReal.ofReal ((ell (H₀ : ℝ) : ℝ) * (Chart.r β - Chart.r α)) := by
  exact Wired.F434 P hP hμ hQ hC hJ hc Bfam hBfam H₀ hH₀

/-- **The bins `I_j(ω)` shrink to `ρ₀`.** Let `qs` enumerate
`Q ∩ [α₀, β₀]_J` (`qs 0 = α₀`, `qs 1 = β₀`) and call `(α, β)_J` a bin of `Π_j` if `α = q_a`, `β = q_b` with `a, b < j`,
`r(α) < r(β)` and no `q_i`, `i < j`, has `r(α) < r(q_i) < r(β)`. Almost surely, for every slope `ρ₀ ∈ Sbi(ω)` in the open
bin `I₀ = (α₀, β₀)_J` and every `j ≥ 2` there is exactly one bin of `Π_j` containing `ρ₀`, and for any choice of bins
`(α'_j, β'_j)` of `Π_{j+2}` containing `ρ₀` one has `⋂_j (α'_j, β'_j)_J = {ρ₀}`. Uses:
`ae_bigeodesic_smooth_reduction` (`Sbi(ω) ⊆ D_sm`, a.s.), `accumulation_sets` (`D_sm ∩ int(J) ⊆ D_acc^- ∩ D_acc^+`),
`chartR_homeomorph` (`r` strictly increasing on `J`). Proof: `ρ₀ ∈ D_sm` is disjoint from `Q` (`D_bad ⊇ Q`), and `r` is injective on `J`,
so `r(ρ₀) ∉ {r(q_i)}`; the bins of `Π_j` partition `(r(α₀), r(β₀)) ∖ {r(q_i) : i < j}`, so `ρ₀` lies in exactly one. If
`ρ' ≠ ρ₀` lies in every bin, `r(ρ') ≠ r(ρ₀)` by injectivity; say `r(ρ') > r(ρ₀)`; as `ρ₀ ∈ D_acc^+` some `q ∈ Q ∩ J` has
`r(ρ₀) < r(q) < r(ρ')`, `q = q_i` is a cut for `j > i`, so the bin of `ρ₀` ends at `r ≤ r(q) < r(ρ')`; symmetrically for the left. -/
theorem iInter_cutBins_eq_singleton (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {J : Chart} (hJ : IsChart P μ Q J) {α₀ β₀ : Slope} (hI : IsRationalBin μ Q J α₀ β₀)
    (qs : ℕ → Slope) (hqs : Set.range qs = Q ∩ J.closedBin μ α₀ β₀) (hq0 : qs 0 = α₀) (hq1 : qs 1 = β₀) :
    ∀ᵐ ω ∂P, ∀ ρ₀ ∈ bigeoSlopesAll ω, ρ₀ ∈ J.openBin μ α₀ β₀ →
      (∀ j : ℕ, ∃! p : Slope × Slope,
        (∃ a < j + 2, ∃ b < j + 2, qs a = p.1 ∧ qs b = p.2 ∧ Chart.r p.1 < Chart.r p.2 ∧
          ∀ i < j + 2, ¬ (Chart.r p.1 < Chart.r (qs i) ∧ Chart.r (qs i) < Chart.r p.2)) ∧
        ρ₀ ∈ J.openBin μ p.1 p.2) ∧
      ∀ α' β' : ℕ → Slope,
        (∀ j : ℕ, (∃ a < j + 2, ∃ b < j + 2, qs a = α' j ∧ qs b = β' j ∧ Chart.r (α' j) < Chart.r (β' j) ∧
          ∀ i < j + 2, ¬ (Chart.r (α' j) < Chart.r (qs i) ∧ Chart.r (qs i) < Chart.r (β' j))) ∧
          ρ₀ ∈ J.openBin μ (α' j) (β' j)) →
        (⋂ j : ℕ, J.openBin μ (α' j) (β' j)) = {ρ₀} := by
  exact Wired.F435 P hP hμ hQ hJ hI qs hqs hq0 hq1

/-- **The first returns diverge on `E_right`.** Let `qs` be as in `iInter_cutBins_eq_singleton`.
Almost surely, for `ω ∈ E_right^{(0)}(I₀)` with unique slope `ρ₀ ∈ Sbi(0; ω) ∩ I₀` and bins `(α'_j, β'_j)` of `Π_{j+2}`
containing `ρ₀`: every `B_{I_j}(0)` has a first return `y_{I_j}(0)` (a point of `Λ` with `y₁ > 0`), and for every choice of
first returns `y_j`, `(y_j)₁ → +∞`. Uses: `iInter_cutBins_eq_singleton`, `ae_exists_isFirstReturn`, `finite_vertex_slope_multiplicity`
(finiteness of `Sbi^heavy(y) ∩ I₀` for each `y`), `coneHeight_covariant_measurable`, `exists_measurableSet_edgeBinEvent`, `AhlbergHoffman.A2.PartD.exists_invariant_measurableSet_of_ae`.
Proof: Transfer, as in `exists_crossingExcess_family`: apply `ae_exists_isFirstReturn`, `isRightOf_firstReturn_and_eventually_isLeftOf_tails`,
`exists_mem_G_alpha_inter_forwardRay` and `exists_mem_G_neg_beta_inter_backwardRay` to `B' y := E ∩ Bfam (H₀ : ℝ) I y`, where `E` is the measurable,
translation-invariant full event given by `PartD.exists_invariant_measurableSet_of_ae` for `p ω := (∀ z, latticeShift
z ω ∈ Ω₁) ∧` (the covariance clause of `coneHeight_covariant_measurable` at `ω`); `B'` satisfies `IsBinEventFamily` (measurability from `exists_measurableSet_edgeBinEvent`, the
inclusion from `heavyEventA` and `heavyBigeoSlopes ⊆ bigeoSlopes`, exact covariance from the invariance of `E`), and
for `ω ∈ E` membership in `B' y` and in `Bfam … y` agree, so `IsFirstReturn` agrees too (`Bfam` itself is Borel and
covariant only almost surely).
Then: `ω ∈ B_{I_j}(0)` (as `ρ₀ ∈ Sbi^heavy(0) ∩ I_j`), so `y_{I_j}(0)` exists a.s.
(recurrence, countably many bins). Fix `y ∈ Λ ∩ (0, ∞)e₁`: since `y ∉ S_{H₀}(0, ρ₀)` (definition of `E_right`), either
`ω ∉ A_{H₀}(y)` (so `ω ∉ B_I(y)` for every `I`) or `ρ₀ ∉ Sbi^heavy(y)`; the set `Sbi^heavy(y) ∩ I₀` is finite and avoids `ρ₀`,
and the bins decrease with `⋂_j I_j = {ρ₀}` (`iInter_cutBins_eq_singleton`), so `Sbi^heavy(y) ∩ I_j = ∅` for all large `j`, i.e. `ω ∉ B_{I_j}(y)`.
Hence `y_{I_j}(0)₁ > y₁` for large `j`, for each `y`. -/
theorem tendsto_firstReturn_of_Eright (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ)
    (Bfam : ℝ → Set Slope → Vertex → Set Config)
    (hBfam : ∀ H₀ I y, Bfam H₀ I y = {ω | ω ∈ heavyEventA μ C J t₀ H₀ y ∧
      (heavyBigeoSlopes μ J t₀ ω y ∩ I).Nonempty})
    (H₀ : ℕ) (hH₀ : 1 ≤ H₀) {α₀ β₀ : Slope} (hI : IsRationalBin μ Q J α₀ β₀)
    (qs : ℕ → Slope) (hqs : Set.range qs = Q ∩ J.closedBin μ α₀ β₀) (hq0 : qs 0 = α₀) (hq1 : qs 1 = β₀) :
    ∀ᵐ ω ∂P, ∀ ρ₀ : Slope, ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) 0 →
      bigeoSlopes ω 0 ∩ J.openBin μ α₀ β₀ = {ρ₀} → ρ₀ ∈ heavyBigeoSlopes μ J t₀ ω 0 →
      (∀ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) 0 ρ₀ ω, ¬ (0 : ℤ) < y.1) →
      ∀ α' β' : ℕ → Slope,
        (∀ j : ℕ, (∃ a < j + 2, ∃ b < j + 2, qs a = α' j ∧ qs b = β' j ∧ Chart.r (α' j) < Chart.r (β' j) ∧
          ∀ i < j + 2, ¬ (Chart.r (α' j) < Chart.r (qs i) ∧ Chart.r (qs i) < Chart.r (β' j))) ∧
          ρ₀ ∈ J.openBin μ (α' j) (β' j)) →
        (∀ j : ℕ, ∃ y : Vertex,
          IsFirstReturn (H₀ : ℝ) (Bfam (H₀ : ℝ) (J.openBin μ (α' j) (β' j))) 0 ω y) ∧
        ∀ y : ℕ → Vertex,
          (∀ j : ℕ, IsFirstReturn (H₀ : ℝ) (Bfam (H₀ : ℝ) (J.openBin μ (α' j) (β' j))) 0 ω (y j)) →
            Tendsto (fun j => (y j).1) atTop atTop := by
  exact Wired.F436 P hP hμ hQ hC hJ hc Bfam hBfam H₀ hH₀ hI qs hqs hq0 hq1

/-- **The crossing excess dominates the detour cost for all `q`
simultaneously.** Let `H₀ ≥ 1`, `I = (α, β)_J` a rational bin and `m ≥ 1`. Almost surely, if `ω ∈ B_I(0)`, `y = y_I(0)` is
the first return of `B_I` from `0` and `y₁ > ⌈(2 H₀ + 2m) / s_J⌉ + 2`, then for every `q ∈ Qbi_{0,I}(ω)`:
`Δ_{m,0}(q; ω) ≤ B_α(y, 0) + B_{-β}(y, 0) = X_I(0)(ω)`. Uses: `ae_ray_mem_Qplus_of_label_mem_arc`, `ae_ray_mem_Qminus_of_neg_label_mem_arc`
(`G_α(y) ⊆ Q^+(y, H₀)`, `G_{-β}(y) ⊆ Q^-(y, H₀)`), `exists_mem_G_alpha_inter_forwardRay`, `exists_mem_G_neg_beta_inter_backwardRay` (the meeting points
`w^±`), `crossingSum_eq_triExcess_add_bDefect` (`X_I(0) ≥ Δ(y; w⁻, w⁺)`), `PartB`/`SimpleGraph.Walk.bypass`, the nonnegativity of the detour cost,
`coneHeight_covariant_measurable`, `exists_measurableSet_edgeBinEvent`,
`AhlbergHoffman.A2.PartD.exists_invariant_measurableSet_of_ae`. Proof: Transfer, as in `exists_crossingExcess_family`: apply `ae_exists_isFirstReturn`,
`isRightOf_firstReturn_and_eventually_isLeftOf_tails`, `exists_mem_G_alpha_inter_forwardRay` and `exists_mem_G_neg_beta_inter_backwardRay` to `B' y := E ∩ Bfam (H₀ : ℝ) I y`, where `E` is the measurable,
translation-invariant full event given by `PartD.exists_invariant_measurableSet_of_ae` for `p ω := (∀ z, latticeShift
z ω ∈ Ω₁) ∧` (the covariance clause of `coneHeight_covariant_measurable` at `ω`); `B'` satisfies `IsBinEventFamily` (measurability from `exists_measurableSet_edgeBinEvent`, the
inclusion from `heavyEventA` and `heavyBigeoSlopes ⊆ bigeoSlopes`, exact covariance from the invariance of `E`), and
for `ω ∈ E` membership in `B' y` and in `Bfam … y` agree, so `IsFirstReturn` agrees too (`Bfam` itself is Borel and
covariant only almost surely).
Then: for a vertex
`w` of `K_m(0)` (`|w_i| ≤ m`), `w ∈ Q^+(y, H₀)` would need `w₂ ≥ s_J (y₁ - m) - H₀`, but
`s_J (y₁ - m) - H₀ > H₀ + 2m + 2 s_J - s_J m > m ≥ w₂` (`s_J = 1/3`); symmetrically for `Q^-`; so
`Q^±(y, H₀) ∩ K_m(0) = ∅`. The points `w^+ ∈ G_α(y) ∩ q⁺`, `w^- ∈ G_{-β}(y) ∩ q^-` lie in `Q^±(y, H₀)`, hence outside `K_m(0)`,
so `w^+ = q_s` with `s ≥ m` (`‖q_s‖_∞ ≤ s`) and `w^- = q_{-r}`. The loop erasure `π` (`Walk.bypass`) of
`(G_{-β}(y)[y, w^-])⁻¹ ∪ G_α(y)[y, w^+]` is a simple path `w⁻ → w⁺` with vertices in `Q^-(y, H₀) ∪ Q^+(y, H₀)`, avoiding
`K_m(0) ⊇ E(q⁺[0, m])`, with `T(π) ≤ T(y, w⁻) + T(y, w⁺)` (weights `≥ 0`). As `T(q[-r, s]) = T(w⁻, w⁺)`,
`Δ_{m,0}(q; ω) ≤ T(π) - T(q[-r, s]) ≤ Δ(y; w⁻, w⁺) ≤ X_I(0)`. -/
theorem detourCost_le_crossingSum (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ)
    (Bfam : ℝ → Set Slope → Vertex → Set Config)
    (hBfam : ∀ H₀ I y, Bfam H₀ I y = {ω | ω ∈ heavyEventA μ C J t₀ H₀ y ∧
      (heavyBigeoSlopes μ J t₀ ω y ∩ I).Nonempty})
    (H₀ : ℕ) (hH₀ : 1 ≤ H₀) {α β : Slope} (hI : IsRationalBin μ Q J α β) (m : ℕ) (hm : 0 < m) :
    ∀ᵐ ω ∂P, ∀ y : Vertex, ω ∈ Bfam (H₀ : ℝ) (J.openBin μ α β) 0 →
      IsFirstReturn (H₀ : ℝ) (Bfam (H₀ : ℝ) (J.openBin μ α β)) 0 ω y →
      (⌈(2 * (H₀ : ℝ) + 2 * m) / sJ⌉ + 2 < y.1) →
      ∀ (q : ℤ → Vertex) (hq : q ∈ Qbi₀ ω 0 (J.openBin μ α β)),
        detourCost ω q (Qbi.isBigeodesic hq) 0 m hm ≤ ((crossingSum C α β ω 0 y : ℝ) : EReal) := by
  exact Wired.F437 P hP hμ hQ hC hJ hc Bfam hBfam H₀ hH₀ hI m hm

/-- **The expectation bound by Fatou.** Let `H₀ ≥ 1`,
`I₀ = (α₀, β₀)_J`, `qs` as in `iInter_cutBins_eq_singleton`, and `X` the crossing excess family (the specification of `exists_crossingExcess_family`, as hypothesis `hX`). Then, with
`E_right = E_right^{(0)}(I₀)`: (a) `E[1_{E_right} sup_{q ∈ Qbi_{0,I₀}(ω)} Δ_∞^{+,0}(q; ω)] ≤ ℓ(H₀)(r(β₀) - r(α₀))` (as a lintegral
of the `[0, ∞]`-valued supremum, `⊥ ↦ 0`), and (b) almost surely on `E_right` the supremum is `< ∞`. Uses: `exists_crossingExcess_family`,
`iInter_cutBins_eq_singleton`, `tendsto_firstReturn_of_Eright`, `detourCost_le_crossingSum`, `MeasureTheory.lintegral_liminf_le` (Fatou). Proof: on `E_right`, with the bins `I_j(ω)` of
`Π_{j+2}` containing `ρ₀` (`iInter_cutBins_eq_singleton`) and first returns `y_j` (`tendsto_firstReturn_of_Eright`, `(y_j)₁ → ∞`): `Qbi_{0,I₀}(ω) ⊆ Qbi_{0,I_j}(ω)` (the
unique slope `ρ₀` of `Sbi(0) ∩ I₀` lies in `I_j`); for fixed `m`, `detourCost_le_crossingSum` gives
`Δ_{m,0}(q; ω) ≤ X_{I_j}(0)` for all `q` simultaneously and all large `j`; taking the supremum over `q`, the liminf in `j` and the supremum over `m` (the detour costs increase to `Δ_∞^{+,0}` as `m → ∞`):
`sup_q Δ_∞^{+,0}(q; ω) ≤ liminf_j X_{I_j(ω)}(0)`. Pointwise `1_{E_right} X_{I_j(ω)}(0) ≤ ∑_{I ∈ Π_{j+2}} X_I(0)` (`X_I ≥ 0`, one
bin contains `ρ₀`). The right side is a measurable function (finite sum of Borel `X α β`), so by monotonicity of the lintegral
(no measurability of the left side is needed) and Fatou, `∫⁻ 1_{E_right} sup_q Δ_∞ ≤ ∫⁻ liminf_j ∑_I X_I ≤ liminf_j ∑_I E[X_I] ≤
ℓ(H₀) ∑_I (r(β_I) - r(α_I)) = ℓ(H₀)(r(β₀) - r(α₀))` (bins of `Π_{j+2}` tile `I₀` in the `r`-coordinate). (b): the
measurable bound `liminf_j ∑_I X_I` has finite integral, so is finite a.e. -/
theorem lintegral_sup_detourInfty_le (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ)
    (Er El : Chart → Canon → ℕ → Vertex → Slope → Slope → Set Config)
    (hEr : ∀ J C H₀ x α β, Er J C H₀ x α β = {ω | ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) x ∧
      ∃ ρ₀, bigeoSlopes ω x ∩ J.openBin μ α β = {ρ₀} ∧ ρ₀ ∈ heavyBigeoSlopes μ J t₀ ω x ∧
        ∀ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ₀ ω, ¬ x.1 < y.1})
    (Bfam : ℝ → Set Slope → Vertex → Set Config)
    (hBfam : ∀ H₀ I y, Bfam H₀ I y = {ω | ω ∈ heavyEventA μ C J t₀ H₀ y ∧
      (heavyBigeoSlopes μ J t₀ ω y ∩ I).Nonempty})
    (H₀ : ℕ) (hH₀ : 1 ≤ H₀) {α₀ β₀ : Slope} (hI : IsRationalBin μ Q J α₀ β₀)
    (qs : ℕ → Slope) (hqs : Set.range qs = Q ∩ J.closedBin μ α₀ β₀) (hq0 : qs 0 = α₀) (hq1 : qs 1 = β₀)
    (X : Slope → Slope → Config → ℝ)
    (hX : ∀ α β : Slope, IsRationalBin μ Q J α β →
      Measurable (X α β) ∧
      (∀ᵐ ω ∂P, 0 ≤ X α β ω ∧
        IsCrossingExcess (H₀ : ℝ) C α β (Bfam (H₀ : ℝ) (J.openBin μ α β)) 0 ω (X α β ω)) ∧
      ∫⁻ ω, ENNReal.ofReal (X α β ω) ∂P ≤
        ENNReal.ofReal ((ell (H₀ : ℝ) : ℝ) * (Chart.r β - Chart.r α))) :
    (∫⁻ ω, (Er J C H₀ 0 α₀ β₀).indicator
        (fun ω => (⨆ (q : ℤ → Vertex) (hq : q ∈ Qbi₀ ω 0 (J.openBin μ α₀ β₀)),
          detourInfty ω q (Qbi.isBigeodesic hq) 0 : EReal).toENNReal) ω ∂P) ≤
      ENNReal.ofReal ((ell (H₀ : ℝ) : ℝ) * (Chart.r β₀ - Chart.r α₀)) ∧
    ∀ᵐ ω ∂P, ω ∈ Er J C H₀ 0 α₀ β₀ →
      (⨆ (q : ℤ → Vertex) (hq : q ∈ Qbi₀ ω 0 (J.openBin μ α₀ β₀)),
        detourInfty ω q (Qbi.isBigeodesic hq) 0 : EReal) < ⊤ := by
  exact Wired.F438 P hP hμ hQ hC hJ hc Er El hEr Bfam hBfam H₀ hH₀ hI qs hqs hq0 hq1 X hX

/-- **`P(E_right(I₀)) = 0`.** Under the standing data, for `H₀ ≥ 1` and a
rational bin `I₀ = (α₀, β₀)_J`, `P(E_right^{(0)}(I₀)) = 0`. Uses: `lintegral_sup_detourInfty_le` (b), `measure_detourMax_mem_Ico_eq_zero` (at `x = 0`,
`k₀ = 0`, `P_* = (0)`, i.e. `Pstar = []`). Proof: for a.e. `ω ∈ E_right`, `Sbi(0) ∩ I₀ = {ρ₀}` gives `q ∈ Qbi₀ ω 0 {ρ₀} ⊆
Qbi₀ ω 0 I₀` (`mem_bigeoSlopes_iff_Qbi_nonempty`), so the supremum of `lintegral_sup_detourInfty_le` (b) is a supremum of nonnegative values
over a nonempty set, finite; hence `D_max^{+,0}(0; I₀, (0); ω) ∈ [0, ∞)` and `E_right ⊆ {D_max ∈ [0, ∞)} ∪ N` with `N` null;
`P{D_max ∈ [0, ∞)} = 0` by `measure_detourMax_mem_Ico_eq_zero` (`detourMax ω 0 I₀ []`). -/
theorem measure_Eright_eq_zero (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ)
    (Er El : Chart → Canon → ℕ → Vertex → Slope → Slope → Set Config)
    (hEr : ∀ J C H₀ x α β, Er J C H₀ x α β = {ω | ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) x ∧
      ∃ ρ₀, bigeoSlopes ω x ∩ J.openBin μ α β = {ρ₀} ∧ ρ₀ ∈ heavyBigeoSlopes μ J t₀ ω x ∧
        ∀ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ₀ ω, ¬ x.1 < y.1})
    (H₀ : ℕ) (hH₀ : 1 ≤ H₀) {α₀ β₀ : Slope} (hI : IsRationalBin μ Q J α₀ β₀) :
    P (Er J C H₀ 0 α₀ β₀) = 0 := by
  exact Wired.F439 P hP hμ hQ hC hJ hc Er El hEr H₀ hH₀ hI

/-- **The horizontal reflection transports passage times, rays, bigeodesics and
Busemann linearity.** Let `H = σ ∘ Rot²` be the horizontal reflection `(u₁, u₂) ↦ (-u₁, u₂)` (`Hv` on vertices, `Hr` on rays,
`Hc` on configurations, `Hs ρ = ρ ∘ H` on slopes, given by their defining equations; `(Hc ω)_e = ω_{H e}`).
For every configuration `ω`: `T_{Hc ω}(Hx, Hy) = T_ω(x, y)`; `Hr g` is a geodesic ray of `Hc ω` from `Hx` iff `g` is one of `ω`
from `x`; `H ∘ q` is a bigeodesic of `Hc ω` iff `q` is one of `ω`; `B' = B ∘ (H × H)` is the Busemann function of `Hr g` in
`Hc ω` iff `B` is that of `g` in `ω`; and `Hr g` is Busemann-linear to `Hs ρ` in `Hc ω` iff `g` is Busemann-linear to `ρ` in
`ω`. Deterministic: no probability, no property of `ω` (this is the identity that makes the reflection
exact for every `ω`, not only almost surely). Uses: only the defining equations and `reflectConfig`,
`rotateConfig`, `gridRot`, `gridRefl` of `LatticeSymmetry.lean`. Proof: `Hc ω = reflectConfig (rotateConfig (rotateConfig ω))` is
`ω` composed with the grid automorphism `gridRot ∘ gridRot ∘ gridRefl` (`x ↦ Hv x`, an involution), so walks of `Hc ω` from `Hx`
to `Hy` correspond bijectively to walks of `ω` from `x` to `y` (map every vertex by `Hv`) with the same cost; the infimum
`passageTime` agrees, geodesic walks and rays correspond, and a bigeodesic is a path all of whose forward shifts are rays.
Busemann functions are the limits of `T(x, g_k) - T(y, g_k)`, so `IsBusemann (Hc ω) (Hr g) (B ∘ (Hv × Hv)) ↔ IsBusemann ω g B`;
`BusemannLinearTo` transports because `Hs ρ (toPlane y) = ρ (toPlane (Hv y))`, `‖toPlane (Hv y)‖ = ‖toPlane y‖`, and `Hv` is a
bijection of `ℤ²` (so it preserves the cofinite filter). -/
theorem reflect_isBigeodesic_busemannLinearTo_iff
    (Hv : Vertex → Vertex) (hHv : ∀ x, Hv x = (-x.1, x.2))
    (Hr : Ray → Ray) (hHr : ∀ g n, Hr g n = Hv (g n))
    (Hc : Config → Config)
    (hHc : ∀ ω, Hc ω = AhlbergHoffman.A2.reflectConfig
      (AhlbergHoffman.A2.rotateConfig (AhlbergHoffman.A2.rotateConfig ω)))
    (Hs : Slope → Slope)
    (hHs : ∀ ρ u, Hs ρ u = ρ (AhlbergHoffman.A2.planeRefl (AhlbergHoffman.A2.planeRot
      (AhlbergHoffman.A2.planeRot u)))) (ω : Config) :
    (∀ x y : Vertex, passageTime (Hc ω) (Hv x) (Hv y) = passageTime ω x y) ∧
      (∀ (g : Ray) (x : Vertex), Hr g ∈ rays (Hc ω) (Hv x) ↔ g ∈ rays ω x) ∧
      (∀ q : ℤ → Vertex, IsBigeodesic (Hc ω) (fun n => Hv (q n)) ↔ IsBigeodesic ω q) ∧
      (∀ (g : Ray) (B : Vertex → Vertex → ℝ),
        IsBusemann (Hc ω) (Hr g) (fun x y => B (Hv x) (Hv y)) ↔ IsBusemann ω g B) ∧
      ∀ (g : Ray) (ρ : Slope), BusemannLinearTo (Hc ω) (Hr g) (Hs ρ) ↔ BusemannLinearTo ω g ρ := by
  exact Wired.F458 Hv hHv Hr hHr Hc hHc Hs hHs ω

/-- **The reflection of slopes, arcs and bins.** Under A2 (i), with `Hs ρ = ρ ∘ H`
(`H = (u₁, u₂) ↦ (-u₁, u₂)`) and the reflected chart `J' = (ρ_ℓ', ρ_r')`, `ρ_ℓ' = Hs ρ_r`, `ρ_r' = Hs ρ_ℓ` (given by its defining
equations): `Hs` is an involution commuting with `ρ ↦ -ρ`; `r(Hs ρ) = -r(ρ)`; `Hs` preserves supporting functionals of `μ`, the
slope net `Q` and the slope set `D`; it reverses the counterclockwise order, `SlopeCCW (Hs a) (Hs b) (Hs c) ↔ SlopeCCW c b a`; and it
carries the arc, the interior and the open bins of `J'` onto those of `J`: `ρ ∈ J'.arc ↔ Hs ρ ∈ J.arc`, `ρ ∈ J'.int ↔ Hs ρ ∈ J.int`,
`ρ ∈ (Hs β, Hs α)_{J'} ↔ Hs ρ ∈ (α, β)_J` (the bin `I₀' = (α', β')_{J'}` with `α' = Hs β`, `β' = Hs α` is the image of `I₀`).
Uses: `hμ` and `hP.symmetric` (`AhlbergHoffman.A2.isShapeNorm_symmetric`: `μ ∘ Rot = μ`, `μ ∘ σ = μ`),
`hQ` (`IsSlopeNet`: closed under `q ↦ q ∘ Rot` and `q ↦ q ∘ σ`), `AhlbergHoffman.A2.PartA.exists_mem_slopeSet_planeRot`,
`exists_mem_slopeSet_planeRefl` (`D` is closed under `ρ ↦ ρ ∘ Rot`, `ρ ∘ σ`). Proof: `Hs ρ = ρ ∘ σ ∘ Rot ∘ Rot`, so `Hs ρ (u) = ρ(-u₁, u₂)`:
`Hs (Hs ρ) = ρ` and `Hs (-ρ) = -Hs ρ` are pointwise, and `r(Hs ρ) = Hs ρ (e₁) = ρ(-e₁) = -r(ρ)`. `Hs` preserves `IsSupporting μ` since
`μ ∘ H = μ` (the defining property of a supporting functional is tested against `μ ≤ 1`); the net `Q` and `D` are closed under the three
elementary compositions. The point `(Hs ρ (e₁), Hs ρ (e₂)) = (-ρ(e₁), ρ(e₂))` of `Hs ρ` is the reflection of that of `ρ` across the
`e₂`-axis, which reverses strict counterclockwise cyclic order of three nonzero points (`ArgCCW`). The three correspondences follow by
rewriting with the involution, `Hs J.ρ_r = J'.ρ_ℓ`, `Hs J.ρ_ℓ = J'.ρ_r`, the order reversal and `r(Hs ρ) = -r(ρ)`. -/
theorem reflect_slope_correspondence (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {J : Chart}
    (Hs : Slope → Slope)
    (hHs : ∀ ρ u, Hs ρ u = ρ (AhlbergHoffman.A2.planeRefl (AhlbergHoffman.A2.planeRot
      (AhlbergHoffman.A2.planeRot u))))
    (J' : Chart) (hJ'l : J'.ρl = Hs J.ρr) (hJ'r : J'.ρr = Hs J.ρl) :
    (∀ ρ, Hs (Hs ρ) = ρ) ∧ (∀ ρ, Hs (-ρ) = -Hs ρ) ∧ (∀ ρ, Chart.r (Hs ρ) = -Chart.r ρ) ∧
      (∀ ρ, IsSupporting μ (Hs ρ) ↔ IsSupporting μ ρ) ∧
      (∀ a b c, SlopeCCW (Hs a) (Hs b) (Hs c) ↔ SlopeCCW c b a) ∧
      (∀ q ∈ Q, Hs q ∈ Q) ∧ (∀ ρ ∈ slopeSet P, Hs ρ ∈ slopeSet P) ∧
      (∀ ρ, ρ ∈ J'.arc μ ↔ Hs ρ ∈ J.arc μ) ∧ (∀ ρ, ρ ∈ J'.int μ ↔ Hs ρ ∈ J.int μ) ∧
      ∀ α β ρ, ρ ∈ J'.openBin μ (Hs β) (Hs α) ↔ Hs ρ ∈ J.openBin μ α β := by
  exact Wired.F459 P hP hμ hQ Hs hHs J' hJ'l hJ'r

/-- **The reflected chart and the reflected rational bin.** Under A2 (i), let
`J' = (ρ_ℓ', ρ_r')` with `ρ_ℓ' = ρ_r ∘ H`, `ρ_r' = ρ_ℓ ∘ H` (`Hs ρ = ρ ∘ H`, `H` the reflection `(u₁, u₂) ↦ (-u₁, u₂)`, given by the
defining equations) and let `I₀ = (α, β)_J` be a rational bin. Then `IsChart P μ Q J'` (endpoints in `Q`, distinct, supporting; (C1);
(C2)) and `I₀' = (α', β')_{J'}` with `α' = β ∘ H`, `β' = α ∘ H` is a rational bin of `J'`. Uses: `reflect_slope_correspondence`,
`reflect_isBigeodesic_busemannLinearTo_iff`, `hP.symmetric`
(A2 (i)), `hJ`, `hI`, `hμ`, `hQ`. Proof: `ρ_ℓ', ρ_r' ∈ Q` (`Q` closed under `Hs`, `reflect_slope_correspondence`) and distinct (`Hs` is injective),
supporting by `reflect_slope_correspondence`. (C1): if the contact directions of `J` lie in the angular arc of width `w < 20°` centred at `c`, those of `J'` lie
in the arc of width `w` centred at `(-c₁, c₂)` (`contactArc μ (Hs ρ) = H (contactArc μ ρ)` since `μ ∘ H = μ`, `H` an isometry), and the cone
`{d₂ > 2 s_J |d₁|}` is invariant under `d₁ ↦ -d₁`; the arc `J'` is the image of `J` (`reflect_slope_correspondence`). (C2): `P(Sbi(ω) ∩ int(J') ≠ ∅) = 1`: on the
event `{Hc ω ∈ (C2)-event of J}`, of probability `1` because `Hc` preserves `P` (`hP.symmetric`: `Hc = reflectConfig ∘ rotateConfig ∘ rotateConfig`),
some bigeodesic slope `ρ ∈ Sbi(Hc ω; x) ∩ int(J)` gives `Hs ρ ∈ Sbi(ω; Hx) ∩ int(J')` by `reflect_isBigeodesic_busemannLinearTo_iff` (`bigeoSlopes`) and
`reflect_slope_correspondence` (`int(J')`). The bin: `Hs β, Hs α ∈ Q`,
in `J'.arc` (`reflect_slope_correspondence`), and `r(Hs β) = -r(β) < -r(α) = r(Hs α)`. -/
theorem isChart_reflected (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {J : Chart} (hJ : IsChart P μ Q J)
    (Hs : Slope → Slope)
    (hHs : ∀ ρ u, Hs ρ u = ρ (AhlbergHoffman.A2.planeRefl (AhlbergHoffman.A2.planeRot
      (AhlbergHoffman.A2.planeRot u))))
    (J' : Chart) (hJ'l : J'.ρl = Hs J.ρr) (hJ'r : J'.ρr = Hs J.ρl)
    {α β : Slope} (hI : IsRationalBin μ Q J α β) :
    IsChart P μ Q J' ∧ IsRationalBin μ Q J' (Hs β) (Hs α) := by
  exact Wired.F460 P hP hμ hQ hJ Hs hHs J' hJ'l hJ'r hI

/-- **The reflected canonical families are canonical families.** Let `C` be canonical
data (`IsCanon P C`) and `C'` the reflected data, `C'.G r ω x = H (C.G (r ∘ H) (Hc ω) (Hx))` (`Hr`, `Hv`, `Hc`, `Hs` as in
`reflect_isBigeodesic_busemannLinearTo_iff`, given
by their defining equations). Then for every `r ∈ D`, `C'.G r` is a canonical family of slope `r` in the sense of `IsCanonicalFamily`:
measurable, almost surely a family of geodesic rays `G'(ω, x) ∈ rays ω x`, almost surely covariant `G'(θ_z ω, x) = G'(ω, x + z) - z`, almost surely
coalescing, and almost surely `G'(ω, 0)` is Busemann-linear to `r`. Uses: `reflect_isBigeodesic_busemannLinearTo_iff`, `reflect_slope_correspondence` (`D` is closed
under `Hs`), `hC`, `hP.symmetric`
(`Hc` preserves `P`), `AhlbergHoffman.A2.PartA.exists_mem_slopeSet_planeRot`, `exists_mem_slopeSet_planeRefl`. Proof: `Hs r ∈ D` (`reflect_slope_correspondence`), so `C.G (Hs r)`
satisfies the clauses of `IsCanonicalFamily P (C.G (Hs r)) (Hs r)`. Measurability: `ω ↦ C'.G r ω x k = Hv (C.G (Hs r) (Hc ω) (Hv x) k)` is a composition
of measurable maps (`Hc` is measurable, being measure preserving). Each almost sure clause holds on the set where the corresponding clause of `C` holds at `Hc ω`, whose
complement is `P`-null because `Hc` preserves `P`: rays by `reflect_isBigeodesic_busemannLinearTo_iff` (`Hr g ∈ rays ω x ↔ g ∈ rays (Hc ω) (Hv x)`, with `Hc (Hc ω) = ω`); coalescence is preserved by
the injection `Hr` (the shifts are those of `g`); covariance from `Hc (θ_z ω) = θ_{Hz} (Hc ω)` (`(θ_z ω)_e = ω_{e+z}`, `H(e + Hz) = H e + z`) and
`H(v - Hz) = Hv - z`; Busemann linearity by the last clause of `reflect_isBigeodesic_busemannLinearTo_iff` applied at `Hc ω` (`Hs (Hs r) = r`). -/
theorem isCanonicalFamily_reflected (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {C : Canon} (hC : IsCanon P C)
    (Hv : Vertex → Vertex) (hHv : ∀ x, Hv x = (-x.1, x.2))
    (Hr : Ray → Ray) (hHr : ∀ g n, Hr g n = Hv (g n))
    (Hc : Config → Config)
    (hHc : ∀ ω, Hc ω = AhlbergHoffman.A2.reflectConfig
      (AhlbergHoffman.A2.rotateConfig (AhlbergHoffman.A2.rotateConfig ω)))
    (Hs : Slope → Slope)
    (hHs : ∀ ρ u, Hs ρ u = ρ (AhlbergHoffman.A2.planeRefl (AhlbergHoffman.A2.planeRot
      (AhlbergHoffman.A2.planeRot u))))
    (C' : Canon) (hC'G : ∀ r ω x, C'.G r ω x = Hr (C.G (Hs r) (Hc ω) (Hv x))) :
    ∀ r ∈ slopeSet P, IsCanonicalFamily P (C'.G r) r := by
  exact Wired.F461 P hP hC Hv hHv Hr hHr Hc hHc Hs hHs C' hC'G

/-- **The cocycles of the reflected canonical data.** With `C'` as in `isCanonicalFamily_reflected` and
`C'.B r ω x y = C.B (r ∘ H) (Hc ω) (Hx) (Hy)`: for every `r ∈ D`, almost surely `C'.B r ω` is the Busemann function of `C'.G r ω x` at every
root `x`. Together with `isCanonicalFamily_reflected` this is `IsCanon P C'`. Uses: `reflect_isBigeodesic_busemannLinearTo_iff`, `reflect_slope_correspondence`
(`Hs r ∈ D`), `hC`, `hP.symmetric` (`Hc` preserves `P`).
Proof: `hC` at `Hs r ∈ D` gives, for `P`-almost every `ω'`, `IsBusemann ω' (C.G (Hs r) ω' x') (C.B (Hs r) ω')` for all `x'`; the set of `ω` with
`Hc ω` in this event has full measure (`Hc` preserves `P`); for such `ω` and `x' = Hv x`, the Busemann clause of `reflect_isBigeodesic_busemannLinearTo_iff` (applied at `Hc ω`, with
`Hc (Hc ω) = ω`) transports it to `IsBusemann ω (Hr (C.G (Hs r) (Hc ω) (Hv x))) (fun x y => C.B (Hs r) (Hc ω) (Hv x) (Hv y))`, which is the claim
for `C'` by its defining equations. -/
theorem ae_isBusemann_reflected (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {C : Canon} (hC : IsCanon P C)
    (Hv : Vertex → Vertex) (hHv : ∀ x, Hv x = (-x.1, x.2))
    (Hr : Ray → Ray) (hHr : ∀ g n, Hr g n = Hv (g n))
    (Hc : Config → Config)
    (hHc : ∀ ω, Hc ω = AhlbergHoffman.A2.reflectConfig
      (AhlbergHoffman.A2.rotateConfig (AhlbergHoffman.A2.rotateConfig ω)))
    (Hs : Slope → Slope)
    (hHs : ∀ ρ u, Hs ρ u = ρ (AhlbergHoffman.A2.planeRefl (AhlbergHoffman.A2.planeRot
      (AhlbergHoffman.A2.planeRot u))))
    (C' : Canon) (hC'G : ∀ r ω x, C'.G r ω x = Hr (C.G (Hs r) (Hc ω) (Hv x)))
    (hC'B : ∀ r ω x y, C'.B r ω x y = C.B (Hs r) (Hc ω) (Hv x) (Hv y)) :
    ∀ r ∈ slopeSet P, ∀ᵐ ω ∂P, ∀ x : Vertex, IsBusemann ω (C'.G r ω x) (C'.B r ω) := by
  exact Wired.F462 P hP hC Hv hHv Hr hHr Hc hHc Hs hHs C' hC'G hC'B

/-- **The reflection of the heavy objects.** Let `C'` be the reflected canonical data
(`C'.G r ω x = H (C.G (r ∘ H) (Hc ω) (Hx))`) and `J' = (Hs ρ_r, Hs ρ_ℓ)` the reflected chart (defining equations; `Hv`, `Hr`, `Hc`,
`Hs` as in `reflect_isBigeodesic_busemannLinearTo_iff`). For every `ω` and every vertex `x`: `H_{J'}(u; ω) = H_J(Hu; Hc ω)` for the cone height of `C'`; `ρ ∈ Sbi^heavy_{J'}(x; ω) ↔ Hs ρ ∈ Sbi^heavy_J(Hx; Hc ω)`;
`ω ∈ A'_{H₀}(x) ↔ Hc ω ∈ A_{H₀}(Hx)`; and `y ∈ S'_{H₀}(x, ρ; ω) ↔ Hy ∈ S_{H₀}(Hx, Hs ρ; Hc ω)`, for every `H₀ ∈ ℝ` (the identity
`H_{J'}(Hz; Hω) = H_J(z; ω)` and the transports under the reflection, exact for every `ω`). Uses: `reflect_isBigeodesic_busemannLinearTo_iff`,
`reflect_slope_correspondence` (the correspondences
of `Hs`, `J'.int`), `hμ` and `hP.symmetric` (`μ ∘ H = μ`). Proof: `H_{J'}(u; ω)` is the maximum of two suprema over the vertices of the rays `C'.G ρ_ℓ' ω u`, `C'.G ρ_r' ω u`
and `C'.G (-ρ_ℓ') ω u`, `C'.G (-ρ_r') ω u`; by the defining equations and `Hs (Hs ρ) = ρ`, `Hs (-ρ) = -Hs ρ`, `ρ_ℓ' = Hs ρ_r`, these are the rays `H ∘ C.G ρ_r (Hc ω) (Hu)`, `H ∘ C.G ρ_ℓ (Hc ω) (Hu)` and
`H ∘ C.G (-ρ_r) (Hc ω) (Hu)`, `H ∘ C.G (-ρ_ℓ) (Hc ω) (Hu)`, and the summand `s_J |w₁ - u₁| ∓ (w₂ - u₂)` is invariant under `(w, u) ↦ (Hw, Hu)` (only `|w₁ - u₁|` and the second
coordinates enter), so the two suprema are those of `H_J(Hu; Hc ω)` (the union of the two ranges is symmetric). For the heavy slopes: `x ∈ e`, `ω_e = (Hc ω)_{H e}`
(`He` the image edge), `q ∈ Qbi_{x, int(J')}(ω)` iff `H ∘ q ∈ Qbi_{Hx, int(J)}(Hc ω)` (`reflect_isBigeodesic_busemannLinearTo_iff`: injectivity, bigeodesics, `Busemann`-linearity to `Hs ρ`;
`reflect_slope_correspondence`: `int(J')`), and `UsesEdge` transports. `K_1(x)` is carried
onto `K_1(Hx)` (`H` is an isometry for `‖·‖_∞`), and `Λ_{H₀} = ℓ(H₀) ℤ e₁` is invariant under `H` (`H(ℓ k, 0) = (ℓ (-k), 0)`), which gives the last two clauses. -/
theorem reflected_heavy_objects_iff (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {C : Canon} {J : Chart} {t₀ δ₀ γ : ℝ}
    (hc : IsA2Constants P t₀ δ₀ γ)
    (Hv : Vertex → Vertex) (hHv : ∀ x, Hv x = (-x.1, x.2))
    (Hr : Ray → Ray) (hHr : ∀ g n, Hr g n = Hv (g n))
    (Hc : Config → Config)
    (hHc : ∀ ω, Hc ω = AhlbergHoffman.A2.reflectConfig
      (AhlbergHoffman.A2.rotateConfig (AhlbergHoffman.A2.rotateConfig ω)))
    (Hs : Slope → Slope)
    (hHs : ∀ ρ u, Hs ρ u = ρ (AhlbergHoffman.A2.planeRefl (AhlbergHoffman.A2.planeRot
      (AhlbergHoffman.A2.planeRot u))))
    (C' : Canon) (hC'G : ∀ r ω x, C'.G r ω x = Hr (C.G (Hs r) (Hc ω) (Hv x)))
    (J' : Chart) (hJ'l : J'.ρl = Hs J.ρr) (hJ'r : J'.ρr = Hs J.ρl) (ω : Config) (x : Vertex) :
    (∀ u : Vertex, coneHeight C' J' ω u = coneHeight C J (Hc ω) (Hv u)) ∧
      (∀ ρ : Slope, ρ ∈ heavyBigeoSlopes μ J' t₀ ω x ↔ Hs ρ ∈ heavyBigeoSlopes μ J t₀ (Hc ω) (Hv x)) ∧
      (∀ H₀ : ℝ, ω ∈ heavyEventA μ C' J' t₀ H₀ x ↔ Hc ω ∈ heavyEventA μ C J t₀ H₀ (Hv x)) ∧
      ∀ (H₀ : ℝ) (ρ : Slope) (y : Vertex), y ∈ horizontalSet μ C' J' t₀ H₀ x ρ ω ↔
        Hv y ∈ horizontalSet μ C J t₀ H₀ (Hv x) (Hs ρ) (Hc ω) := by
  exact Wired.F463 P hP hμ hc Hv hHv Hr hHr Hc hHc Hs hHs C' hC'G J' hJ'l hJ'r ω x

/-- **The event identity for the explicit reflected data.** With `J'`, `C'` as in `reflected_heavy_objects_iff` and the
reflected bin `(α', β') = (Hs β, Hs α)`, for every `H₀`: `E_right^{J',C'}(I₀') = Hc⁻¹(E_left^{J,C}(I₀))` as sets (`Er`, `El` are the events `E_right`, `E_left` given by
their defining equations `hEr`, `hEl` for all charts, canonical data, parameters, vertices and bins), so the reflection `ω ↦ Hc ω`, a bijection of `Config`,
carries the first event onto the second exactly (no null set has to be removed for the explicit data). Uses: `reflect_isBigeodesic_busemannLinearTo_iff`,
`reflect_slope_correspondence`, `reflected_heavy_objects_iff`, `hμ`
and `hP.symmetric`. Proof: unfold `hEr`, `hEl`; by `reflected_heavy_objects_iff` at `x = 0` (`Hv 0 = 0`) `ω ∈ A'_{H₀}(0) ↔ Hc ω ∈ A_{H₀}(0)`, and `ρ₀' ∈ Sbi^heavy_{J'}(0; ω) ↔ Hs ρ₀' ∈
Sbi^heavy_J(0; Hc ω)`; `Sbi(0; ω) ∩ (Hs β, Hs α)_{J'} = {ρ₀'}` iff `Sbi(0; Hc ω) ∩ (α, β)_J = {Hs ρ₀'}` (the `bigeoSlopes` equivalence `ρ ∈ Sbi(Hc ω; x) ↔ Hs ρ ∈
Sbi(ω; Hx)`, from the bigeodesic clauses of `reflect_isBigeodesic_busemannLinearTo_iff`, and the bin clause of `reflect_slope_correspondence`, with `Hs` a bijection); and
`y ∈ S'_{H₀}(0, ρ₀'; ω) ↔ Hy ∈ S_{H₀}(0, Hs ρ₀'; Hc ω)` with `(Hy)₁ = -y₁`,
so `∀ y ∈ S', ¬ 0 < y₁` is `∀ y' ∈ S, ¬ y'₁ < 0`. The two sides of the equality therefore have the same defining condition at `ω` and at `Hc ω`. -/
theorem Er_reflected_eq_preimage_El (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {C : Canon} {J : Chart} {t₀ δ₀ γ : ℝ}
    (hc : IsA2Constants P t₀ δ₀ γ)
    (Hv : Vertex → Vertex) (hHv : ∀ x, Hv x = (-x.1, x.2))
    (Hr : Ray → Ray) (hHr : ∀ g n, Hr g n = Hv (g n))
    (Hc : Config → Config)
    (hHc : ∀ ω, Hc ω = AhlbergHoffman.A2.reflectConfig
      (AhlbergHoffman.A2.rotateConfig (AhlbergHoffman.A2.rotateConfig ω)))
    (Hs : Slope → Slope)
    (hHs : ∀ ρ u, Hs ρ u = ρ (AhlbergHoffman.A2.planeRefl (AhlbergHoffman.A2.planeRot
      (AhlbergHoffman.A2.planeRot u))))
    (C' : Canon) (hC'G : ∀ r ω x, C'.G r ω x = Hr (C.G (Hs r) (Hc ω) (Hv x)))
    (J' : Chart) (hJ'l : J'.ρl = Hs J.ρr) (hJ'r : J'.ρr = Hs J.ρl)
    (Er El : Chart → Canon → ℕ → Vertex → Slope → Slope → Set Config)
    (hEr : ∀ J C H₀ x α β, Er J C H₀ x α β = {ω | ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) x ∧
      ∃ ρ₀, bigeoSlopes ω x ∩ J.openBin μ α β = {ρ₀} ∧ ρ₀ ∈ heavyBigeoSlopes μ J t₀ ω x ∧
        ∀ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ₀ ω, ¬ x.1 < y.1})
    (hEl : ∀ J C H₀ x α β, El J C H₀ x α β = {ω | ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) x ∧
      ∃ ρ₀, bigeoSlopes ω x ∩ J.openBin μ α β = {ρ₀} ∧ ρ₀ ∈ heavyBigeoSlopes μ J t₀ ω x ∧
        ∀ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ₀ ω, ¬ y.1 < x.1})
    {α β : Slope} (H₀ : ℕ) :
    Er J' C' H₀ 0 (Hs β) (Hs α) = Hc ⁻¹' El J C H₀ 0 α β := by
  exact Wired.F464 P hP hμ hc Hv hHv Hr hHr Hc hHc Hs hHs C' hC'G J' hJ'l hJ'r Er El hEr hEl H₀

/-- **The reflected chart.** Under A2 (i) there are a chart `J'`, canonical
data `C'` and a rational bin `I₀' = (α', β')_{J'}` (the horizontal reflection of `J`, of the canonical families and of the bin:
`ρ_ℓ' = ρ_r ∘ H`, `ρ_r' = ρ_ℓ ∘ H`, `C'.G r ω x = H (C.G (r ∘ H) (H ω) (H x))`, `H` the reflection `(x₁, x₂) ↦ (-x₁, x₂)`)
such that `IsChart P μ Q J'`, `IsCanon P C'`, `IsRationalBin μ Q J' α' β'` and, for every `H₀ ≥ 1`,
`P(E_left^{J,C}(I₀)) = P(E_right^{J',C'}(I₀'))` (the reflection `ω ↦ Hω` is a measure preserving bijection of `Config`
carrying the first event onto the second). Uses: the reflection lemmas above, `hP.symmetric` (A2 (i)), `hC`, `hμ`, `hQ`
(`IsSlopeNet` is closed under the dihedral group), `hJ`, `hI`. Proof: take for
`Hv`, `Hr`, `Hc`, `Hs` the explicit maps `H = σ ∘ Rot²` of `reflect_isBigeodesic_busemannLinearTo_iff` (`Hv x = (-x₁, x₂)`, `Hr g n = Hv (g n)`, `Hc ω = reflectConfig
(rotateConfig (rotateConfig ω))`, `Hs ρ = ρ ∘ (planeRefl ∘ planeRot ∘ planeRot)`; the defining equations hold by `rfl`) and define `J' := (Hs ρ_r, Hs ρ_ℓ)`,
`C'.G r ω x := Hr (C.G (Hs r) (Hc ω) (Hv x))`, `C'.B r ω x y := C.B (Hs r) (Hc ω) (Hv x) (Hv y)`, `α' := Hs β`, `β' := Hs α`. Then `IsChart P μ Q J'`
and `IsRationalBin μ Q J' α' β'` are `isChart_reflected`, and `IsCanon P C'` is `isCanonicalFamily_reflected` (the families) together with `ae_isBusemann_reflected` (the cocycles). For `H₀ ≥ 1`
`Er_reflected_eq_preimage_El` gives `Er J' C' H₀ 0 α' β' = Hc ⁻¹' El J C H₀ 0 α β`; `Hc` is a measurable involution of `Config` preserving `P` (`hP.symmetric`: both
`rotateConfig` and `reflectConfig` are measure preserving, and `Hc ∘ Hc = id`), hence a measurable equivalence, and
`P (Hc ⁻¹' S) = P S` for every set `S` (`MeasurePreserving.measure_preimage_equiv`), which gives `P (Er J' C' H₀ 0 α' β') = P (El J C H₀ 0 α β)`. -/
theorem exists_reflected_chart (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ)
    (Er El : Chart → Canon → ℕ → Vertex → Slope → Slope → Set Config)
    (hEr : ∀ J C H₀ x α β, Er J C H₀ x α β = {ω | ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) x ∧
      ∃ ρ₀, bigeoSlopes ω x ∩ J.openBin μ α β = {ρ₀} ∧ ρ₀ ∈ heavyBigeoSlopes μ J t₀ ω x ∧
        ∀ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ₀ ω, ¬ x.1 < y.1})
    (hEl : ∀ J C H₀ x α β, El J C H₀ x α β = {ω | ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) x ∧
      ∃ ρ₀, bigeoSlopes ω x ∩ J.openBin μ α β = {ρ₀} ∧ ρ₀ ∈ heavyBigeoSlopes μ J t₀ ω x ∧
        ∀ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ₀ ω, ¬ y.1 < x.1})
    {α β : Slope} (hI : IsRationalBin μ Q J α β) :
    ∃ (J' : Chart) (C' : Canon) (α' β' : Slope), IsChart P μ Q J' ∧ IsCanon P C' ∧
      IsRationalBin μ Q J' α' β' ∧
      ∀ H₀ : ℕ, 1 ≤ H₀ → P (El J C H₀ 0 α β) = P (Er J' C' H₀ 0 α' β') := by
  exact Wired.F440 P hP hμ hQ hC hJ hc Er El hEr hEl hI

/-- **`P(E_left(I₀)) = 0`.** Under the standing data, for `H₀ ≥ 1` and a
rational bin `I₀`, `P(E_left^{(0)}(I₀)) = 0`. Uses: `exists_reflected_chart`, `measure_Eright_eq_zero` (for the reflected chart `J'` and data `C'`). Proof: by
`exists_reflected_chart` `P(E_left^{J,C}(I₀)) = P(E_right^{J',C'}(I₀'))` and `P(E_right^{J',C'}(I₀')) = 0` by `measure_Eright_eq_zero` applied to `J'`, `C'`,
`I₀'` (all the results used hold for every chart with `IsChart`). -/
theorem measure_Eleft_eq_zero (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ)
    (Er El : Chart → Canon → ℕ → Vertex → Slope → Slope → Set Config)
    (hEr : ∀ J C H₀ x α β, Er J C H₀ x α β = {ω | ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) x ∧
      ∃ ρ₀, bigeoSlopes ω x ∩ J.openBin μ α β = {ρ₀} ∧ ρ₀ ∈ heavyBigeoSlopes μ J t₀ ω x ∧
        ∀ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ₀ ω, ¬ x.1 < y.1})
    (hEl : ∀ J C H₀ x α β, El J C H₀ x α β = {ω | ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) x ∧
      ∃ ρ₀, bigeoSlopes ω x ∩ J.openBin μ α β = {ρ₀} ∧ ρ₀ ∈ heavyBigeoSlopes μ J t₀ ω x ∧
        ∀ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ₀ ω, ¬ y.1 < x.1})
    (H₀ : ℕ) (hH₀ : 1 ≤ H₀) {α β : Slope} (hI : IsRationalBin μ Q J α β) :
    P (El J C H₀ 0 α β) = 0 := by
  exact Wired.F441 P hP hμ hQ hC hJ hc Er El hEr hEl H₀ hH₀ hI

/-- **The full event `Ω₂`.** Under the standing data, almost
surely, for all `H₀ ≥ 1`, all vertices `x` and all rational bins `I₀ = (α, β)_J`, `ω ∉ E_right^{(x)}(I₀) ∪ E_left^{(x)}(I₀)`.
Uses: `measure_Eright_eq_zero`, `measure_Eleft_eq_zero`, `Eright_Eleft_latticeShift`, `hQ.2.1` (`Q` countable). Proof: for `x = 0` the events are null
(`measure_Eright_eq_zero`, `measure_Eleft_eq_zero`); for
general `x`, `ω ∈ E_right^{(x)}(I₀) ⇔ θ_x ω ∈ E_right^{(0)}(I₀)` a.s. (`Eright_Eleft_latticeShift`), and `P(θ_x⁻¹ E) = P(E) = 0`
(`hP.ergodic.1 x`). The index set `H₀ ∈ ℕ`, `x ∈ ℤ²`, `(α, β) ∈ Q × Q` is countable, so the union of the null events
is null (`ae_all_iff`). -/
theorem ae_notMem_Eright_Eleft (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ)
    (Er El : Chart → Canon → ℕ → Vertex → Slope → Slope → Set Config)
    (hEr : ∀ J C H₀ x α β, Er J C H₀ x α β = {ω | ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) x ∧
      ∃ ρ₀, bigeoSlopes ω x ∩ J.openBin μ α β = {ρ₀} ∧ ρ₀ ∈ heavyBigeoSlopes μ J t₀ ω x ∧
        ∀ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ₀ ω, ¬ x.1 < y.1})
    (hEl : ∀ J C H₀ x α β, El J C H₀ x α β = {ω | ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) x ∧
      ∃ ρ₀, bigeoSlopes ω x ∩ J.openBin μ α β = {ρ₀} ∧ ρ₀ ∈ heavyBigeoSlopes μ J t₀ ω x ∧
        ∀ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ₀ ω, ¬ y.1 < x.1}) :
    ∀ᵐ ω ∂P, ∀ H₀ : ℕ, 1 ≤ H₀ → ∀ (x : Vertex) (α β : Slope), IsRationalBin μ Q J α β →
      ω ∉ Er J C H₀ x α β ∧ ω ∉ El J C H₀ x α β := by
  exact Wired.F442 P hP hμ hQ hC hJ hc Er El hEr hEl

end AhlbergHoffman.A2.PartF
