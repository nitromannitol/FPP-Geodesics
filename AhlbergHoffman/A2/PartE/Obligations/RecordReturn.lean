/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Obligations.Atkinson
public import AhlbergHoffman.A2.PartE.Obligations.Bigeodesic
import AhlbergHoffman.A2.PartE.Route.CrossSection
import AhlbergHoffman.A2.PartE.Route.FirstReturnCore
import AhlbergHoffman.A2.PartE.Route.KacLastVisit
import AhlbergHoffman.A2.PartE.Route.LineCore
import AhlbergHoffman.A2.PartE.Route.RecordBirkhoff
import AhlbergHoffman.A2.PartE.Route.RecordFinal
import AhlbergHoffman.A2.PartE.Route.RecordIntegrable
import AhlbergHoffman.A2.PartE.Route.RecordLeaves
import AhlbergHoffman.A2.PartE.Route.RecordSteps
import AhlbergHoffman.A2.PartE.Route.RecordWrappers
import AhlbergHoffman.A2.PartE.Route.RecordY0
import AhlbergHoffman.A2.PartE.Route.ReturnIndexAe
import AhlbergHoffman.A2.PartE.Route.SigmaMeasure
import AhlbergHoffman.A2.PartE.Route.StepCocycleMeasurable

/-!
# Record returns and the zero-defect contradiction

The fourth step of the gap-emptiness theorem.
`y_0`, `w_n`, `U`, `K_U^{(m)}`, `Ũ`, `K_Ũ`, `ℓ_k`, `Δ_a`, `D_Ũ` are `y0`, `wPos`, `crossSection`, `stepCocycle`, `recordSet`, `recordStep`, `lineVertex`, `edgeDefect`, `recordDefect`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-- **`P_+(Σ_σ) = 0` for each sign `σ`.** The argument: if `P_+(Σ_σ) > 0`, the record returns of `S_U` along `L_*^σ(χ)` give an integrable defect `D_Ũ ≥ 0` with zero conditional mean, so `D_Ũ = 0` almost surely; then the forward ray of `L_*^σ(χ)` from `ℓ_0(χ)` is `G_a(ℓ_0(χ))`, so `e^σ(χ) = end(G_a)`, contradicting `end(G_a) ≺ e^+(χ) ≺ e^-(χ)`. -/
theorem plusMeasure_sigmaSet_eq_zero (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool) :
    plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ) = 0 := by
  exact plusMeasure_sigmaSet_eq_zero_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ

/-- **The conditional measure.**
If `P_+(Σ_σ) > 0` then `P_σ = P_+(· | Σ_σ)` is a probability measure carried by `Σ_σ`, `S` and `S⁻¹` preserve it,
`S⁻¹` inverts `S` `P_σ`-almost surely, and `π_Ω # P_σ ≪ P`. The argument: `P_+` is a probability measure
preserved by `S`, `S⁻¹`, which invert each other almost surely, `Σ_σ` is Borel and `S^{±1}`-invariant
inside `Σ_good^+`, a set of full `P_+`-measure, so conditioning on it keeps invariance; `P_σ ≤ P_+ / P_+(Σ_σ)` and `π_Ω # P_+ ≪ P`. -/
theorem sigmaMeasure_invariant (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ)) :
    IsProbabilityMeasure (sigmaMeasure D G P Gm Ga Gb Ω u σ) ∧ sigmaMeasure D G P Gm Ga Gb Ω u σ (sigmaSet D G Gm Ga Gb Ω u σ)ᶜ = 0 ∧
      MeasurePreserving (crossStep D) (sigmaMeasure D G P Gm Ga Gb Ω u σ) (sigmaMeasure D G P Gm Ga Gb Ω u σ) ∧
      MeasurePreserving (crossBack D) (sigmaMeasure D G P Gm Ga Gb Ω u σ) (sigmaMeasure D G P Gm Ga Gb Ω u σ) ∧
      (∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), crossBack D (crossStep D ξ) = ξ ∧ crossStep D (crossBack D ξ) = ξ) ∧
      (sigmaMeasure D G P Gm Ga Gb Ω u σ).map (fun ξ : CrossState D => ξ.ω) ≪ P := by
  exact sigmaMeasure_invariant_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos

/-- **`y_0` and `w_n`.** The first vertex `y_0(χ)` of `ℤ²` in `Λ_*^σ(χ)` (`y0`; `0` if `Λ_*^σ(χ) = ∅`, where it is not used)
is a Borel function of `χ`, so is `χ ↦ w_n(χ) = z_n(χ) + y_0(S^n χ)` (`wPos`); and for `P_+`-almost
every `χ ∈ Σ_σ` and all `n, m ∈ ℤ`, `w_n(χ) ∈ V(L_*^σ(χ)) = Λ_*^σ(χ)` and `w_{n+m}(χ) = z_n(χ) + w_m(S^n χ)`. The
argument: `{y_0 = y} = {y ∈ Λ_*^σ} ∖ ⋃_{y' before y} {y' ∈ Λ_*^σ}` is Borel (Borel vertex sets; finitely many earlier
vertices); `y_0(S^n χ) ∈ Λ_*^σ(S^n χ) = Λ_*^σ(χ) - z_n(χ)` (shift covariance of the hit set, invariance of `Σ_σ`) and the cocycle `z_{n+m}(χ) = z_n(χ) +
z_m(S^n χ)` (`ae_crossIter_covariant`: `z_m(S^n χ) = z_{m+n}(χ) - z_n(χ)`) with `S^{n+m} = S^m ∘ S^n` almost surely
(invariance of `P_+` under `S` and `S⁻¹ ∘ S = id`). The Borel measurability of `z_n` (`measurableSet_crossSet_plusSet`), of `S^{±1}` and of `Λ_*^σ`
gives the measurability claims. It relies on the facts `firstVertex_spec` (the key-minimum of a set that has
one; a nonempty `A ⊆ ℤ²` has one, since only finitely many vertices have `‖y‖₁ ≤ R`) and `firstVertex_unique`. -/
theorem measurable_y0_wPos (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (_hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool) :
    Measurable (y0 D G σ) ∧ (∀ n : ℤ, Measurable fun ξ : CrossState D => wPos D G σ ξ n) ∧
      ∀ᵐ ξ ∂(plusMeasure P D Ω u), ξ ∈ sigmaSet D G Gm Ga Gb Ω u σ → ∀ n m : ℤ,
        wPos D G σ ξ n ∈ hitSet D G ξ σ ∧
          wPos D G σ ξ (n + m) = zPos D ξ n + wPos D G σ (crossIter D n ξ) m := by
  exact measurable_y0_wPos_route P hP hab hGa hGb hD hG hΩ hμ hu σ

/-- **The cross-section `U`.**
If `P_+(Σ_σ) > 0`, there is `R_0 ∈ ℕ` with `P_σ({χ ∈ Σ_σ : ‖y_0(χ)‖₁ ≤ R_0}) > 0`; and for every such `R_0`, the set `U`
(the two-sided Poincaré-recurrent part of `{‖y_0‖₁ ≤ R_0}` under `S`, `S⁻¹`) is contained in it, differs from it by a
`P_σ`-null set, has positive `P_σ`-measure, and `P_σ`-almost every point of `U` returns to `U` infinitely often under `S` and
under `S⁻¹`. The argument: `Σ_σ = ⋃_{R_0} {‖y_0‖₁ ≤ R_0}` (`y_0` is `ℤ²`-valued), so one set has positive measure;
`S`, `S⁻¹` preserve the probability measure `P_σ`, hence are conservative (Poincaré recurrence, in the abstract
form of two-sided recurrence), so almost every point of the base set visits it infinitely often in both directions, and a visit of such a point is
again such a point: on the invariant full subsystem (from the almost sure inverse relation for `P_+`, carried to `P_σ ≪ P_+`) the relation
`S⁻¹ S = id` holds at every point. -/
theorem exists_recurrent_crossSection (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ)) :
    (∃ R₀ : ℕ, 0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀)) ∧
      ∀ R₀ : ℕ, 0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀) →
        crossSection D G Gm Ga Gb Ω u σ R₀ ⊆ baseSet D G Gm Ga Gb Ω u σ R₀ ∧
        sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀ \ crossSection D G Gm Ga Gb Ω u σ R₀) = 0 ∧
        0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (crossSection D G Gm Ga Gb Ω u σ R₀) ∧
        ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ →
          (∃ᶠ n : ℕ in atTop, (crossStep D)^[n] ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀) ∧
            ∃ᶠ n : ℕ in atTop, (crossBack D)^[n] ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ := by
  exact exists_recurrent_crossSection_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos

/-- **The first-return map of a set with almost sure two-sided returns**, for a map inverted only almost everywhere. Let `T` and `R` preserve the finite measure `μ`, with
`R (T x) = x` and `T (R x) = x` for `μ`-almost every `x`, and let `U` be a measurable set almost every point of which
returns to `U` infinitely often under `T` and under `R`. Then the first return time `r_U` (`returnTime`), the
first-return map `T_U` (`inducedMap`) and the backward first-return map (`inducedBack`) are measurable, `T_U` and the
backward map preserve `μ(· | U)`, and there is a measurable `U' ⊆ U` with `μ(U \ U') = 0` mapped into itself by both
maps, on which `r_U ≥ 1`, there is no return before `r_U`, and the two maps invert each other. The argument: take the
invariant full subsystem `X'` of `exists_invariant_inverse_subsystem` and `U'` the points of `U ∩ X'` with
infinitely many returns to `U` in both time directions (`recurrentPart`); a return of a point of `U'` to `U` lies in
`U'` (the inverse holds on `X'`), so the standard first-return construction `exists_firstReturn_measurePreserving` applies
to `U'` in the restricted system, and its return times and first-return maps are those of `T` and `R` at the points
of `U'`; `U \ U'` is null, so measure preservation for `μ(· | U')` is measure preservation for `μ(· | U)`. -/
theorem exists_firstReturn_core_of_ae_inverse {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {T R : X → X} (hT : MeasurePreserving T μ μ) (hR : MeasurePreserving R μ μ)
    (hinv : ∀ᵐ x ∂μ, R (T x) = x ∧ T (R x) = x) {U : Set X} (hU : MeasurableSet U)
    (_hret : ∀ᵐ x ∂μ, x ∈ U → (∃ᶠ n in atTop, T^[n] x ∈ U) ∧ ∃ᶠ n in atTop, R^[n] x ∈ U) :
    Measurable (returnTime T U) ∧ Measurable (inducedMap T U) ∧ Measurable (inducedBack R U) ∧
      MeasurePreserving (inducedMap T U) (μ[|U]) (μ[|U]) ∧
      MeasurePreserving (inducedBack R U) (μ[|U]) (μ[|U]) ∧
      ∃ U' ⊆ U, MeasurableSet U' ∧ μ (U \ U') = 0 ∧
        ∀ x ∈ U', 1 ≤ returnTime T U x ∧ inducedMap T U x ∈ U' ∧ inducedBack R U x ∈ U' ∧
          (∀ j : ℕ, 1 ≤ j → j < returnTime T U x → T^[j] x ∉ U) ∧
          inducedBack R U (inducedMap T U x) = x ∧ inducedMap T U (inducedBack R U x) = x := by
  exact exists_firstReturn_core_of_ae_inverse_route hT hR hinv hU

/-- **The first-return map `S_U`.** Let `U` be the cross-section above. The first return time `r_U` (`returnTime`), the first-return map `S_U(χ) =
S^{r_U(χ)} χ` (`inducedMap`) and the inverse first-return map (`inducedBack`, built from `S⁻¹`) are Borel; `S_U` and
`S_U⁻¹` preserve `P_U = P_σ(· ∩ U)/P_σ(U)`; and for `P_σ`-almost every `χ ∈ U`, `r_U(χ) ≥ 1`, `S^{r_U(χ)} χ ∈ U` with no
earlier return, and `S_U⁻¹` and `S_U` invert each other at `χ`. The argument: the standard first-return construction
for a two-sided recurrent set: the first backward return of `S_U(χ)` is `χ`, and disjointness of the excursions
`{S^j χ : χ ∈ U, 0 ≤ j < r_U(χ)}` with the measure preservation of `S` gives the invariance of `P_U`; the almost sure exactness
of the inverses lets one pass to the invariant full subsystem `X'`, where the construction applies to `U ∩ X'` (the
iterates, return times and first-return maps of the restricted system are those of `S` at the points of `X'`). In detail:
`exists_firstReturn_core_of_ae_inverse` is applied with `μ = P_σ`, `T = S`, `R = S⁻¹`, `U = crossSection`, using
measure preservation and the almost sure inverse under `P_σ` (the conditional measure), `U` Borel (`Σ_σ` and `y_0` are Borel), and the almost sure
two-sided returns of the cross-section. -/
theorem inducedMap_crossSection_measurePreserving (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) (_hR₀ : 0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀)) :
    Measurable (returnTime (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀)) ∧ Measurable (inducedMap (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀)) ∧
      Measurable (inducedBack (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀)) ∧
      MeasurePreserving (inducedMap (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀)) ((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|crossSection D G Gm Ga Gb Ω u σ R₀]) ((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|crossSection D G Gm Ga Gb Ω u σ R₀]) ∧
      MeasurePreserving (inducedBack (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀)) ((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|crossSection D G Gm Ga Gb Ω u σ R₀]) ((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|crossSection D G Gm Ga Gb Ω u σ R₀]) ∧
      ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ →
        (1 ≤ returnTime (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ ∧ inducedMap (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ ∧
          ∀ j : ℕ, 1 ≤ j → j < returnTime (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ → (crossStep D)^[j] ξ ∉ crossSection D G Gm Ga Gb Ω u σ R₀) ∧
        inducedBack (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) (inducedMap (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ) = ξ ∧
        inducedMap (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀) (inducedBack (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ) = ξ := by
  exact inducedMap_crossSection_measurePreserving_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀

/-- **The two-sided return
times `n_m(χ)`** (`returnIndex`) of `U`. For `P_σ`-almost every `χ ∈ U`: `S^{n_m(χ)} χ = S_U^m χ ∈ U` for every `m ∈ ℤ`
(for `m ≥ 0` this is the `m`-fold iterate of `S_U`); `n_m` is strictly increasing in `m` with `n_m(χ) ≥ m` and
`n_{-m}(χ) ≤ -m` for `m ∈ ℕ`; the orbit times in `U` are exactly the `n_m(χ)`; and `n_{i+j}(χ) = n_i(χ) +
n_j(S_U^i χ)` for `i, j ∈ ℤ`, where `S_U^i χ = S^{n_i(χ)} χ`. The argument: the definitions of `n_m` as sums of the
first-return times along the `S_U`-orbit and `r_U ≥ 1`; the cocycle identity is the additivity of the sums
with the shifted base point `S_U^i χ`. -/
theorem returnIndex_crossSection (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) (_hR₀ : 0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀)) :
    ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ →
      (∀ m : ℤ, crossIter D (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ m) ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀) ∧
      StrictMono (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ) ∧
      (∀ m : ℕ, (m : ℤ) ≤ returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ m ∧ returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (-(m : ℤ)) ≤ -(m : ℤ)) ∧
      (∀ n : ℤ, crossIter D n ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ ↔ ∃ m : ℤ, returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ m = n) ∧
      (∀ m : ℕ, (inducedMap (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀))^[m] ξ = crossIter D (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ m) ξ) ∧
      ∀ i j : ℤ, returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (i + j) =
        returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ i + returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) (crossIter D (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ i) ξ) j := by
  exact returnIndex_crossSection_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀

/-- **Measurability of the cross-section, the step cocycle and the record set:**
the cross-section `U`, the step cocycle `K_U^{(m)}` (`stepCocycle`, `m ∈ ℤ`) and the record-return
set `Ũ = {χ ∈ U : K_U^{(m)}(χ) ≥ 1 ∀ m ≥ 1}` (`recordSet`) are Borel. The argument: `U` is the recurrent part of a
Borel set under Borel maps; `{K_U^{(m)} = k} = {γ_u(w_0; ω)_k = w_{n_m}}` for `k ≥ 0` and `{K_U^{(m)} = -k} =
{γ_u(w_{n_m}; ω)_k = w_0}` for `k ≥ 1`, with `γ_u(x; ω)` Borel in `(ω, u)` at every vertex (interior-graph proposition), `w_n`
Borel and `n_m` Borel (from the first-return map `S_U`); `Ũ` is a countable intersection. -/
theorem measurable_stepCocycle (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool) (R₀ : ℕ) :
    MeasurableSet (crossSection D G Gm Ga Gb Ω u σ R₀) ∧
      (∀ m : ℤ, Measurable fun ξ : CrossState D => stepCocycle D G Gm Ga Gb Ω u σ R₀ ξ m) ∧
      MeasurableSet (recordSet D G Gm Ga Gb Ω u σ R₀) := by
  exact measurable_stepCocycle_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ R₀

/-- **The signed step distance
along an oriented line.** If `ℓ : ℤ → ℤ²` is injective with `ℓ(k+1) = succ_χ(ℓ(k))` (the oriented line `L_*^σ(χ)`),
then `dist^{signed}_{L_*(χ)}(ℓ(i), ℓ(j)) = j - i` for all `i, j ∈ ℤ` (`stepDist` along the arrow field `lineField`): it is the
unique `k` with `succ_χ^k(ℓ(i)) = ℓ(j)` (for `k ≥ 0`; `succ_χ^{-k}(ℓ(j)) = ℓ(i)` for `k < 0`). The argument: along an
injective bi-infinite trajectory the `k`-th successor of `ℓ(i)` is `ℓ(i + k)`, so a least `k ≥ 0` with `succ^k(ℓ(i)) = ℓ(j)`
exists iff `j ≥ i` and equals `j - i`; otherwise the least `k` with `succ^k(ℓ(j)) = ℓ(i)` is `i - j`. -/
theorem stepDist_lineField_eq (D : VarData) (G : ContourField) (σ : Bool) (ξ : CrossState D)
    {ℓ : ℤ → Vertex} (hℓ : Function.Injective ℓ) (hs : ∀ k : ℤ, ℓ (k + 1) = lineSucc D G ξ σ (ℓ k))
    (i j : ℤ) :
    stepDist (lineField D G σ ξ) (ℓ i) (ℓ j) = j - i := by
  exact stepDist_lineField_eq_route D G σ ξ hℓ hs i j

/-- **The exact cocycle identity**
`K_U^{(i+j)}(χ) = K_U^{(i)}(χ) + K_U^{(j)}(S_U^i χ)` for `i, j ∈ ℤ`, at `P_σ`-almost every `χ ∈ U` (`S_U^i χ = S^{n_i(χ)} χ`).
The argument: signed step distance along the oriented line `L_*(χ)` is additive and translation invariant; `n_{i+j}(χ)
= n_i(χ) + n_j(S_U^i χ)`, `w_{n+m}(χ) = z_n(χ) + w_m(S^n χ)` and `L_*(S^n χ) = L_*(χ) - z_n(χ)` as oriented
paths (oriented covariance of the line, with shift covariance of the hit set), so `w_{n_{i+j}}(χ) = z_{n_i}(χ) + w_{n_j(S_U^i χ)}(S_U^i χ)`. The line is a single doubly infinite
simple trajectory, so `stepDist` is the signed index difference. -/
theorem stepCocycle_add (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) (_hR₀ : 0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀)) :
    ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ → ∀ i j : ℤ,
      stepCocycle D G Gm Ga Gb Ω u σ R₀ ξ (i + j) = stepCocycle D G Gm Ga Gb Ω u σ R₀ ξ i + stepCocycle D G Gm Ga Gb Ω u σ R₀ (crossIter D (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ i) ξ) j := by
  exact stepCocycle_add_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀

/-- **Asymptotics of `w_{n_m}`:** `w_{n_m}(χ)/n_m(χ) → c u_J`
as `m → +∞` and as `m → -∞` (for `m → -∞`, `n_m < 0`), for `P_σ`-almost every `χ ∈ U`, with `c = |v(χ)| > 0` the speed of
`Σ_good^+`. The argument: `S_U^m χ ∈ U` gives `‖w_{n_m} - z_{n_m}‖₁ = ‖y_0(S_U^m χ)‖₁ ≤ R_0`, `|n_m| ≥ |m| → ∞`
(both from the properties of the return times `n_m`), and `z_n/n → c u_J` as `n → ±∞` on `Σ_good^+` (`x̃_n^±/n → ±c u_J` and `x̃_n^± - z_n` bounded). -/
theorem tendsto_wPos_returnIndex (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) (_hR₀ : 0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀)) :
    ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ → ∃ c : ℝ, 0 < c ∧
      Tendsto (fun m : ℕ => ((returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (m : ℤ) : ℤ) : ℝ)⁻¹ • toPlane (wPos D G σ ξ (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (m : ℤ))))
        atTop (𝓝 (c • u)) ∧
      Tendsto (fun m : ℕ => ((returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (-(m : ℤ)) : ℤ) : ℝ)⁻¹ • toPlane (wPos D G σ ξ (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (-(m : ℤ)))))
        atTop (𝓝 (c • u)) := by
  exact tendsto_wPos_returnIndex_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀

/-- **Linear growth of `b_u` along the
return times.** For `P_σ`-almost every `χ ∈ U` there is `c > 0` with `n_m(χ)⁻¹ b_{u_σ(ω)}^ω(w_0(χ), w_{n_m(χ)}(χ)) → c μ(u_J)`
as `m → +∞` and as `m → -∞` (so `|n_m|⁻¹ b_u(w_0, w_{n_m}) → ∓ c μ(u_J)`; `μ(u_J) > 0`). The argument: `b_u` obeys
the segment bound up to `o(|y|)` for every `u ∈ K(ω)`, so `b_u(w_0, w_{n_m})` is within `o(n_m)` of
the interval between `a(w_{n_m} - w_0)` and `b(w_{n_m} - w_0)`; with `w_{n_m} = n_m c u_J + o(n_m)` (asymptotics of `w_{n_m}`) and
`a(u_J) = b(u_J) = μ(u_J) > 0` (`a, b ∈ I_{p_J}`, `u_J = p_J/|p_J|`) both ends equal `n_m c μ(u_J) + o(n_m)`.
The inputs are `ae_nodes_segment` (the segment bound for `b_u`, `u ∈ K(ω)`, with `u_σ(ω) ∈ K(ω)` by
`tLower_tUpper_mem_nodes`), `gapDirection_apply_eq` (`a(u_J) = b(u_J) = μ(u_J) > 0`), and the absolute continuity of the environment marginal (to pass from the
almost sure statement for `b_u` to `P_σ`). -/
theorem tendsto_busemann_wPos_returnIndex (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) (_hR₀ : 0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀)) :
    ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ → ∃ c : ℝ, 0 < c ∧
      Tendsto (fun m : ℕ => ((returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (m : ℤ) : ℤ) : ℝ)⁻¹ *
          D.b ξ.ω (sideTime D ξ σ) (wPos D G σ ξ 0) (wPos D G σ ξ (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (m : ℤ))))
        atTop (𝓝 (c * μ.1 u)) ∧
      Tendsto (fun m : ℕ => ((returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (-(m : ℤ)) : ℤ) : ℝ)⁻¹ *
          D.b ξ.ω (sideTime D ξ σ) (wPos D G σ ξ 0) (wPos D G σ ξ (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (-(m : ℤ)))))
        atTop (𝓝 (c * μ.1 u)) := by
  exact tendsto_busemann_wPos_returnIndex_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀

/-- **Divergence of `K_U^{(m)}`:** `K_U^{(m)}(χ) → +∞` as `m → +∞` and `K_U^{(m)}(χ) → -∞` as `m → -∞`, for `P_σ`-almost every `χ ∈ U`. The
argument: for `k ≤ 0`, `b_u(w_0, succ^k(w_0)) = -T(succ^k(w_0), w_0) ≤ 0` and for `k ≥ 0`, `b_u(w_0, succ^k(w_0)) =
T(w_0, succ^k(w_0)) ≥ 0` (tightness, additivity of `b_u`), whereas `b_u(w_0, w_{n_m}) → ±∞` with the sign of `m` (linear growth of `b_u`,
`n_m → ±∞`); so `K_U^{(m)} > 0` for large `m > 0` (resp. `< 0` for large `m < 0`), and `|K_U^{(m)}| ≥ ‖w_{n_m} - w_0‖₁ → ∞`
since the line is a nearest-neighbour path and `‖w_{n_m}‖ → ∞` (asymptotics of `w_{n_m}`). -/
theorem tendsto_stepCocycle (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) (_hR₀ : 0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀)) :
    ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ →
      Tendsto (fun m : ℕ => stepCocycle D G Gm Ga Gb Ω u σ R₀ ξ (m : ℤ)) atTop atTop ∧
        Tendsto (fun m : ℕ => stepCocycle D G Gm Ga Gb Ω u σ R₀ ξ (-(m : ℤ))) atTop atBot := by
  exact tendsto_stepCocycle_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀

/-- **Record returns.**
For `P_σ`-almost every `χ ∈ U` the `S_U`-orbit and the `S_U⁻¹`-orbit of `χ` visit `Ũ` infinitely often, and `P_σ(Ũ) > 0`.
The argument: given `M_0 ∈ ℤ`, `K_U^{(m)}(χ) → +∞` makes `{K_U^{(m)}(χ) : m ≥ M_0}` attain its minimum at
a largest index `m_* ≥ M_0`, where `K_U^{(j)}(S_U^{m_*} χ) = K_U^{(m_*+j)}(χ) - K_U^{(m_*)}(χ) ≥ 1` for `j ≥ 1` (cocycle identity), i.e.
`S_U^{m_*} χ ∈ Ũ`; given `M_1 ≤ -1`, `K_U^{(m)} → -∞` gives `M_0 < M_1` with `K_U^{(M_0)} < min_{m ≥ M_1}
K_U^{(m)}`, forcing `M_0 ≤ m_* < M_1`. So `U = ⋃_m S_U^{-m} Ũ` up to a null set, and `P_U(Ũ) > 0` by the invariance of `P_U` under
`S_U`. -/
theorem recordSet_recurrent (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) (hR₀ : 0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀)) :
    (∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ →
      (∃ᶠ m : ℕ in atTop, (inducedMap (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀))^[m] ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀) ∧
        ∃ᶠ m : ℕ in atTop, (inducedBack (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀))^[m] ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀) ∧
      0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (recordSet D G Gm Ga Gb Ω u σ R₀) := by
  exact recordSet_recurrent_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀ hR₀

/-- **The first-return map `S_Ũ` of `Ũ`.** With `P_Ũ = P_σ(· ∩ Ũ)/P_σ(Ũ)`: `S_Ũ(χ) = S^{r_Ũ(χ)} χ` preserves `P_Ũ`; for
`P_σ`-almost every `χ ∈ Ũ`, `r_Ũ(χ) = min {n ≥ 1 : S^n χ ∈ Ũ}` is attained and `S_Ũ`, `S_Ũ⁻¹` invert each other at
`χ`; and Kac's bound `∫_Ũ r_Ũ dP_σ ≤ 1` holds, so `r_Ũ ∈ L¹(P_Ũ)`. The argument: every `χ ∈ Ũ` returns to `Ũ`
infinitely often in both time directions (the returns of `Ũ ⊆ U` are among the times `n_m`), so the standard
first-return construction applies (on the invariant full subsystem) with Kac's bound (which needs
no inverse; `P_σ` has total mass `1`). In detail: the almost sure two-sided returns to `Ũ` follow from Poincaré recurrence for
`crossStep D` and `crossBack D` under `P_σ` (`MeasurePreserving.conservative`,
`Conservative.ae_mem_imp_frequently_image_mem`), with `Ũ` Borel; `exists_firstReturn_core_of_ae_inverse`
is applied with `U = Ũ`, measure preservation and the almost sure inverse under `P_σ`; Kac's bound is applied on the pointwise core
`U' ⊆ Ũ` with `r = r_Ũ` (first returns to `U'` are first returns to `Ũ`), and `P_σ(Ũ \ U') = 0`. -/
theorem inducedMap_recordSet_measurePreserving (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) (_hR₀ : 0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀)) :
    MeasurePreserving (inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀)) ((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀]) ((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀]) ∧
      (∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀ →
        (1 ≤ returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ ∧ inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀ ∧
          ∀ j : ℕ, 1 ≤ j → j < returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ → (crossStep D)^[j] ξ ∉ recordSet D G Gm Ga Gb Ω u σ R₀) ∧
        inducedBack (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) (inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ) = ξ ∧
        inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) (inducedBack (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ) = ξ) ∧
      ∫⁻ ξ in recordSet D G Gm Ga Gb Ω u σ R₀, (returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ : ENNReal) ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ) ≤ 1 ∧
      Integrable (fun ξ : CrossState D => (returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ : ℝ)) ((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀]) := by
  exact inducedMap_recordSet_measurePreserving_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀

/-- **The record step.** For `P_σ`-almost
every `χ ∈ Ũ`: `m_Ũ(χ) ≥ 1`, `S_Ũ χ = S_U^{m_Ũ(χ)} χ`, `r_Ũ(χ) = n_{m_Ũ(χ)}(χ)`, `K_Ũ(χ) = K_U^{(m_Ũ(χ))}(χ) ≥ 1`, and
`w_{r_Ũ(χ)}(χ) = ℓ_{K_Ũ(χ)}(χ)`, so `w_0(χ) = ℓ_0(χ)` strictly precedes `w_{r_Ũ(χ)}(χ)` along `L_*(χ)`. The
argument: `Ũ ⊆ U`, the orbit times in `U` are the `n_m(χ)` and `m_Ũ(χ)` is the least `m ≥ 1` with `S_U^m χ ∈ Ũ`
(it exists by the record returns), so `r_Ũ(χ) = n_{m_Ũ(χ)}(χ)` (`n_m` is increasing); `χ ∈ Ũ` gives `K_U^{(m)}(χ) ≥ 1` for `m ≥ 1`; and
`stepDist ≥ 1` means `w_{n_m}` is reached from `w_0` after `K_Ũ(χ)` steps, `ℓ_k = γ_u(w_0; ω)_k`. -/
theorem recordStep_spec (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) (hR₀ : 0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀)) :
    ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀ →
      1 ≤ recordIndex D G Gm Ga Gb Ω u σ R₀ ξ ∧
      inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ = (inducedMap (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀))^[recordIndex D G Gm Ga Gb Ω u σ R₀ ξ] ξ ∧
      ((returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ : ℕ) : ℤ) = returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (recordIndex D G Gm Ga Gb Ω u σ R₀ ξ : ℕ) ∧
      1 ≤ recordStep D G Gm Ga Gb Ω u σ R₀ ξ ∧
      wPos D G σ ξ (returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ : ℕ) = lineVertex D G σ ξ (recordStep D G Gm Ga Gb Ω u σ R₀ ξ).toNat := by
  exact recordStep_spec_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀ hR₀

/-- **The defect along a tight
trajectory.** For a state `χ` with `ω ∈ Ω`, every vertex `x` and `m ∈ ℕ`, with `γ = γ_{u_σ(ω)}(x; ω)`: each `Δ_a(γ_k, γ_{k+1}; ω)
= ω_{γ_kγ_{k+1}} - B_a^ω(γ_k, γ_{k+1})` is `≥ 0`, and `∑_{k<m} Δ_a(γ_k, γ_{k+1}; ω) = T_ω(x, γ_m) - B_a^ω(x, γ_m)` (`B_a = b_0`).
The argument: `B_a = b_0` is additive and dominated, `B_a(y, y') ≤ T_ω(y, y') ≤ ω_{yy'}`, so `Δ_a ≥ 0` and
the sum telescopes to `T_ω(γ) - B_a(x, γ_m)`; `γ` is a geodesic (tightness and the bigeodesic property), so `T_ω(γ) = T_ω(x, γ_m)`. -/
theorem edgeDefect_sum_fieldRay (P : Measure Config) {Gm Ga Gb : Config → Vertex → Ray}
    {D : VarData} {G : ContourField} {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    (σ : Bool) {ξ : CrossState D} (hξ : ξ.ω ∈ Ω) (x : Vertex) (m : ℕ) :
    (∀ k : ℕ, 0 ≤ edgeDefect D ξ.ω (fieldRay G ξ.ω (sideTime D ξ σ) x k) (fieldRay G ξ.ω (sideTime D ξ σ) x (k + 1)) (fieldRay_adj G ξ.ω (sideTime D ξ σ) x k)) ∧
      (∑ k ∈ Finset.range m,
          edgeDefect D ξ.ω (fieldRay G ξ.ω (sideTime D ξ σ) x k) (fieldRay G ξ.ω (sideTime D ξ σ) x (k + 1)) (fieldRay_adj G ξ.ω (sideTime D ξ σ) x k)) =
        (passageTime ξ.ω x (fieldRay G ξ.ω (sideTime D ξ σ) x m) : ℝ) - D.b ξ.ω 0 x (fieldRay G ξ.ω (sideTime D ξ σ) x m) := by
  exact edgeDefect_sum_fieldRay_route P hΩ σ hξ x m

/-- **The defect `D_Ũ` and its pointwise bound.** For `P_σ`-almost every `χ ∈ Ũ`, with `r = r_Ũ(χ)`: `D_Ũ(χ) ≥ 0`,
`D_Ũ(χ) = T_ω(w_0, w_r) - B_a^ω(w_0, w_r)`, `D_Ũ(χ) ≤ 2 T_ω(w_0, w_r)`, and
`T_ω(w_0, w_r) ≤ T_ω(0, y_0(χ)) + ∑_{j<r} T_{ω_j}(0, z_1(S^j χ)) + T_{ω_r}(0, y_0(S^r χ))` where `ω_j` is the environment of
`S^j χ`. The argument: `D_Ũ = ∑_{k<K_Ũ} Δ_a(ℓ_k, ℓ_{k+1}) = T - B_a ≥ 0` along the geodesic segment from `w_0 = ℓ_0` to
`w_r = ℓ_{K_Ũ}` (the record step and the defect along a tight trajectory), `|B_a| ≤ T` gives `D_Ũ ≤ 2T`; the triangle inequality along `w_0 → 0 → z_r → w_r` with `w_r = z_r + y_0(S^r χ)`,
`z_r = ∑_{j<r} z_1(S^j χ)` (cocycle) and the covariance `T_{θ_z ω}(x - z, y - z) = T_ω(x, y)`, `ω_j = θ_{z_j(χ)} ω`. The
three terms are then bounded by `W_{K_{R_0}}(ω)`, `W_{K_2}(ω_j)` and `W_{K_{R_0}}(ω_r)` (`‖y_0‖₁ ≤ R_0` on `Ũ ⊆ U`,
`z_1 ∈ K_1`); this last step is done in the integrability of `D_Ũ`. -/
theorem recordDefect_bounds (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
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
            (y0 D G σ ((crossStep D)^[returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ] ξ)) : ℝ) := by
  exact recordDefect_bounds_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀ hR₀

/-- **The weighted Kac inequality.** Let `T` preserve `μ` and
`r` be the first return time to a measurable set `U` (on `U`). Then for every measurable `g ≥ 0`,
`∫_U ∑_{j<r(x)} g(T^j x) dμ ≤ ∫ g dμ`. No inverse of `T` is needed. The argument (the proof of Kac's bound with the weight
`g`): with `A_j = {x ∈ U : r(x) > j}`, `∫_U ∑_{j<r} g(T^j x) dμ = ∑_j ∫ g d(T^j)_*(μ|_{A_j})`, and
`∑_j (T^j)_*(μ|_{A_j}) ≤ μ`: for a measurable `B` and `N ∈ ℕ` the sets `T^{-(N-j)}(A_j ∩ T^{-j} B)`, `0 ≤ j ≤ N`, are
pairwise disjoint subsets of `T^{-N} B` (last visit to `U` before time `N` at time `N - j`) of measures
`μ(A_j ∩ T^{-j} B)`. (For an invertible `T` these are the disjoint excursion towers `T^j(A_j)`.) -/
theorem lintegral_sum_firstReturn_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X → X} (hT : MeasurePreserving T μ μ)
    {U : Set X} (hU : MeasurableSet U) {r : X → ℕ} (hr : Measurable r)
    (hfirst : ∀ x ∈ U, 1 ≤ r x ∧ T^[r x] x ∈ U ∧ ∀ j, 1 ≤ j → j < r x → T^[j] x ∉ U)
    {g : X → ENNReal} (hg : Measurable g) :
    ∫⁻ x in U, ∑ j ∈ Finset.range (r x), g (T^[j] x) ∂μ ≤ ∫⁻ x, g x ∂μ := by
  exact lintegral_sum_firstReturn_le_route hT hU hr hfirst hg

/-- **Integrability of passage times over
the crossing system.** For every vertex `x`, `χ ↦ T_ω(0, x)` is `P_+`-integrable. The argument: the fibre of `M` over
`ω` has mass `≤ 4 W_{K_1}(ω)` in the cell form, `W_{K_R} = boxWeight`, so
`∫ T_ω(0, x) dM ≤ 4 E[T(0, x) W_{K_1}] ≤ 4 ‖T(0, x)‖₂ ‖W_{K_1}‖₂ < ∞` by Cauchy-Schwarz and assumption A2 (ii) (`T(0, x) ≤
W_{K_R}` for `x ∈ K_R`, a monotone staircase path), and `P_+ ≤ M/M(Σ_cross^+)`. The inputs are `map_env_crossMeasure_le` (the weight bound for the environment marginal of `M`), `memLp_two_boxWeight`, and the finiteness of `M(Σ_cross^+)`. -/
theorem integrable_passageTime_plusMeasure (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (_hGm : IsCanonicalFamily P Gm (-a)) (_hGa : IsCanonicalFamily P Ga a)
    (_hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (_hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (_hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (_hμ : IsShapeNorm P μ) {u : Plane} (_hu : IsGapDirection μ a b u) (x : Vertex) :
    Integrable (fun ξ : CrossState D => (passageTime ξ.ω 0 x : ℝ)) (plusMeasure P D Ω u) := by
  exact integrable_passageTime_plusMeasure_route P hP hD x

/-- **`D_Ũ ∈ L¹(P_Ũ)`**, i.e. `∫_Ũ D_Ũ dP_σ <
∞`. The argument: by the pointwise bound for the defect, `0 ≤ D_Ũ ≤ 2 T_ω(0, y_0(χ)) + 2 ∑_{j<r_Ũ(χ)} T_{ω_j}(0, z_1(S^j χ)) + 2 T_{ω_r}(0, y_0(S_Ũ χ))`,
where `T(0, y_0) ≤ ∑_{‖x‖₁ ≤ R_0} T(0, x)` on `Ũ ⊆ U`; the first and third terms have the same `P_σ`-integral over `Ũ` (invariance of
`P_σ|_Ũ` under `S_Ũ`) and are finite by the integrability of passage times with `P_σ ≤ P_+ / P_+(Σ_σ)`; the middle term is bounded by the integral over `Σ_σ` of
`T(0, z_1)` (the excursion towers of `Ũ` are disjoint in `Σ_σ`: the weighted Kac inequality with `T = S`, `r = r_Ũ`, applied on the pointwise core `U' ⊆ Ũ` of the first-return lemma; it needs no inverse; `z_1(χ)` is a unit step (`zPos`, `crossAt`), so `T(0, z_1) ≤ ∑_{s ∈ step} T(0, s)`, each term integrable by the integrability of passage times, and integrating the four-step sum avoids the measurability of `z_1`), finite since
`z_1 ∈ K_1`. This is the estimate `(96/M(Σ_σ)) E[W_{K_{R_0}} W_{K_2}] + (48/M(Σ_σ)) E[W_{K_2}²] < ∞` (with the
cell-form constant `4 W_{K_1}` of the weight bound). -/
theorem integrable_recordDefect (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) (hR₀ : 0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀)) :
    Integrable (recordDefect D G Gm Ga Gb Ω u σ R₀) ((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀]) := by
  exact integrable_recordDefect_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀ hR₀

/-- **The record returns along
`L_*(χ)` are consecutive blocks.** For `P_σ`-almost every `χ ∈ Ũ` and every `q ∈ ℕ`, with `S_Ũ^i χ` the `i`-th iterate of
`S_Ũ`, `ñ_q(χ) = ∑_{i<q} r_Ũ(S_Ũ^i χ)` (`returnIndex` of `Ũ`) and `K̃_q(χ) = ∑_{i<q} K_Ũ(S_Ũ^i χ)`: `K̃_q ≥ q` and the
vertices `ℓ_k(S_Ũ^q χ)` of the line of `S_Ũ^q χ` are the translates `ℓ_{K̃_q + k}(χ) - z_{ñ_q(χ)}(χ)` of the vertices of
the line of `χ` (in particular `w_{ñ_q(χ)}(χ) = ℓ_{K̃_q(χ)}(χ)`). The argument: induction on `q` using
`S_Ũ^q χ = S^{ñ_q(χ)} χ`, the oriented covariance of the line `L_*(S^n χ) = L_*(χ) - z_n(χ)`, the
cocycle `w_{n+m}(χ) = z_n(χ) + w_m(S^n χ)`, `K_Ũ ≥ 1` and `ℓ_k = γ_u(w_0; ω)_k` (compatibility, `fieldRay_add`). -/
theorem lineVertex_iterate_inducedMap (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) (hR₀ : 0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀)) :
    ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀ → ∀ q : ℕ,
      (q : ℤ) ≤ (∑ i ∈ Finset.range q, recordStep D G Gm Ga Gb Ω u σ R₀ ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)) ∧
        ∀ k : ℕ, lineVertex D G σ ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[q] ξ) k + zPos D ξ (returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ q) =
          lineVertex D G σ ξ ((∑ i ∈ Finset.range q, recordStep D G Gm Ga Gb Ω u σ R₀ ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)).toNat + k) := by
  exact lineVertex_iterate_inducedMap_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀ hR₀

/-- **The telescoping identity.**
For `P_σ`-almost every `χ ∈ Ũ` and every `q ∈ ℕ`,
`∑_{i<q} D_Ũ(S_Ũ^i χ) = ∑_{k<K̃_q(χ)} Δ_a(ℓ_k(χ), ℓ_{k+1}(χ); ω) = T_ω(w_0(χ), w_{ñ_q(χ)}(χ)) - B_a^ω(w_0(χ), w_{ñ_q(χ)}(χ))`
(`K̃_q`, `ñ_q` as in the previous lemma). The argument: the `i`-th block `ℓ_k(S_Ũ^i χ)`, `k < K_Ũ(S_Ũ^i χ)`, is the translate of the
vertices `ℓ_{K̃_i + k}(χ)`, `k < K̃_{i+1} - K̃_i`, and `Δ_a(x - z, y - z; θ_z ω) = Δ_a(x, y; ω)` (`b_0` is covariant:
`IsContourEvent.cocycle_covariant` with `r_z(0) = 0`), so the blocks concatenate to `ℓ_0, …, ℓ_{K̃_q}`; the sum is `T - B_a` by the defect along a tight trajectory. -/
theorem sum_recordDefect_iterate (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) (hR₀ : 0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀)) :
    ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀ → ∀ q : ℕ,
      (∑ i ∈ Finset.range q, recordDefect D G Gm Ga Gb Ω u σ R₀ ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)) =
        (∑ k ∈ Finset.range (∑ i ∈ Finset.range q, recordStep D G Gm Ga Gb Ω u σ R₀ ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)).toNat,
          edgeDefect D ξ.ω (lineVertex D G σ ξ k) (lineVertex D G σ ξ (k + 1))
            (fieldRay_adj G ξ.ω (sideTime D ξ σ) (wPos D G σ ξ 0) k)) ∧
      (∑ i ∈ Finset.range q, recordDefect D G Gm Ga Gb Ω u σ R₀ ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)) =
        (passageTime ξ.ω (wPos D G σ ξ 0) (wPos D G σ ξ (returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ q)) : ℝ) -
          D.b ξ.ω 0 (wPos D G σ ξ 0) (wPos D G σ ξ (returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ q)) := by
  exact sum_recordDefect_iterate_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀ hR₀

/-- **The asymptotic defect vanishes:** `ñ_q⁻¹ [T_ω(w_0, w_{ñ_q}) -
B_a^ω(w_0, w_{ñ_q})] → 0` as `q → ∞` (`ñ_q = ñ_q(χ)`, `B_a = b_0`), for `P_σ`-almost every `χ ∈ Ũ`. The argument:
`ñ_q ≥ q → ∞`, `S^{ñ_q} χ ∈ Ũ ⊆ U` gives `‖y_0(S^{ñ_q} χ)‖₁ ≤ R_0` so `w_{ñ_q}/ñ_q → c u_J` (as for the asymptotics of `w_{n_m}`); the shape theorem
gives `T_ω(w_0, w) = μ(w - w_0) + o(|w|)` and the canonical-family theorem gives `B_a^ω(w_0, w) = a(w - w_0) + o(|w|)`, so the quotient tends
to `c(μ(u_J) - a(u_J)) = 0` since `a(u_J) = μ(u_J)`. The inputs are the shape theorem (`hμ`, with the countably
many base points `w_0 ∈ ℤ²` handled by translation covariance, `passageTime_shift`), `ae_busemann_zero_linear` (`b_0 = B_a`
is linear to `a`; or the canonical-family theorem for `Ga`, `hGa`, `BusemannLinearTo`, with `B_a(w_0, w) = B_a(0, w) - B_a(0, w_0)`),
`gapDirection_apply_eq`, the absolute continuity of the environment marginal `π_Ω # P_+ ≪ P` (to pass from the almost sure statements), and
`returnIndex_crossSection` (the return indices of `Ũ ⊆ U` are among the `n_m` of `U`) to transfer the asymptotics of `w_{n_m}` to `ñ_q`. -/
theorem tendsto_defect_div_returnIndex (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) (hR₀ : 0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀)) :
    ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀ →
      Tendsto (fun q : ℕ => ((returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ (q : ℤ) : ℤ) : ℝ)⁻¹ *
          ((passageTime ξ.ω (wPos D G σ ξ 0) (wPos D G σ ξ (returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ (q : ℤ))) : ℝ) -
            D.b ξ.ω 0 (wPos D G σ ξ 0) (wPos D G σ ξ (returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ (q : ℤ))))) atTop (𝓝 0) := by
  exact tendsto_defect_div_returnIndex_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀ hR₀

/-- **The defect vanishes:** `E_{P_Ũ}[D_Ũ | 𝓘_{S_Ũ}] = 0` `P_Ũ`-almost surely, hence `D_Ũ = 0` `P_Ũ`-almost surely. The argument:
`(Ũ, S_Ũ, P_Ũ)` is a measure-preserving system with `D_Ũ ∈ L¹` and `r_Ũ ∈ L¹`; Birkhoff's theorem gives
`q⁻¹ ñ_q → E[r_Ũ | 𝓘] < ∞` and `q⁻¹ ∑_{i<q} D_Ũ(S_Ũ^i χ) → E[D_Ũ | 𝓘]` almost surely, and by the telescoping identity and the vanishing of the asymptotic defect `q⁻¹ ∑_{i<q} D_Ũ(S_Ũ^i χ) =
(ñ_q/q) · ñ_q⁻¹ [T - B_a] → E[r_Ũ | 𝓘] · 0 = 0`; then `E[D_Ũ] = E[E[D_Ũ | 𝓘]] = 0` with `D_Ũ ≥ 0` forces `D_Ũ = 0` almost surely. -/
theorem recordDefect_ae_eq_zero (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) (hR₀ : 0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀)) :
    ((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀])[recordDefect D G Gm Ga Gb Ω u σ R₀ | MeasurableSpace.invariants (inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))] =ᵐ[(sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀]] 0 ∧
      ∀ᵐ ξ ∂((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀]), recordDefect D G Gm Ga Gb Ω u σ R₀ ξ = 0 := by
  exact recordDefect_ae_eq_zero_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀ hR₀

/-- **Zero-defect edges.** For
`P_Ũ`-almost every `χ`, `Δ_a(ℓ_k(χ), ℓ_{k+1}(χ); ω) = 0`, i.e. `ω_{ℓ_kℓ_{k+1}} = B_a^ω(ℓ_k, ℓ_{k+1})`, for every `k ≥ 0`. The
argument: `D_Ũ = 0` almost surely and `S_Ũ` preserves `P_Ũ`, so `D_Ũ(S_Ũ^i χ) = 0` for all `i ≥ 0` at almost
every `χ`; by the telescoping identity `∑_{k<K̃_q} Δ_a(ℓ_k, ℓ_{k+1}) = 0` for every `q`, and `Δ_a ≥ 0` with `K̃_q ≥ q → ∞` gives
`Δ_a(ℓ_k, ℓ_{k+1}) = 0` for every `k`. -/
theorem edgeDefect_lineVertex_eq_zero (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) (hR₀ : 0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀)) :
    ∀ᵐ ξ ∂((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀]), ∀ k : ℕ,
      edgeDefect D ξ.ω (lineVertex D G σ ξ k) (lineVertex D G σ ξ (k + 1)) (fieldRay_adj G ξ.ω (sideTime D ξ σ) (wPos D G σ ξ 0) k) = 0 := by
  exact edgeDefect_lineVertex_eq_zero_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀ hR₀

/-- **A zero-defect edge is the
first step of `G_a`.** Almost surely in `ω`, for every lattice edge `(x, y)` with `Δ_a(x, y; ω) = ω_{xy} - B_a^ω(x, y) = 0`:
`G_a(x; ω) = (x)` followed by `G_a(y; ω)`, i.e. `G_a(x; ω)_1 = y` and `G_a(x; ω)_{j+1} = G_a(y; ω)_j` for all `j`. The
argument: `y` is a tight successor of the Busemann function `B_a = b_0` of the coalescing family `G_a` (`IsTightSuccessor`), and
the tight successors of the common Busemann function of a coalescing family are exactly the first steps of the family, which is
compatible (`coalescing_family_busemann`, on the metric event, `VariationPath` for `b_0 = B_a`). -/
theorem Ga_eq_cons_of_edgeDefect_eq_zero (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a : Plane →L[ℝ] ℝ} {Ga Gb : Config → Vertex → Ray} (hGa : IsCanonicalFamily P Ga a)
    {D : VarData} (hD : IsVarParam P Ga Gb D) :
    ∀ᵐ ω ∂P, ∀ (x y : Vertex) (h : grid.Adj x y), edgeDefect D ω x y h = 0 →
      Ga ω x 1 = y ∧ ∀ j : ℕ, Ga ω y j = Ga ω x (j + 1) := by
  exact Ga_eq_cons_of_edgeDefect_eq_zero_route P hP hGa hD

/-- **The forward ray from `ℓ_0(χ)` is
`G_a`.** For `P_Ũ`-almost every `χ`, `ℓ_k(χ) = G_a(ℓ_0(χ); ω)_k` for every `k ≥ 0`, i.e. `γ_{u_σ(ω)}(ℓ_0(χ); ω) = G_a(ℓ_0(χ); ω)`.
The argument: every edge `(ℓ_k, ℓ_{k+1})` has zero defect, so by the previous lemma (at `P_Ũ`-almost every `χ`, via `π_Ω # P_+ ≪ P`)
`G_a(ℓ_k) = (ℓ_k)` followed by `G_a(ℓ_{k+1})`; induction on `k` (`G_a(ℓ_j)_k = ℓ_{j+k}` for all `j`) gives the claim. -/
theorem lineVertex_eq_Ga (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) (hR₀ : 0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀)) :
    ∀ᵐ ξ ∂((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀]), ∀ k : ℕ, lineVertex D G σ ξ k = Ga ξ.ω (wPos D G σ ξ 0) k := by
  exact lineVertex_eq_Ga_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀ hR₀

/-- **The end order contradiction.**
For `P_+`-almost every `χ ∈ Σ_good^+`, no ray of the canonical family `G_a` has the end of `g_0^σ(χ)` (`σ = ±`), i.e. `G_a(x; ω)`
and `g_0^σ(χ)` do not coalesce for any root `x`. The argument: `Σ_good^+` gives `end(G_a) ≺ e^+(χ) ≺ e^-(χ)` in the cut
order (`EndsCCW (G_a 0) (g_0^σ) (G_b 0)`, so `end(G_a) ≠ e^σ(χ)`), the rays `G_a(x; ω)` all coalesce with `G_a(0; ω)` almost surely (`hGa`,
transferred to `P_+` by absolute continuity of the environment marginal), and `EndsCCW` is not satisfied by two coalescing rays. -/
theorem not_coalesce_Ga_sideRay (P : Measure Config) [IsProbabilityMeasure P] (_hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (_hGm : IsCanonicalFamily P Gm (-a)) (_hGa : IsCanonicalFamily P Ga a)
    (_hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (_hD : IsVarParam P Ga Gb D) {G : ContourField}
    (_hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (_hμ : IsShapeNorm P μ) {u : Plane} (_hu : IsGapDirection μ a b u) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ξ ∈ goodSet D G Gm Ga Gb Ω u → ∀ (σ : Bool) (x : Vertex),
      ¬ Coalesce (Ga ξ.ω x) (sideRay D G ξ σ 0) := by
  exact not_coalesce_Ga_sideRay_route P hΩ u

end AhlbergHoffman.A2.PartE
