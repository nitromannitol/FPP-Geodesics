/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Route.DriftRecurrent
public import AhlbergHoffman.A2.PartE.Route.GoodSetMeasurable
public import AhlbergHoffman.A2.PartE.Route.PocketExit

/-!
# The recurrent bound and the exit from the pocket

The forms in `Route.DriftRecurrent` and `Route.PocketExit` take their inputs as hypotheses. With the Borel
measurability of `Σ_good^+` (`measurableSet_goodSet_route`), the `P_+`-almost sure membership in `Σ_good^+`
(`ae_mem_goodSet_route`), the telescoping of the backward Birkhoff sums (`ae_sum_driftObservable_route`)
and the zero conditional drift (`condExp_driftObservable_eq_zero_route`), they hold as stated:

* `measurableSet_boundedSet_and_iUnion_route`: the sets `U_M^0` are Borel and exhaust `Σ_good^+`;
* `ae_frequently_boundedSet_abs_sum_lt_route`: the application of induced Atkinson recurrence;
* `ae_recurrent_bound_route`: the recurrent bound;
* `plusMeasure_compl_sigmaSet_union_route`: `P_+(Σ_- ∪ Σ_+) = 1`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-- The sets
`U_M^0 = {χ ∈ Σ_good^+ : T_ω(x̃_0^-, x̃_0^+) ≤ M}` are Borel and exhaust `Σ_good^+` (`measurableSet_boundedSet_and_iUnion`). -/
theorem measurableSet_boundedSet_and_iUnion_route (P : Measure Config) [IsProbabilityMeasure P]
    {a b : Plane →L[ℝ] ℝ} {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} {u : Plane} (hu : IsGapDirection μ a b u) :
    (∀ M : ℕ, MeasurableSet (boundedSet D G Gm Ga Gb Ω u M)) ∧
      ⋃ M : ℕ, boundedSet D G Gm Ga Gb Ω u M = goodSet D G Gm Ga Gb Ω u :=
  measurableSet_boundedSet_and_iUnion_route_of_goodSet P hD
    (measurableSet_goodSet_route P hGm hGa hGb hD hG hΩ hu)

/-- For `P_+`-almost every `χ` there is an integer `M ≥ 1` and infinitely many `N` with
`T_ω(x̃_0^-, x̃_0^+) ≤ M`, `T_ω(x̃_{-N}^-, x̃_{-N}^+) ≤ M` and `|(B_a - b_{t^+})(x̃_0^-, x̃_{-N}^-)| < 1`
(`ae_frequently_boundedSet_abs_sum_lt`). -/
theorem ae_frequently_boundedSet_abs_sum_lt_route (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∃ M : ℕ, 1 ≤ M ∧ ∃ᶠ N : ℕ in atTop,
      (passageTime ξ.ω (xMinus D ξ 0) (xPlus D ξ 0) : ℝ) ≤ M ∧
        (passageTime ξ.ω (xMinus D ξ (-(N : ℤ))) (xPlus D ξ (-(N : ℤ))) : ℝ) ≤ M ∧
          |D.b ξ.ω 0 (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ))) -
              D.b ξ.ω (sideTime D ξ false) (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ)))| < 1 :=
  ae_frequently_boundedSet_abs_sum_lt_route_of_inputs P hP hab hGa hGb hD hG hΩ hμ hu
    (measurableSet_boundedSet_and_iUnion_route P hGm hGa hGb hD hG hΩ hu).1
    (ae_mem_goodSet_route P hP hab hGm hGa hGb hD hG hΩ hμ hu)
    (ae_sum_driftObservable_route P hP hD hΩ)
    (condExp_driftObservable_eq_zero_route P hP hab hGa hGb hD hG hΩ hμ hu)

/-- **The recurrent bound** (`ae_recurrent_bound`): `|(B_a - b_{t^+})(x̃_0^-, x̃_{-N}^-)| ≤ M₀` and `|(B_a - b_{t^-})(x̃_0^-, x̃_{-N}^+)| ≤ M₀`
for infinitely many `N`. -/
theorem ae_recurrent_bound_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∃ M₀ : ℝ, ∃ᶠ N : ℕ in atTop,
      |D.b ξ.ω 0 (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ))) -
          D.b ξ.ω (sideTime D ξ false) (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ)))| ≤ M₀ ∧
        |D.b ξ.ω 0 (xMinus D ξ 0) (xPlus D ξ (-(N : ℤ))) -
          D.b ξ.ω (sideTime D ξ true) (xMinus D ξ 0) (xPlus D ξ (-(N : ℤ)))| ≤ M₀ :=
  ae_recurrent_bound_route_of_frequently P hD hΩ
    (ae_frequently_boundedSet_abs_sum_lt_route P hP hab hGm hGa hGb hD hG hΩ hμ hu)

/-- **The pocket exit** (`plusMeasure_compl_sigmaSet_union`): `P_+(Σ_- ∪ Σ_+) = 1`. -/
theorem plusMeasure_compl_sigmaSet_union_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u false ∪ sigmaSet D G Gm Ga Gb Ω u true)ᶜ = 0 :=
  plusMeasure_compl_sigmaSet_union_route_of_good_of_recurrent_bound P hD hΩ
    (ae_mem_goodSet_route P hP hab hGm hGa hGb hD hG hΩ hμ hu)
    (ae_recurrent_bound_route P hP hab hGm hGa hGb hD hG hΩ hμ hu)

end AhlbergHoffman.A2.PartE
