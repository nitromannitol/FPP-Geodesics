/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Infra.Atkinson.Core
public import AhlbergHoffman.A2.PartE.Route.AtkinsonAe
public import AhlbergHoffman.A2.PartE.Route.CrossMeasurable
public import AhlbergHoffman.A2.PartE.Route.CrossOrbit
public import AhlbergHoffman.A2.PartE.Route.DriftBox
public import AhlbergHoffman.A2.PartE.Route.DriftChord
public import AhlbergHoffman.A2.PartE.Route.DriftSum
public import AhlbergHoffman.A2.PartE.Route.PlusMeasure
public import AhlbergHoffman.A2.Shape.Basic
public import AhlbergHoffman.Infra.Shape.Radial

/-!
# The sets `U_M^0`, zero conditional drift and the recurrent bound

Second step of the gap-emptiness theorem. Some inputs are explicit hypotheses of the `_route_of_…` forms below
(`hgood`, `hgoodAe`, `hsum`, `hdiv`).

* `measurableSet_boundedSet_and_iUnion_route_of_goodSet`: `U_M^0 = Σ_good^+ ∩ {T_ω(x̃_0^-, x̃_0^+) ≤ M}`
  is Borel because `Σ_good^+` is (hypothesis `hgood`) and `χ ↦ T_ω(x̃_0^-, x̃_0^+)` is Borel (`ω ↦ T_ω(x, y)` is
  measurable and `x̃_0^∓` have countable range); they exhaust `Σ_good^+` because a real number is at most an
  integer.
* `condExp_driftObservable_eq_zero_route_of_driftSum`: the Birkhoff averages of `f` along `S⁻¹` are
  `N⁻¹ S_N^{(-)}` (hypothesis `hsum`) and tend to `0` (hypothesis `hdiv`), hence so does the conditional expectation on the invariant
  σ-algebra (Birkhoff's theorem for `S⁻¹` under `P_+`).
* `ae_frequently_boundedSet_abs_sum_lt_route_of_inputs`: induced Atkinson recurrence (for `T = S⁻¹`, `R = S`) with
  `f`, `U = U_M^0` and `ε = 1`, for every `M`; the orbit bookkeeping for backward iterates and `T_{θ_z ω}(x - z, y - z) =
  T_ω(x, y)` turn `S^{-N} χ ∈ U_M^0` into `T_ω(x̃_{-N}^-, x̃_{-N}^+) ≤ M`.
* `ae_recurrent_bound_route_of_frequently`: the previous item and the chord bound (`abs_recurrent_bound_le_route`).
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-! ### The sets `U_M^0` -/

section Bounded

variable {P : Measure Config} {Ga Gb : Config → Vertex → Ray} {D : VarData}

/-- The passage time `χ ↦ T_ω(x̃_0^-, x̃_0^+)` is Borel on the crossing states. -/
private theorem driftRecurrent_measurable_passageTime (hD : IsVarParam P Ga Gb D) :
    Measurable (fun ξ : CrossState D => (passageTime ξ.ω (xMinus D ξ 0) (xPlus D ξ 0) : ℝ)) := by
  have hm : Measurable (fun z : Config × ((ℤ × ℤ) × (ℤ × ℤ)) =>
      (passageTime z.1 z.2.1 z.2.2 : ℝ)) :=
    measurable_from_prod_countable_left fun p => Shape.measurable_passageTime_real p.1 p.2
  exact hm.comp ((crossMeas_measurable_ω D).prodMk
    ((crossMeas_measurable_xMinus hD 0).prodMk (crossMeas_measurable_xPlus hD 0)))

end Bounded

/-- The sets `U_M^0 = {χ ∈ Σ_good^+ : T_ω(x̃_0^-, x̃_0^+) ≤ M}` are Borel and
exhaust `Σ_good^+`, given the Borel measurability of `Σ_good^+` as the hypothesis `hgood`. -/
theorem measurableSet_boundedSet_and_iUnion_route_of_goodSet (P : Measure Config) [IsProbabilityMeasure P]
    {Gm Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    {Ω : Set Config}
    {u : Plane}
    (hgood : MeasurableSet (goodSet D G Gm Ga Gb Ω u)) :
    (∀ M : ℕ, MeasurableSet (boundedSet D G Gm Ga Gb Ω u M)) ∧
      ⋃ M : ℕ, boundedSet D G Gm Ga Gb Ω u M = goodSet D G Gm Ga Gb Ω u := by
  have hT := driftRecurrent_measurable_passageTime hD
  refine ⟨fun M => ?_, ?_⟩
  · have : boundedSet D G Gm Ga Gb Ω u M = goodSet D G Gm Ga Gb Ω u ∩
        {ξ : CrossState D | (passageTime ξ.ω (xMinus D ξ 0) (xPlus D ξ 0) : ℝ) ≤ M} := rfl
    rw [this]
    exact hgood.inter (measurableSet_le hT measurable_const)
  · refine subset_antisymm (iUnion_subset fun M ξ hξ => hξ.1) fun ξ hξ => ?_
    obtain ⟨M, hM⟩ := exists_nat_ge (passageTime ξ.ω (xMinus D ξ 0) (xPlus D ξ 0) : ℝ)
    exact mem_iUnion.2 ⟨M, hξ, hM⟩

/-! ### Zero conditional drift -/

/-- **Zero conditional drift** `E_{P_+}[f | 𝓘_{S⁻¹}] = 0`, with the telescoping of the backward
Birkhoff sums (`hsum`) and `N⁻¹ S_N^{(-)} → 0` (`hdiv`) as hypotheses. -/
theorem condExp_driftObservable_eq_zero_route_of_driftSum (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u)
    (hsum : ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∀ N : ℕ,
      ∑ j ∈ Finset.range N, driftObservable D ((crossBack D)^[j] ξ) =
        D.b ξ.ω (sideTime D ξ false) (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ))) -
          D.b ξ.ω 0 (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ))))
    (hdiv : ∀ᵐ ξ ∂(plusMeasure P D Ω u), Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
      (D.b ξ.ω (sideTime D ξ false) (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ))) -
        D.b ξ.ω 0 (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ))))) atTop (𝓝 0)) :
    (plusMeasure P D Ω u)[driftObservable D | MeasurableSpace.invariants (crossBack D)] =ᵐ[plusMeasure P D Ω u]
      0 := by
  have : IsProbabilityMeasure (plusMeasure P D Ω u) :=
    isProbabilityMeasure_plusMeasure_route P hP hab hGa hGb hD hΩ hμ hu
  obtain ⟨-, hB⟩ := measurePreserving_crossStep_plus_route P hP hab hGa hGb hD hΩ hμ hu
  have hf := integrable_driftObservable_route (u := u) P hP hD hG hΩ
  refine condExp_invariants_ae_eq_zero_of_tendsto hB hf ?_
  filter_upwards [hsum, hdiv] with ξ hs hd
  refine hd.congr fun N => ?_
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
  rw [hs N]

/-- **Zero conditional drift** (`condExp_driftObservable_eq_zero`) under its route name: the inputs are
`ae_sum_driftObservable_route` and `ae_tendsto_driftSum_div_route` (`Route.DriftSum`). -/
theorem condExp_driftObservable_eq_zero_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    (plusMeasure P D Ω u)[driftObservable D | MeasurableSpace.invariants (crossBack D)] =ᵐ[plusMeasure P D Ω u] 0 :=
  condExp_driftObservable_eq_zero_route_of_driftSum P hP hab hGa hGb hD hG hΩ hμ hu
    (ae_sum_driftObservable_route P hP hD hΩ)
    (ae_tendsto_driftSum_div_route P hP hab hGa hGb hD hΩ hμ hu)

/-! ### The application of induced Atkinson recurrence -/

/-- **Application of induced Atkinson recurrence**, with the measurability of the
sets `U_M^0` (`hU`), `P_+`-almost sure membership in `Σ_good^+` (`hgoodAe`), the telescoping of the
backward Birkhoff sums (`hsum`) and the zero conditional drift (`hzero`) as hypotheses: for
`P_+`-almost every `χ` there is an integer `M ≥ 1` and infinitely many `N` with `T_ω(x̃_0^-, x̃_0^+) ≤ M`,
`T_ω(x̃_{-N}^-, x̃_{-N}^+) ≤ M` and `|(B_a - b_{t^+})(x̃_0^-, x̃_{-N}^-)| < 1`. -/
theorem ae_frequently_boundedSet_abs_sum_lt_route_of_inputs (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u)
    (hU : ∀ M : ℕ, MeasurableSet (boundedSet D G Gm Ga Gb Ω u M))
    (hgoodAe : ∀ᵐ ξ ∂(plusMeasure P D Ω u), ξ ∈ goodSet D G Gm Ga Gb Ω u)
    (hsum : ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∀ N : ℕ,
      ∑ j ∈ Finset.range N, driftObservable D ((crossBack D)^[j] ξ) =
        D.b ξ.ω (sideTime D ξ false) (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ))) -
          D.b ξ.ω 0 (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ))))
    (hzero : (plusMeasure P D Ω u)[driftObservable D | MeasurableSpace.invariants (crossBack D)]
      =ᵐ[plusMeasure P D Ω u] 0) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∃ M : ℕ, 1 ≤ M ∧ ∃ᶠ N : ℕ in atTop,
      (passageTime ξ.ω (xMinus D ξ 0) (xPlus D ξ 0) : ℝ) ≤ M ∧
        (passageTime ξ.ω (xMinus D ξ (-(N : ℤ))) (xPlus D ξ (-(N : ℤ))) : ℝ) ≤ M ∧
          |D.b ξ.ω 0 (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ))) -
              D.b ξ.ω (sideTime D ξ false) (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ)))| < 1 := by
  have : IsProbabilityMeasure (plusMeasure P D Ω u) :=
    isProbabilityMeasure_plusMeasure_route P hP hab hGa hGb hD hΩ hμ hu
  obtain ⟨hS, hB⟩ := measurePreserving_crossStep_plus_route P hP hab hGa hGb hD hΩ hμ hu
  have hinv := ae_crossBack_crossStep_plus_route (u := u) P hP hD hΩ
  have hf := integrable_driftObservable_route (u := u) P hP hD hG hΩ
  have horb := ae_crossBack_iterate_orbit_route P hP hD hΩ u
  -- the induced Atkinson recurrence for every `M`
  have hAt : ∀ M : ℕ, ∀ᵐ ξ ∂(plusMeasure P D Ω u), ξ ∈ boundedSet D G Gm Ga Gb Ω u M →
      ∃ᶠ n in atTop, (crossBack D)^[n] ξ ∈ boundedSet D G Gm Ga Gb Ω u M ∧
        |∑ j ∈ Finset.range n, driftObservable D ((crossBack D)^[j] ξ)| < 1 :=
    fun M => ae_induced_atkinson_of_ae_inverse_route hB hS (hinv.mono fun ξ h => h.2)
      (hinv.mono fun ξ h => h.1) hf hzero (hU M) one_pos
  have hAll := ae_all_iff.2 hAt
  filter_upwards [hAll, hgoodAe, hsum, horb] with ξ hξAt hξ hs ho
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge (passageTime ξ.ω (xMinus D ξ 0) (xPlus D ξ 0) : ℝ)
  have hM : ξ ∈ boundedSet D G Gm Ga Gb Ω u (M₀ + 1) :=
    ⟨hξ, hM₀.trans (by exact_mod_cast Nat.le_succ M₀)⟩
  refine ⟨M₀ + 1, Nat.le_add_left 1 M₀, (hξAt (M₀ + 1) hM).mono fun N hN => ⟨hM.2, ?_, ?_⟩⟩
  · -- the orbit bookkeeping
    obtain ⟨-, hω, -, hk⟩ := ho N
    have h2 := hN.1.2
    obtain ⟨h3, h4⟩ := hk 0
    rw [hω, h3, h4, passageTime_latticeShift, sub_add_cancel, sub_add_cancel, zero_sub] at h2
    exact h2
  · have h1 := hN.2
    rw [hs N] at h1
    rwa [abs_sub_comm]

/-! ### The recurrent bound -/

/-- **The recurrent bound**, with the conclusion of the previous application of induced Atkinson recurrence as the hypothesis `hfreq`:
`|(B_a - b_{t^+})(x̃_0^-, x̃_{-N}^-)| ≤ M₀` and `|(B_a - b_{t^-})(x̃_0^-, x̃_{-N}^+)| ≤ M₀` for infinitely many `N`. -/
theorem ae_recurrent_bound_route_of_frequently (P : Measure Config) [IsProbabilityMeasure P]
    {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {u : Plane}
    (hfreq : ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∃ M : ℕ, 1 ≤ M ∧ ∃ᶠ N : ℕ in atTop,
      (passageTime ξ.ω (xMinus D ξ 0) (xPlus D ξ 0) : ℝ) ≤ M ∧
        (passageTime ξ.ω (xMinus D ξ (-(N : ℤ))) (xPlus D ξ (-(N : ℤ))) : ℝ) ≤ M ∧
          |D.b ξ.ω 0 (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ))) -
              D.b ξ.ω (sideTime D ξ false) (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ)))| < 1) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∃ M₀ : ℝ, ∃ᶠ N : ℕ in atTop,
      |D.b ξ.ω 0 (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ))) -
          D.b ξ.ω (sideTime D ξ false) (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ)))| ≤ M₀ ∧
        |D.b ξ.ω 0 (xMinus D ξ 0) (xPlus D ξ (-(N : ℤ))) -
          D.b ξ.ω (sideTime D ξ true) (xMinus D ξ 0) (xPlus D ξ (-(N : ℤ)))| ≤ M₀ := by
  have hcs : MeasurableSet (crossSet D Ω) := crossMeas_measurableSet_crossSet hD hΩ
  have hcross : ∀ᵐ ξ ∂(crossMeasure P D Ω), ξ ∈ crossSet D Ω := ae_restrict_mem hcs
  have hac : plusMeasure P D Ω u ≪ crossMeasure P D Ω := cond_absolutelyContinuous
  filter_upwards [hac.ae_le hcross, hfreq] with ξ hξ hM
  obtain ⟨M, -, hM⟩ := hM
  refine ⟨4 * (M : ℝ) + 1, hM.mono fun N hN => ?_⟩
  obtain ⟨h0, hN, hdef⟩ := hN
  exact abs_recurrent_bound_le_route P hΩ hξ N h0 hN hdef.le

end AhlbergHoffman.A2.PartE
