/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Infra.BoxWeight.Basic
public import AhlbergHoffman.A2.PartE.Infra.CurrentFibre
public import AhlbergHoffman.A2.PartE.Route.CrossMeasurable
public import AhlbergHoffman.A2.PartE.Route.DriftBox

/-!
# The `L¹` input of the last step: integrable passage times

* `integrable_passageTime_plusMeasure_route`: `χ ↦ T_ω(0, x)` is `P_+`-integrable for every vertex `x`
  (fibre bound `≤ 4 W_{K_1}`, `W_{K_1}, T(0, x) ∈ L²(P)` and Cauchy-Schwarz).
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-! ### Integrable passage times -/

/-- Integrability on `M` passes to the conditional measure `P_+ = M(· | Σ_cross^+)`. -/
private theorem recordInt_integrable_plusMeasure {P : Measure Config} {D : VarData} {Ω : Set Config}
    {u : Plane} {F : CrossState D → ℝ} (h : Integrable F (crossMeasure P D Ω)) :
    Integrable F (plusMeasure P D Ω u) := by
  unfold plusMeasure ProbabilityTheory.cond
  by_cases h0 : crossMeasure P D Ω (plusSet D Ω u) = 0
  · rw [Measure.restrict_eq_zero.2 h0, smul_zero]
    exact integrable_zero_measure
  · exact (h.mono_measure Measure.restrict_le_self).smul_measure (ENNReal.inv_ne_top.2 h0)

/-- `T_ω(0, x) ∈ L²(P)` under A2 (ii): `0 ≤ T(0, x) ≤ W_{K_R}` for `x ∈ K_R`. -/
private theorem recordInt_memLp_two_passageTime {P : Measure Config} [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (x : Vertex) :
    MemLp (fun ω : Config => (passageTime ω 0 x : ℝ)) 2 P := by
  have hx : max |x.1| |x.2| ≤ (((max |x.1| |x.2|).toNat : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg (le_max_of_le_left (abs_nonneg _))]
  refine (memLp_two_edgeBoxWeight hP (max |x.1| |x.2|).toNat).mono'
    (Shape.measurable_passageTime_real 0 x).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
  exact passageTime_le_edgeBoxWeight (by simp) hx

/-- **Integrability of passage times over the crossing system.** For every vertex `x`, `χ ↦ T_ω(0, x)` is `P_+`-integrable. The
argument: the fibre of `M` over `ω` has mass `≤ 4 W_{K_1}(ω)` in the cell form, `W_{K_R} = boxWeight`, so `∫ T_ω(0, x) dM ≤ 4 E[T(0, x) W_{K_1}] ≤ 4 ‖T(0, x)‖₂ ‖W_{K_1}‖₂ < ∞`
by Cauchy-Schwarz and assumption A2 (ii) (`T(0, x) ≤ W_{K_R}` for `x ∈ K_R`, a monotone staircase path), and
`P_+ ≤ M/M(Σ_cross^+)`. The inputs are `map_env_crossMeasure_le`, `memLp_two_boxWeight`, and the fact that `P_+` is a probability measure. -/
theorem integrable_passageTime_plusMeasure_route (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {Ga Gb : Config → Vertex → Ray} {D : VarData} (hD : IsVarParam P Ga Gb D)
    {Ω : Set Config} {u : Plane} (x : Vertex) :
    Integrable (fun ξ : CrossState D => (passageTime ξ.ω 0 x : ℝ)) (plusMeasure P D Ω u) := by
  have hW1 : MemLp (fun ω => 4 * boxWeight ω 1) 2 P :=
    (memLp_two_boxWeight_route P hP 1).const_mul 4
  have hW0 : (0 : Config → ℝ) ≤ fun ω => 4 * boxWeight ω 1 := fun ω => by
    have : 0 ≤ boxWeight ω 1 := by
      rw [driftBox_boxWeight_eq_edgeBoxWeight, edgeBoxWeight_eq_sum]
      exact Finset.sum_nonneg fun e _ => NNReal.coe_nonneg _
    exact mul_nonneg (by norm_num) this
  have hfib : (crossMeasure P D Ω).map (fun ξ : CrossState D => ξ.ω) ≤
      (1 : ℝ≥0∞) • P.withDensity (fun ω => ENNReal.ofReal (4 * boxWeight ω 1)) := by
    rw [one_smul]
    exact map_env_crossMeasure_le_route P hD
  exact recordInt_integrable_plusMeasure
    (integrable_comp_of_fibre_bound (π := fun ξ : CrossState D => ξ.ω) (crossMeas_measurable_ω D)
      ENNReal.one_ne_top hW1 (recordInt_memLp_two_passageTime hP x) hW0 hfib)

end AhlbergHoffman.A2.PartE
