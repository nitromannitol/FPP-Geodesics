/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.TvBoundAux6
public import AhlbergHoffman.Bigeo.Part2.TvBoundAux7
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# The exact finite product formula for the second moment
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

theorem tv_edge_second_moment {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}
    (S : PertSetup μ D₀) (P : Measure Config) [IsProbabilityMeasure P]
    (hab : IsUsableThresholds (edgeLaw P) S.a₀ S.b₀) (hη : 0 < S.η)
    (hδ : S.δ 0 ≤ S.pa P / 2) (e : Edge) :
    (∫⁻ t, tv_density (edgeLaw P) S.a₀ S.b₀ (S.δ (S.height e) / S.pa P) t ^ 2 ∂edgeLaw P) =
      ENNReal.ofReal (1 + (1 / S.pa P + 1 / S.pb P) * S.δ (S.height e) ^ 2) := by
  have := tv_edgeLaw_probability P
  have hc := tv_raise_probability_bounds S P hab hη hδ (S.height e)
  rw [tv_density_second_moment _ _ _ hab.1 (tv_upper_mass_ne_zero _ hab) _ hc.1
    (hc.2.trans (by norm_num))]
  congr 1
  change 1 + (S.δ (S.height e) / S.pa P) ^ 2 * (S.pa P + S.pa P ^ 2 / S.pb P) = _
  have hpa : S.pa P ≠ 0 := ne_of_gt
    (ENNReal.toReal_pos (ne_of_gt hab.2.1) (measure_ne_top _ _))
  have hpb : S.pb P ≠ 0 := ne_of_gt
    (ENNReal.toReal_pos (tv_upper_mass_ne_zero _ hab) (measure_ne_top _ _))
  field_simp

theorem tv_env_second_moment {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}
    (S : PertSetup μ D₀) (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (hab : IsUsableThresholds (edgeLaw P) S.a₀ S.b₀) (hη : 0 < S.η)
    (hδ : S.δ 0 ≤ S.pa P / 2) (Q : Measure TripleConfig) (hQ : IsTripleLaw P S.b₀ Q)
    (k : ℤ) (R : ℕ) :
    (∫⁻ ω, (Q.map (S.env P k R)).rnDeriv P ω ^ 2 ∂P) =
      ∏ e ∈ (tv_region_finite S k R).toFinset,
        ENNReal.ofReal (1 + (1 / S.pa P + 1 / S.pb P) * S.δ (S.height e) ^ 2) := by
  classical
  have := tv_edgeLaw_probability P
  let A := (tv_region_finite S k R).toFinset
  let f := fun e => tv_density (edgeLaw P) S.a₀ S.b₀ (S.δ (S.height e) / S.pa P)
  have hf (e : Edge) : Measurable (f e) := tv_density_measurable _ _ _ _
  have hd := tv_finite_coordinate_density S P hP hab hη hδ Q hQ A
  rw [show (A : Set Edge) = S.region k R from (tv_region_finite S k R).coe_toFinset,
    ← tv_env_coordinate] at hd
  have hL : Measurable (fun ω : Config => ∏ e ∈ A, f e (ω e)) :=
    Finset.measurable_prod A fun e _ => (hf e).comp (measurable_pi_apply e)
  have hr : (Q.map (S.env P k R)).rnDeriv P =ᵐ[P] fun ω => ∏ e ∈ A, f e (ω e) := by
    rw [hd]
    exact Measure.rnDeriv_withDensity P hL
  calc
    _ = ∫⁻ ω, (∏ e ∈ A, f e (ω e)) ^ 2 ∂P := lintegral_congr_ae (hr.fun_comp (fun x => x ^ 2))
    _ = ∫⁻ ω, ∏ e ∈ A, f e (ω e) ^ 2 ∂P := by simp only [Finset.prod_pow]
    _ = ∏ e ∈ A, ∫⁻ t, f e t ^ 2 ∂edgeLaw P := by
      conv_lhs => rw [tv_eq_infinitePi P hP]
      exact tv_lintegral_product (edgeLaw P) A (fun e t => f e t ^ 2)
        (fun e => (hf e).pow_const 2)
    _ = _ := Finset.prod_congr rfl fun e _ => tv_edge_second_moment S P hab hη hδ e

/-- The second moment is bounded exponentially in the finite sum of squared increments. -/
theorem tv_env_second_moment_le {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}
    (S : PertSetup μ D₀) (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (hab : IsUsableThresholds (edgeLaw P) S.a₀ S.b₀) (hη : 0 < S.η)
    (hδ : S.δ 0 ≤ S.pa P / 2) (Q : Measure TripleConfig) (hQ : IsTripleLaw P S.b₀ Q)
    (k : ℤ) (R : ℕ) :
    (∫⁻ ω, (Q.map (S.env P k R)).rnDeriv P ω ^ 2 ∂P) ≤
      ENNReal.ofReal (Real.exp ((1 / S.pa P + 1 / S.pb P) *
        ∑ e ∈ (tv_region_finite S k R).toFinset, S.δ (S.height e) ^ 2)) := by
  rw [tv_env_second_moment S P hP hab hη hδ Q hQ k R]
  calc
    _ ≤ ∏ e ∈ (tv_region_finite S k R).toFinset,
        ENNReal.ofReal (Real.exp ((1 / S.pa P + 1 / S.pb P) * S.δ (S.height e) ^ 2)) := by
      apply Finset.prod_le_prod
      intro e _
      apply ENNReal.ofReal_le_ofReal
      simpa only [add_comm] using Real.add_one_le_exp
        ((1 / S.pa P + 1 / S.pb P) * S.δ (S.height e) ^ 2)
    _ = _ := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),
        ← Real.exp_sum, ← Finset.mul_sum]

end AhlbergHoffman.Bigeo.Part2
