/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.TvBoundAux8
public import AhlbergHoffman.Bigeo.Part2.TvBoundAux9
public import AhlbergHoffman.Bigeo.Part2.TvBoundAux10

/-!
# Assembly of the uniform change of law
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

theorem tv_bound_main (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀) (H₀ : ℕ)
    (a₀ b₀ : ℝ≥0) (hab : IsUsableThresholds (edgeLaw P) a₀ b₀) (Q : Measure TripleConfig)
    (hQ : IsTripleLaw P b₀ Q) :
    ∃ C : ℝ, ∀ S : PertSetup μ D₀, S.J = J → S.H₀ = H₀ → S.a₀ = a₀ → S.b₀ = b₀ → 0 < S.η →
      S.δ 0 ≤ S.pa P / 2 →
      (∀ (k : ℤ) (R : ℕ), Q.map (S.env P k R) ≪ P ∧
        ∫⁻ ω, (Q.map (S.env P k R)).rnDeriv P ω ^ 2 ∂P ≤ ENNReal.ofReal (Real.exp (C * S.η ^ 2)) ∧
        ∀ A : Set Config, MeasurableSet A →
          |(Q (S.env P k R ⁻¹' A)).toReal - (P A).toReal| ≤
            Real.sqrt (Real.exp (C * S.η ^ 2) - 1) / 2) ∧
      ∀ (k y : ℤ) (R : ℕ), Q.map (S.unionEnv P k y R) ≪ P := by
  classical
  refine ⟨(1 / (edgeLaw P (Iic a₀)).toReal + 1 / (edgeLaw P (Ici b₀)).toReal) *
    ((40 + 16 / J.s) * ∑' n : ℕ, ((n : ℝ) + H₀ + 1) /
      (((n : ℝ) + 2) ^ 2 * Real.log ((n : ℝ) + 2) ^ 2)), ?_⟩
  intro S hJ hH ha hb hη hδ
  subst hJ hH ha hb
  have := tv_triple_probability P S.b₀ Q hQ
  refine ⟨fun k R => ?_, fun k y R => tv_union_absolutelyContinuous S P hP hab hη hδ Q hQ k y R⟩
  have hpa : S.pa P = (edgeLaw P (Iic S.a₀)).toReal := rfl
  have hpb : S.pb P = (edgeLaw P (Ici S.b₀)).toReal := rfl
  have hc : 0 ≤ 1 / S.pa P + 1 / S.pb P := by
    rw [hpa, hpb]; positivity
  have h2 : ∫⁻ ω, (Q.map (S.env P k R)).rnDeriv P ω ^ 2 ∂P ≤ ENNReal.ofReal (Real.exp
      ((1 / (edgeLaw P (Iic S.a₀)).toReal + 1 / (edgeLaw P (Ici S.b₀)).toReal) *
        ((40 + 16 / S.J.s) * ∑' n : ℕ, ((n : ℝ) + S.H₀ + 1) /
          (((n : ℝ) + 2) ^ 2 * Real.log ((n : ℝ) + 2) ^ 2)) * S.η ^ 2)) := by
    refine (tv_env_second_moment_le S P hP hab hη hδ Q hQ k R).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have := tv_height_sum_le S k R
    rw [← hpa, ← hpb, mul_assoc]
    exact mul_le_mul_of_nonneg_left this hc
  refine ⟨tv_env_absolutelyContinuous S P hP hab hη hδ Q hQ k R, h2, fun A hA => ?_⟩
  have hmeas : Measurable (S.env P k R) := by
    rw [tv_env_coordinate]
    exact measurable_pi_iff.2 fun e => (tv_coordinate_measurable S P _ e).comp
      (measurable_pi_apply e)
  have hprob : IsProbabilityMeasure (Q.map (S.env P k R)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
  rw [← Measure.map_apply hmeas hA]
  exact tv_abs_sub_le P _ (tv_env_absolutelyContinuous S P hP hab hη hδ Q hQ k R) _ h2 A hA

end AhlbergHoffman.Bigeo.Part2
