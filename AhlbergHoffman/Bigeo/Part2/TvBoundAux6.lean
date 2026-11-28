/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.TvBoundAux2
public import AhlbergHoffman.Bigeo.Part2.TvBoundAux3
public import AhlbergHoffman.Bigeo.Part2.TvBoundAux4

/-!
# Absolute continuity of the individual and union perturbations

The one-coordinate law and the finite-product density identity give absolute continuity.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

theorem tv_upper_mass_ne_zero (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    {a b : ℝ≥0} (hab : IsUsableThresholds ν a b) : ν (Ici b) ≠ 0 := by
  have hlt : ν (Iio b) < 1 := hab.2.2.trans (by norm_num)
  have hp : 0 < ν (Ici b) := by
    rw [← compl_Iio, measure_compl measurableSet_Iio (measure_ne_top _ _)]
    exact tsub_pos_iff_lt.2 (by simpa only [measure_univ] using hlt)
  exact ne_of_gt hp

theorem tv_density_integral (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (a b : ℝ≥0) (hb : ν (Ici b) ≠ 0) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∫⁻ t, tv_density ν a b c t ∂ν = 1 := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]; norm_num⟩
  have : IsProbabilityMeasure (cond ν (Ici b)) := cond_isProbabilityMeasure hb
  have h := congrArg (fun m : Measure ℝ≥0 => m univ) (tv_map_raise ν a b hb c hc0 hc1)
  rw [Measure.map_apply (tv_raise_measurable a c) MeasurableSet.univ, preimage_univ,
    measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  exact h.symm

open Classical in
theorem tv_coordinate_law {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}
    (S : PertSetup μ D₀) (P : Measure Config) [IsProbabilityMeasure P]
    (hab : IsUsableThresholds (edgeLaw P) S.a₀ S.b₀) (hη : 0 < S.η)
    (hδ : S.δ 0 ≤ S.pa P / 2) (A : Set Edge) (e : Edge) :
    (tripleFactor P S.b₀).map (tv_coordinate S P A e) =
      if e ∈ A then (edgeLaw P).withDensity
        (tv_density (edgeLaw P) S.a₀ S.b₀ (S.δ (S.height e) / S.pa P)) else edgeLaw P := by
  classical
  have := tv_edgeLaw_probability P
  have hb := tv_upper_mass_ne_zero (edgeLaw P) hab
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]; norm_num⟩
  have : IsProbabilityMeasure (cond (edgeLaw P) (Ici S.b₀)) := cond_isProbabilityMeasure hb
  by_cases he : e ∈ A
  · rw [ite_eq_left he]
    have hm : tv_coordinate S P A e = tv_raise S.a₀ (S.δ (S.height e) / S.pa P) := by
      funext t
      simp only [tv_coordinate, he, ite_true, tv_raise]
    rw [hm, tripleFactor]
    have hc := tv_raise_probability_bounds S P hab hη hδ (S.height e)
    exact tv_map_raise _ _ _ hb _ hc.1 (hc.2.trans (by norm_num))
  · rw [ite_eq_right he]
    have hm : tv_coordinate S P A e = Prod.fst := by
      funext t
      simp only [tv_coordinate, he, ite_false]
    rw [hm, tripleFactor, Measure.map_fst_prod, measure_univ, one_smul]

/-- Exact density for any finite deterministic modification set. -/
theorem tv_finite_coordinate_density {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}
    (S : PertSetup μ D₀) (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (hab : IsUsableThresholds (edgeLaw P) S.a₀ S.b₀) (hη : 0 < S.η)
    (hδ : S.δ 0 ≤ S.pa P / 2) (Q : Measure TripleConfig) (hQ : IsTripleLaw P S.b₀ Q)
    (A : Finset Edge) :
    Q.map (fun ω e => tv_coordinate S P (A : Set Edge) e (ω e)) =
      P.withDensity (fun ω => ∏ e ∈ A,
        tv_density (edgeLaw P) S.a₀ S.b₀ (S.δ (S.height e) / S.pa P) (ω e)) := by
  classical
  have := tv_edgeLaw_probability P
  have := tv_factor_probability P S.b₀ Q hQ
  rw [tv_triple_eq_infinitePi P S.b₀ Q hQ,
    Measure.infinitePi_map_pi _ (tv_coordinate_measurable S P _)]
  simp_rw [tv_coordinate_law S P hab hη hδ]
  have hn (e : Edge) : ∫⁻ t,
      tv_density (edgeLaw P) S.a₀ S.b₀ (S.δ (S.height e) / S.pa P) t ∂edgeLaw P = 1 := by
    have hc := tv_raise_probability_bounds S P hab hη hδ (S.height e)
    exact tv_density_integral _ _ _ (tv_upper_mass_ne_zero _ hab) _ hc.1
      (hc.2.trans (by norm_num))
  have hd := tv_finite_withDensity (edgeLaw P) A
    (fun e => tv_density (edgeLaw P) S.a₀ S.b₀ (S.δ (S.height e) / S.pa P))
    (fun _ => tv_density_measurable _ _ _ _) hn
  rw [← tv_eq_infinitePi P hP] at hd
  convert hd using 2
  funext e
  by_cases he : e ∈ A
  · rw [ite_eq_left he, ite_eq_left (show e ∈ (A : Set Edge) from he)]
  · rw [ite_eq_right he, ite_eq_right (show e ∉ (A : Set Edge) from he)]

theorem tv_env_absolutelyContinuous {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}
    (S : PertSetup μ D₀) (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (hab : IsUsableThresholds (edgeLaw P) S.a₀ S.b₀) (hη : 0 < S.η)
    (hδ : S.δ 0 ≤ S.pa P / 2) (Q : Measure TripleConfig) (hQ : IsTripleLaw P S.b₀ Q)
    (k : ℤ) (R : ℕ) : Q.map (S.env P k R) ≪ P := by
  classical
  have hA := tv_region_finite S k R
  have hd := tv_finite_coordinate_density S P hP hab hη hδ Q hQ hA.toFinset
  rw [hA.coe_toFinset, ← tv_env_coordinate] at hd
  rw [hd]
  exact withDensity_absolutelyContinuous _ _

theorem tv_union_absolutelyContinuous {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}
    (S : PertSetup μ D₀) (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (hab : IsUsableThresholds (edgeLaw P) S.a₀ S.b₀) (hη : 0 < S.η)
    (hδ : S.δ 0 ≤ S.pa P / 2) (Q : Measure TripleConfig) (hQ : IsTripleLaw P S.b₀ Q)
    (k y : ℤ) (R : ℕ) : Q.map (S.unionEnv P k y R) ≪ P := by
  classical
  have hA := tv_union_region_finite S k y R
  have hd := tv_finite_coordinate_density S P hP hab hη hδ Q hQ hA.toFinset
  rw [hA.coe_toFinset, ← tv_union_coordinate] at hd
  rw [hd]
  exact withDensity_absolutelyContinuous _ _

end AhlbergHoffman.Bigeo.Part2
