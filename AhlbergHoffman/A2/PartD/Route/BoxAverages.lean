/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.Main.SquareErgodic
public import AhlbergHoffman.A2.Shape.Basic

/-!
# L¹ box averages and independence of shift-invariant labels

The `L¹` form of the square ergodic theorem for bounded observables, and the consequence that a
shift-invariant label is uncorrelated with every bounded observable of the configuration.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartD

open AhlbergHoffman.A2

private theorem boxAvg_measurable {F : Config → ℝ} (hFm : Measurable F) (N : ℕ) :
    Measurable (fun ω : Config => (∑ i ∈ Finset.Icc (-(N : ℤ)) N, ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
      F (latticeShift (i, j) ω)) / (2 * N + 1) ^ 2) := by
  refine Measurable.div_const (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_) _
  exact hFm.comp (measurable_latticeShift (i, j))

private theorem boxAvg_abs_integral_le {P : Measure Config} [IsProbabilityMeasure P] {F : Config → ℝ}
    {C : ℝ} (hFb : ∀ ω, |F ω| ≤ C) : |∫ ω, F ω ∂P| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := P) (f := F) (C := C)
    (Filter.Eventually.of_forall fun ω => by simpa using hFb ω)
  simpa using this

private theorem boxAvg_card (N : ℕ) :
    ∑ _i ∈ Finset.Icc (-(N : ℤ)) N, ∑ _j ∈ Finset.Icc (-(N : ℤ)) N, (1 : ℝ) = (2 * N + 1) ^ 2 := by
  simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
  have : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
  rw [this]; push_cast; ring

private theorem boxAvg_abs_le {F : Config → ℝ} {C : ℝ} (hFb : ∀ ω, |F ω| ≤ C) (N : ℕ) (ω : Config) :
    |(∑ i ∈ Finset.Icc (-(N : ℤ)) N, ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
      F (latticeShift (i, j) ω)) / (2 * N + 1) ^ 2| ≤ C := by
  have hpos : (0 : ℝ) < (2 * N + 1) ^ 2 := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc |∑ i ∈ Finset.Icc (-(N : ℤ)) N, ∑ j ∈ Finset.Icc (-(N : ℤ)) N, F (latticeShift (i, j) ω)|
      ≤ ∑ i ∈ Finset.Icc (-(N : ℤ)) N, ∑ j ∈ Finset.Icc (-(N : ℤ)) N, C := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hFb _)
    _ = C * (2 * N + 1) ^ 2 := by
        rw [← boxAvg_card N, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; simp

theorem tendsto_integral_abs_latticeSquareAverage_sub (P : Measure Config)
    [IsProbabilityMeasure P] (hP : IsTranslationErgodic P) {F : Config → ℝ} (hFm : Measurable F)
    {C : ℝ} (hFb : ∀ ω, |F ω| ≤ C) :
    Tendsto (fun N : ℕ => ∫ ω, |(∑ i ∈ Finset.Icc (-(N : ℤ)) N, ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
      F (latticeShift (i, j) ω)) / (2 * N + 1) ^ 2 - ∫ ω', F ω' ∂P| ∂P) atTop (𝓝 0) := by
  have hF2 : MemLp F 2 P := MemLp.of_bound hFm.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω => by simpa using hFb ω)
  have hae := ae_tendsto_latticeSquareAverage P hP (r := 2) (by norm_num) hF2
  have hEb : |∫ ω', F ω' ∂P| ≤ C := boxAvg_abs_integral_le hFb
  have := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun N : ℕ => fun ω => |(∑ i ∈ Finset.Icc (-(N : ℤ)) N, ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
      F (latticeShift (i, j) ω)) / (2 * N + 1) ^ 2 - ∫ ω', F ω' ∂P|)
    (f := fun _ => (0 : ℝ)) (bound := fun _ => 2 * C)
    (fun N => (continuous_abs.measurable.comp ((boxAvg_measurable hFm N).sub_const _)).aestronglyMeasurable)
    (integrable_const _)
    (fun N => Filter.Eventually.of_forall fun ω => by
      simp only [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (by linarith [boxAvg_abs_le hFb N ω]))
    (hae.mono fun ω h => by
      have := (h.sub_const (∫ ω', F ω' ∂P)).abs
      simpa using this)
  simpa using this

theorem integral_mul_eq_of_shiftInvariant {Y : Type*} [MeasurableSpace Y] (P : Measure Config)
    [IsProbabilityMeasure P] (hP : IsTranslationErgodic P) (ν : Measure (Config × Y))
    [IsProbabilityMeasure ν] (hνP : ν.map Prod.fst = P) (S : ℤ × ℤ → Y → Y)
    (hS : ∀ z, Measurable (S z)) (hν : ∀ z, ν.map (Prod.map (latticeShift z) (S z)) = ν)
    {Ψ : Config × Y → ℝ} (hΨm : Measurable Ψ)
    (hΨ : ∀ z, (fun p : Config × Y => Ψ (latticeShift z p.1, S z p.2)) =ᵐ[ν] Ψ)
    {H : ℝ → ℝ} (hHm : Measurable H) {CH : ℝ} (hHb : ∀ t, |H t| ≤ CH)
    {G : Config → ℝ} (hGm : Measurable G) {CG : ℝ} (hGb : ∀ ω, |G ω| ≤ CG) :
    ∫ p, H (Ψ p) * G p.1 ∂ν = (∫ p, H (Ψ p) ∂ν) * ∫ ω, G ω ∂P := by
  have hTm : ∀ z, Measurable (Prod.map (latticeShift z) (S z) : Config × Y → Config × Y) :=
    fun z => (measurable_latticeShift z).prodMap (hS z)
  set A : ℕ → Config → ℝ := fun N ω => (∑ i ∈ Finset.Icc (-(N : ℤ)) N,
    ∑ j ∈ Finset.Icc (-(N : ℤ)) N, G (latticeShift (i, j) ω)) / (2 * N + 1) ^ 2 with hA
  set E : ℝ := ∫ ω', G ω' ∂P with hE
  have hHΨm : Measurable fun p : Config × Y => H (Ψ p) := hHm.comp hΨm
  have hHΨi : Integrable (fun p : Config × Y => H (Ψ p)) ν :=
    Integrable.of_bound hHΨm.aestronglyMeasurable CH
      (Filter.Eventually.of_forall fun p => by simpa using hHb (Ψ p))
  -- invariance
  have hinv : ∀ z, ∫ p, H (Ψ p) * G p.1 ∂ν = ∫ p, H (Ψ p) * G (latticeShift z p.1) ∂ν := by
    intro z
    have h1 : ∫ p, H (Ψ p) * G p.1 ∂ν
        = ∫ p, H (Ψ (Prod.map (latticeShift z) (S z) p)) * G (latticeShift z p.1) ∂ν := by
      conv_lhs => rw [← hν z]
      rw [integral_map (hTm z).aemeasurable]
      · rfl
      · exact ((hHΨm.mul (hGm.comp measurable_fst)).aestronglyMeasurable).mono_ac
          (by rw [hν z])
    rw [h1]
    refine integral_congr_ae ?_
    filter_upwards [hΨ z] with p hp
    have hp' : Ψ (latticeShift z p.1, S z p.2) = Ψ p := hp
    show H (Ψ (latticeShift z p.1, S z p.2)) * G (latticeShift z p.1) = _
    rw [hp']
  have hGi : ∀ z, Integrable (fun p : Config × Y => H (Ψ p) * G (latticeShift z p.1)) ν := by
    intro z
    refine Integrable.of_bound (C := CH * CG)
      (hHΨm.mul (hGm.comp ((measurable_latticeShift z).comp measurable_fst))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul]
    exact mul_le_mul (by simpa using hHb (Ψ p)) (by simpa using hGb _) (norm_nonneg _)
      ((abs_nonneg _).trans (hHb 0))
  have havg : ∀ N : ℕ, ∫ p, H (Ψ p) * G p.1 ∂ν = ∫ p, H (Ψ p) * A N p.1 ∂ν := by
    intro N
    have hpos : (0 : ℝ) < (2 * N + 1) ^ 2 := by positivity
    have hsum : ∫ p, H (Ψ p) * (∑ i ∈ Finset.Icc (-(N : ℤ)) N, ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        G (latticeShift (i, j) p.1)) ∂ν = (2 * N + 1) ^ 2 * ∫ p, H (Ψ p) * G p.1 ∂ν := by
      simp only [Finset.mul_sum]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hGi (i, j)]
      have : ∀ i ∈ Finset.Icc (-(N : ℤ)) N, ∫ p, ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
          H (Ψ p) * G (latticeShift (i, j) p.1) ∂ν
          = ∑ j ∈ Finset.Icc (-(N : ℤ)) N, ∫ p, H (Ψ p) * G p.1 ∂ν := by
        intro i _
        rw [integral_finsetSum _ fun j _ => hGi (i, j)]
        exact Finset.sum_congr rfl fun j _ => (hinv (i, j)).symm
      rw [Finset.sum_congr rfl this]
      simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
      have h : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
      rw [h]; push_cast; ring
    have : ∀ p : Config × Y, H (Ψ p) * A N p.1 = (H (Ψ p) * (∑ i ∈ Finset.Icc (-(N : ℤ)) N,
        ∑ j ∈ Finset.Icc (-(N : ℤ)) N, G (latticeShift (i, j) p.1))) / (2 * N + 1) ^ 2 := by
      intro p; simp only [hA]; ring
    rw [show (fun p : Config × Y => H (Ψ p) * A N p.1) = _ from funext this]
    rw [integral_div, hsum]
    field_simp
  have hbound : ∀ N : ℕ, |∫ p, H (Ψ p) * G p.1 ∂ν - (∫ p, H (Ψ p) ∂ν) * E|
      ≤ CH * ∫ ω, |A N ω - E| ∂P := by
    intro N
    have hAm : Measurable (A N) := boxAvg_measurable hGm N
    have hAb : ∀ ω, |A N ω - E| ≤ 2 * CG := by
      intro ω
      have hEb : |E| ≤ CG := boxAvg_abs_integral_le hGb
      exact (abs_sub _ _).trans (by linarith [boxAvg_abs_le hGb N ω])
    have hDm : Measurable fun ω => |A N ω - E| := continuous_abs.measurable.comp (hAm.sub_const _)
    have hDi : Integrable (fun p : Config × Y => |A N p.1 - E|) ν :=
      Integrable.of_bound (hDm.comp measurable_fst).aestronglyMeasurable (2 * CG)
        (Filter.Eventually.of_forall fun p => by simpa using hAb p.1)
    have hpush : ∫ p, |A N p.1 - E| ∂ν = ∫ ω, |A N ω - E| ∂P := by
      rw [← hνP, integral_map measurable_fst.aemeasurable hDm.aestronglyMeasurable]
    have hAi : Integrable (fun p : Config × Y => H (Ψ p) * A N p.1) ν :=
      Integrable.of_bound (C := CH * CG)
        (hHΨm.mul (hAm.comp measurable_fst)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => by
          rw [norm_mul]
          have := boxAvg_abs_le hGb N p.1
          exact mul_le_mul (by simpa using hHb (Ψ p)) (by rw [Real.norm_eq_abs]; exact this)
            (norm_nonneg _) ((abs_nonneg _).trans (hHb 0)))
    have heq : ∫ p, H (Ψ p) * G p.1 ∂ν - (∫ p, H (Ψ p) ∂ν) * E
        = ∫ p, H (Ψ p) * (A N p.1 - E) ∂ν := by
      simp only [mul_sub]
      rw [integral_sub hAi (hHΨi.mul_const E), integral_mul_const, ← havg N]
    rw [heq, ← hpush, ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans ?_
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (hDi.const_mul CH) (Filter.Eventually.of_forall fun p => ?_)
    show |H (Ψ p) * (A N p.1 - E)| ≤ CH * |A N p.1 - E|
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hHb _) (abs_nonneg _)
  have hlim := (tendsto_integral_abs_latticeSquareAverage_sub P hP hGm hGb).const_mul CH
  rw [mul_zero] at hlim
  have h0 : |∫ p, H (Ψ p) * G p.1 ∂ν - (∫ p, H (Ψ p) ∂ν) * E| ≤ 0 :=
    ge_of_tendsto' hlim hbound
  have := abs_nonpos_iff.mp h0
  linarith

end AhlbergHoffman.A2.PartD
