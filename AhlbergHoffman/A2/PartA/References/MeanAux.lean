/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.BasicAux
public import AhlbergHoffman.A2.Shape.Norm
public import AhlbergHoffman.A2.Shape.Radial
public import AhlbergHoffman.A2.Shape.Moments
public import AhlbergHoffman.Infra.Shape.Norm
public import AhlbergHoffman.R418.Exist.MeanLimit

/-!
# Endpoint slopes, reference construction: mean half-plane hitting times

For a fixed supporting functional, this module proves integrability of the half-plane hitting
times and the asymptotic formula for their mean under A2. The upper estimate uses the A2 radial
mean limit and translation invariance; the lower estimate uses only the fixed-root shape theorem.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem integrable_hit_of_assumptionA2
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (r : Plane →L[ℝ] ℝ) (hr : IsSupporting μ r)
    (t : ℝ) (x : Z2) :
    Integrable (fun ω => R418.Exist.hit r t ω x) P := by
  obtain ⟨z, hz⟩ := R418.Exist.exists_lattice_ge
    (R418.Exist.ne_zero_of_isSupporting hr) t
  refine (AhlbergHoffman.A2.integrable_passageTime_of_moment hP.moment x z).mono'
    (R418.Exist.measurable_hit_fixed t x).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (R418.Exist.hit_nonneg t ω x)]
  exact R418.Exist.hit_le_passageTime ω x hz

theorem timeConstant_eq_shapeNorm_of_isShapeNorm
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) {z : Z2} (hz : z ≠ 0) :
    AhlbergHoffman.A2.timeConstant P z = μ.1 (toPlane z) := by
  have hshape : ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ => (passageTime ω 0 (n • z) : ℝ) / n) atTop
        (𝓝 (μ.1 (toPlane z))) := by
    filter_upwards [hμ] with ω hω
    exact R418.Exist.tendsto_radial hω hz
  have hconstant := AhlbergHoffman.A2.ae_tendsto_passageTime_div_timeConstant
    hP.ergodic hP.moment z
  obtain ⟨ω, hω₁, hω₂⟩ := hshape.and hconstant |>.exists
  exact tendsto_nhds_unique hω₂ hω₁

theorem exists_lattice_mean_le_of_assumptionA2
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (r : Plane →L[ℝ] ℝ)
    (hr : IsSupporting μ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Z2, 0 < r (toPlane q) ∧
      ∫ ω, (passageTime ω 0 q : ℝ) ∂P ≤ (1 + ε) * r (toPlane q) := by
  obtain ⟨p, hμp, hrp, -⟩ := hr
  obtain ⟨C₁, hC₁0, hC₁⟩ := Convex.exists_le_mul_norm μ.1
  set C₂ := ‖r‖ with hC₂
  obtain ⟨k, hk⟩ := exists_nat_gt ((2 / ε) * (C₁ + (1 + ε / 2) * C₂) + C₂)
  obtain ⟨v, hv⟩ := R418.Exist.exists_round_point ((k : ℝ) • p)
  have hr_v : (k : ℝ) - C₂ ≤ r (toPlane v) := by
    have h1 : |r (toPlane v - (k : ℝ) • p)| ≤
        C₂ * ‖toPlane v - (k : ℝ) • p‖ := by
      rw [← Real.norm_eq_abs]
      exact r.le_opNorm _
    rw [map_sub, map_smul, smul_eq_mul, hrp, mul_one, abs_le] at h1
    nlinarith [mul_le_mul_of_nonneg_left hv (norm_nonneg r)]
  have hμ_v : μ.1 (toPlane v) ≤ k + C₁ := by
    have h1 := map_add_le_add μ.1 ((k : ℝ) • p) (toPlane v - (k : ℝ) • p)
    rw [add_sub_cancel, map_smul_eq_mul, Real.norm_natCast, hμp, mul_one] at h1
    have h2 := hC₁ (toPlane v - (k : ℝ) • p)
    nlinarith
  have hkC : (2 / ε) * (C₁ + (1 + ε / 2) * C₂) ≤ k - C₂ := by linarith
  have hr_v_pos : 0 < r (toPlane v) := by
    have : 0 ≤ (2 / ε) * (C₁ + (1 + ε / 2) * C₂) := by positivity
    linarith
  have hμ_v_ratio : μ.1 (toPlane v) ≤ (1 + ε / 2) * r (toPlane v) := by
    have h1 : C₁ + (1 + ε / 2) * C₂ ≤ ε / 2 * (k - C₂) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hε] at hkC
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hr_v (by positivity : 0 ≤ 1 + ε / 2),
      mul_nonneg hε.le (norm_nonneg r)]
  have hv_ne : v ≠ 0 := by
    rintro rfl
    rw [R418.toPlane_zero', map_zero] at hr_v_pos
    exact (lt_irrefl 0) hr_v_pos
  have hradial := AhlbergHoffman.A2.tendsto_meanPT_div hP.ergodic.1 hP.moment v
  have htime := timeConstant_eq_shapeNorm_of_isShapeNorm P hP μ hμ hv_ne
  rw [htime] at hradial
  have hradial_succ : Tendsto
      (fun n : ℕ => AhlbergHoffman.A2.meanPT P ((n + 1) • v) / (n + 1))
      atTop (𝓝 (μ.1 (toPlane v))) := by
    simpa [Function.comp_def, Nat.cast_add] using
      hradial.comp (tendsto_add_atTop_nat 1)
  have htarget : μ.1 (toPlane v) < (1 + ε) * r (toPlane v) := by
    nlinarith [mul_pos hε hr_v_pos]
  obtain ⟨n, hn⟩ := (hradial_succ.eventually (gt_mem_nhds htarget)).exists
  let m : ℝ := (n + 1 : ℕ)
  let q : Z2 := (n + 1 : ℕ) • v
  have hm : 0 < m := by dsimp [m]; positivity
  have hq_r : r (toPlane q) = m * r (toPlane v) := by
    dsimp [q, m]
    rw [Shape.toPlane_nsmul, map_smul, smul_eq_mul]
  have hmean_ratio : AhlbergHoffman.A2.meanPT P q / m <
      (1 + ε) * r (toPlane v) := by
    simpa [q, m] using hn
  have hmean : AhlbergHoffman.A2.meanPT P q ≤ (1 + ε) * r (toPlane q) := by
    rw [hq_r]
    have hmul := (div_lt_iff₀ hm).1 hmean_ratio
    have heq : AhlbergHoffman.A2.meanPT P q =
        (AhlbergHoffman.A2.meanPT P q / m) * m := by
      field_simp
    rw [heq]
    nlinarith
  refine ⟨q, ?_, ?_⟩
  · rw [hq_r]
    exact mul_pos hm hr_v_pos
  · calc
      ∫ ω, (passageTime ω 0 q : ℝ) ∂P = AhlbergHoffman.A2.meanPT P q := by
        simpa only [zero_add] using
          AhlbergHoffman.A2.integral_passageTime_add_eq_meanPT hP.ergodic.1 0 q
      _ ≤ (1 + ε) * r (toPlane q) := hmean

theorem meanHit_le_of_assumptionA2
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {q : Z2} (hq : 0 < r (toPlane q))
    {t : ℝ} (ht : 0 ≤ t) :
    R418.Exist.meanHit P r t ≤ (t / r (toPlane q) + 1) *
      ∫ ω, (passageTime ω 0 q : ℝ) ∂P := by
  set n := ⌈t / r (toPlane q)⌉₊ with hn
  have hnq : t ≤ r (toPlane (n • q)) := by
    rw [Shape.toPlane_nsmul, map_smul, smul_eq_mul, ← div_le_iff₀ hq]
    exact Nat.le_ceil _
  have hmp : MeasurePreserving (⇑(Shape.shift q)) P P :=
    hP.ergodic.1.measurePreserving_shift q
  have hint : Integrable (fun ω => (passageTime ω 0 q : ℝ)) P :=
    AhlbergHoffman.A2.integrable_passageTime_of_moment hP.moment 0 q
  have hhit : Integrable (fun ω => R418.Exist.hit r t ω 0) P :=
    (AhlbergHoffman.A2.integrable_passageTime_of_moment hP.moment 0 (n • q)).mono'
      (R418.Exist.measurable_hit_fixed t 0).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (R418.Exist.hit_nonneg t ω 0)]
        exact R418.Exist.hit_le_passageTime ω 0 hnq)
  have hsum : ∫ ω, birkhoffSum (⇑(Shape.shift q))
      (fun ω => (passageTime ω 0 q : ℝ)) n ω ∂P =
      n * ∫ ω, (passageTime ω 0 q : ℝ) ∂P := by
    simp only [birkhoffSum]
    rw [integral_finsetSum (f := fun k ω =>
      (passageTime ((⇑(Shape.shift q))^[k] ω) 0 q : ℝ)) _
      (fun k _ => (hmp.iterate k).integrable_comp_of_integrable hint)]
    rw [Finset.sum_congr rfl fun k _ =>
      integral_comp_eq (hmp.iterate k) hint.aestronglyMeasurable]
    simp
  have hle : R418.Exist.meanHit P r t ≤
      ∫ ω, birkhoffSum (⇑(Shape.shift q))
        (fun ω => (passageTime ω 0 q : ℝ)) n ω ∂P := by
    refine integral_mono hhit (integrable_birkhoffSum hmp hint n) fun ω => ?_
    exact (R418.Exist.hit_le_passageTime ω 0 hnq).trans
        (Shape.passageTime_nsmul_le_birkhoffSum q n ω)
  rw [hsum] at hle
  refine hle.trans (mul_le_mul_of_nonneg_right ?_
    (integral_nonneg fun ω => NNReal.coe_nonneg _))
  exact (Nat.ceil_lt_add_one (div_nonneg ht hq.le)).le

theorem meanHit_ge_of_assumptionA2
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (r : Plane →L[ℝ] ℝ)
    (hr : IsSupporting μ r) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {c : ℝ} (hcμ : ∀ x, c * ‖x‖ ≤ μ.1 x) {t : ℝ} (ht : 0 ≤ t) :
    (1 - 2 * ε) * t * P.real
      {ω | R418.excess μ (ε * c) ω ≤ ENNReal.ofReal (ε * t)} ≤
        R418.Exist.meanHit P r t := by
  have hr0 := R418.Exist.ne_zero_of_isSupporting hr
  set A := {ω | R418.excess μ (ε * c) ω ≤ ENNReal.ofReal (ε * t)} with hA
  have hAm : MeasurableSet A := measurableSet_le (R418.measurable_excess μ _) measurable_const
  have hpoint : ∀ ω, A.indicator (fun _ => (1 - 2 * ε) * t) ω ≤
      R418.Exist.hit r t ω 0 := by
    intro ω
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      have hne : R418.excess μ (ε * c) ω ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hω
      set M := (R418.excess μ (ε * c) ω).toNNReal with hM
      have hMle : R418.excess μ (ε * c) ω ≤ M := by
        rw [hM, ENNReal.coe_toNNReal hne]
      have hMt : (M : ℝ) ≤ ε * t := by
        rw [hM, ENNReal.coe_toNNReal_eq_toReal]
        exact ENNReal.toReal_le_of_le_ofReal (by positivity) hω
      have hlow : ENNReal.ofReal ((1 - 2 * ε) * t) ≤ R418.Exist.hitE r t ω 0 := by
        refine le_iInf fun z => ?_
        split_ifs with hz
        · rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal]
          have h1 := R418.abs_sub_le_of_excess_le hMle z
          have h2 := hcμ (toPlane z)
          have h3 := Convex.IsSupporting.le μ.2 hr (toPlane z)
          have h4 : ε * (c * ‖toPlane z‖) ≤ ε * μ.1 (toPlane z) :=
            mul_le_mul_of_nonneg_left h2 hε.le
          have h5 : (1 - ε) * t ≤ (1 - ε) * μ.1 (toPlane z) :=
            mul_le_mul_of_nonneg_left (hz.trans h3) (by linarith)
          rw [abs_le] at h1
          nlinarith
        · exact le_top
      exact (ENNReal.ofReal_le_iff_le_toReal
        (R418.Exist.hitE_ne_top (R418.Exist.exists_lattice_ge hr0 t) ω 0)).1 hlow
    · rw [Set.indicator_of_notMem hω]
      exact R418.Exist.hit_nonneg t ω 0
  calc
    (1 - 2 * ε) * t * P.real A =
        ∫ ω, A.indicator (fun _ => (1 - 2 * ε) * t) ω ∂P := by
          rw [integral_indicator_const _ hAm, smul_eq_mul, mul_comm]
    _ ≤ R418.Exist.meanHit P r t := by
      rw [R418.Exist.meanHit]
      exact integral_mono ((integrable_const _).indicator hAm)
        (integrable_hit_of_assumptionA2 P hP μ r hr t 0) hpoint

theorem tendsto_mean_hit_div_of_assumptionA2
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (r : Plane →L[ℝ] ℝ)
    (hr : IsSupporting μ r) :
    (∀ t : ℝ, ∀ x : Z2, Integrable (fun ω => R418.Exist.hit r t ω x) P) ∧
      Tendsto (fun t : ℝ => R418.Exist.meanHit P r t / t) atTop (𝓝 1) := by
  constructor
  · intro t x
    exact integrable_hit_of_assumptionA2 P hP μ r hr t x
  · obtain ⟨c, hc, hcμ⟩ := Convex.exists_pos_mul_norm_le μ.2
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rcases lt_or_ge a 0 with ha0 | ha0
      · filter_upwards [eventually_gt_atTop 0] with t ht
        exact ha0.trans_le (div_nonneg (R418.Exist.meanHit_nonneg t) ht.le)
      · set ε := (1 - a) / 4 with hεdef
        have hε : 0 < ε := by rw [hεdef]; linarith
        have hε1 : ε ≤ 1 / 2 := by rw [hεdef]; linarith
        have hb : a / (1 - 2 * ε) < 1 := by
          rw [div_lt_one (by rw [hεdef]; linarith)]
          rw [hεdef]
          linarith
        filter_upwards [
          (R418.Exist.tendsto_measure_excess_le hμ (mul_pos hε hc) hε).eventually
            (lt_mem_nhds hb),
          eventually_gt_atTop 0] with t hPt ht
        have h1 := meanHit_ge_of_assumptionA2 P hP μ r hr hε hε1 hcμ ht.le
        have h12 : 0 < 1 - 2 * ε := by rw [hεdef]; linarith
        rw [div_lt_iff₀ h12] at hPt
        rw [lt_div_iff₀ ht]
        nlinarith
    · set ε := (a - 1) / 2 with hεdef
      have hε : 0 < ε := by rw [hεdef]; linarith
      obtain ⟨q, hq, hTq⟩ :=
        exists_lattice_mean_le_of_assumptionA2 P hP μ hμ r hr hε
      filter_upwards [eventually_gt_atTop ((1 + ε) * r (toPlane q) / ε)] with t ht
      have ht0 : 0 < t := lt_of_le_of_lt (by positivity) ht
      have h1 := meanHit_le_of_assumptionA2 P hP hq ht0.le
      have h2 : (t / r (toPlane q) + 1) *
          ∫ ω, (passageTime ω 0 q : ℝ) ∂P ≤
          (t / r (toPlane q) + 1) * ((1 + ε) * r (toPlane q)) :=
        mul_le_mul_of_nonneg_left hTq (by positivity)
      have h3 : (t / r (toPlane q) + 1) * ((1 + ε) * r (toPlane q)) =
          (1 + ε) * (t + r (toPlane q)) := by field_simp
      rw [div_lt_iff₀ ht0]
      rw [div_lt_iff₀ hε] at ht
      nlinarith

end AhlbergHoffman.A2.PartA
