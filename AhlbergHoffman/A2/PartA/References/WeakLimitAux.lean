/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.BasicAux
public import AhlbergHoffman.A2.PartA.References.MeanAux
public import AhlbergHoffman.R418.Exist.Main

/-!
# Endpoint slopes, reference construction: stationary hitting limits

Every subsequential weak limit of the averaged half-plane hitting laws is a stationary extension
with a dominated cocycle, calibrated arrow paths, and the prescribed coordinate means.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)
local notation "X" => R418.Exist.Xsp
local notation "πX" => R418.Exist.envOf
local notation "τX" => R418.Exist.shiftX
local notation "bX" => R418.Exist.bX
local notation "dX" => (fun (ξ : X) (x : Z2) => R418.Exist.succX ξ x - x)

private theorem lawN_preimage_shiftX_le_of_assumptionA2
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (r : Plane →L[ℝ] ℝ) (n : ℕ) (z : Z2) {A : Set X} (hA : MeasurableSet A) :
    R418.Exist.lawN r P n (τX z ⁻¹' A) ≤
      R418.Exist.lawN r P n A + ENNReal.ofReal |r (toPlane z)| / ENNReal.ofReal (n + 1) := by
  set a := r (toPlane z) with ha
  set L : ℝ := n + 1 with hL
  set S : Set (ℝ × Config) := {p | R418.Exist.Ξ r p.1 p.2 ∈ A} with hSdef
  have hS : MeasurableSet S := R418.Exist.measurable_Ξ hA
  set G : ℝ → ℝ≥0∞ := fun s => P (Prod.mk s ⁻¹' S) with hG
  have hG1 : ∀ s, G s ≤ 1 := fun s => prob_le_one
  have h1 : R418.Exist.lawN r P n A = ∫⁻ t, G t ∂(R418.Exist.unif L) := by
    rw [R418.Exist.lawN_apply hA, Measure.prod_apply hS]
  have hA' : MeasurableSet (τX z ⁻¹' A) := (R418.Exist.continuous_shiftX z).measurable hA
  have h2 : R418.Exist.lawN r P n (τX z ⁻¹' A) = ∫⁻ t, G (t - a) ∂(R418.Exist.unif L) := by
    rw [R418.Exist.lawN_apply hA', Measure.prod_apply
      (s := {p : ℝ × Config | R418.Exist.Ξ r p.1 p.2 ∈ τX z ⁻¹' A})
      (R418.Exist.measurable_Ξ hA')]
    refine lintegral_congr fun t => ?_
    have e : Prod.mk t ⁻¹' {p : ℝ × Config | R418.Exist.Ξ r p.1 p.2 ∈ τX z ⁻¹' A} =
        R418.envAct z ⁻¹' (Prod.mk (t - a) ⁻¹' S) := by
      ext ω
      simp only [mem_preimage, mem_ofPred_eq, hSdef, R418.Exist.shiftX_Ξ]
      rfl
    rw [e, (hP.ergodic.1.measurePreserving_shift z).measure_preimage
      (measurable_prodMk_left hS).nullMeasurableSet]
  have h3 : ∫⁻ t, G (t - a) ∂(R418.Exist.unif L) =
      (ENNReal.ofReal L)⁻¹ * ∫⁻ s in Ioc (-a) (L - a), G s := by
    rw [R418.Exist.unif, lintegral_smul_measure, smul_eq_mul]
    congr 1
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
      ← lintegral_sub_right_eq_self (fun s => (Ioc (-a) (L - a)).indicator G s) a]
    refine lintegral_congr fun t => ?_
    simp only [Set.indicator_apply, mem_Ioc]
    have : (0 < t ∧ t ≤ L) ↔ (-a < t - a ∧ t - a ≤ L - a) := by
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    simp only [this]
  have h4 : ∫⁻ t, G t ∂(R418.Exist.unif L) =
      (ENNReal.ofReal L)⁻¹ * ∫⁻ s in Ioc 0 L, G s := by
    rw [R418.Exist.unif, lintegral_smul_measure, smul_eq_mul]
  have h5 : ∫⁻ s in Ioc (-a) (L - a), G s ≤
      (∫⁻ s in Ioc 0 L, G s) + ENNReal.ofReal |a| := by
    calc ∫⁻ s in Ioc (-a) (L - a), G s
        ≤ ∫⁻ s in Ioc 0 L ∪ (Ioc (-a) (L - a) \ Ioc 0 L), G s := by
          refine lintegral_mono_set fun x hx => ?_
          by_cases h : x ∈ Ioc 0 L
          · exact Or.inl h
          · exact Or.inr ⟨hx, h⟩
      _ ≤ (∫⁻ s in Ioc 0 L, G s) +
          ∫⁻ s in Ioc (-a) (L - a) \ Ioc 0 L, G s := lintegral_union_le _ _ _
      _ ≤ (∫⁻ s in Ioc 0 L, G s) + ENNReal.ofReal |a| := by
          refine add_le_add le_rfl ?_
          calc ∫⁻ s in Ioc (-a) (L - a) \ Ioc 0 L, G s
              ≤ ∫⁻ _ in Ioc (-a) (L - a) \ Ioc 0 L, (1 : ℝ≥0∞) :=
                lintegral_mono fun s => hG1 s
            _ = volume (Ioc (-a) (L - a) \ Ioc 0 L) := by rw [setLIntegral_const, one_mul]
            _ ≤ ENNReal.ofReal |a| := R418.Exist.volume_Ioc_diff_le L a
  rw [h2, h3, h1, h4]
  calc (ENNReal.ofReal L)⁻¹ * ∫⁻ s in Ioc (-a) (L - a), G s
      ≤ (ENNReal.ofReal L)⁻¹ *
          ((∫⁻ s in Ioc 0 L, G s) + ENNReal.ofReal |a|) := mul_le_mul_right h5 _
    _ = (ENNReal.ofReal L)⁻¹ * (∫⁻ s in Ioc 0 L, G s) +
          ENNReal.ofReal |a| / ENNReal.ofReal L := by
        rw [mul_add, ENNReal.div_eq_inv_mul]

private theorem integral_hit_of_assumptionA2
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (r : Plane →L[ℝ] ℝ) (t : ℝ) (z : Z2) :
    ∫ ω, R418.Exist.hit r t ω z ∂P =
      R418.Exist.meanHit P r (t - r (toPlane z)) := by
  rw [R418.Exist.meanHit, ← integral_comp_eq (hP.ergodic.1.measurePreserving_shift z)
    (R418.Exist.measurable_hit_fixed _ 0).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  change R418.Exist.hit r t ω z =
    R418.Exist.hit r (t - r (toPlane z)) (R418.envAct z ω) 0
  rw [R418.Exist.hit_envAct, sub_add_cancel, zero_add]

private theorem integrable_passageTime_snd_of_assumptionA2
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) (L : ℝ)
    [IsProbabilityMeasure (R418.Exist.unif L)] (x y : Z2) :
    Integrable (fun p : ℝ × Config => (passageTime p.2 x y : ℝ))
      ((R418.Exist.unif L).prod P) := by
  have h : Integrable (fun ω : Config => (passageTime ω x y : ℝ))
      (((R418.Exist.unif L).prod P).map Prod.snd) := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
    exact AhlbergHoffman.A2.integrable_passageTime_of_moment hP.moment x y
  exact h.comp_measurable measurable_snd

private theorem integral_lawN_b_of_assumptionA2
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (r : Plane →L[ℝ] ℝ) (hρ : r ≠ 0)
    (hHit : ∀ t : ℝ, ∀ x : Z2, Integrable (fun ω => R418.Exist.hit r t ω x) P)
    (n : ℕ) (z : Z2) :
    ∫ ξ, R418.Exist.bX ξ 0 z ∂R418.Exist.lawN r P n =
      ((n : ℝ) + 1)⁻¹ *
        ∫ t in (0 : ℝ)..(n + 1),
          (R418.Exist.meanHit P r t - R418.Exist.meanHit P r (t - r (toPlane z))) := by
  simp only [R418.Exist.bX]
  rw [R418.Exist.lawN, integral_map R418.Exist.measurable_Ξ.aemeasurable
    (continuous_apply (R418.Exist.bIdx 0 z)).measurable.aestronglyMeasurable]
  simp only [R418.Exist.Ξ_bIdx]
  have hint : Integrable
      (fun p : ℝ × Config => R418.Exist.hit r p.1 p.2 0 - R418.Exist.hit r p.1 p.2 z)
      ((R418.Exist.unif ((n : ℝ) + 1)).prod P) :=
    (integrable_passageTime_snd_of_assumptionA2 P hP _ 0 z).mono'
      ((R418.Exist.measurable_hit 0).sub (R418.Exist.measurable_hit z)).aestronglyMeasurable
      (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs]
        exact R418.Exist.abs_hit_sub_le hρ p.1 p.2 0 z)
  rw [integral_prod _ hint]
  have hin : ∀ t, ∫ ω,
      (R418.Exist.hit r t ω 0 - R418.Exist.hit r t ω z) ∂P =
        R418.Exist.meanHit P r t - R418.Exist.meanHit P r (t - r (toPlane z)) := by
    intro t
    rw [integral_sub (hHit t 0) (hHit t z),
      integral_hit_of_assumptionA2 P hP r t z]
    rw [R418.Exist.meanHit]
    rfl
  simp only [hin]
  rw [R418.Exist.unif, integral_smul_measure, intervalIntegral.integral_of_le (by positivity),
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

private theorem tendsto_average_sub_of_monotone
    {f : ℝ → ℝ} (hf : Monotone f)
    (hlim : Tendsto (fun t : ℝ => f t / t) atTop (𝓝 1)) (a : ℝ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
      ∫ t in (0 : ℝ)..N, (f t - f (t - a))) atTop (𝓝 a) := by
  have hfr : Monotone fun t : ℝ => f (t - a) := fun x y hxy => hf (by linarith)
  have hii : ∀ x y : ℝ, IntervalIntegrable f volume x y := fun x y => hf.intervalIntegrable
  have hid : ∀ N : ℝ, ∫ t in (0 : ℝ)..N, (f t - f (t - a)) =
      (∫ t in (N - a)..N, f t) - ∫ t in (-a)..0, f t := by
    intro N
    rw [intervalIntegral.integral_sub (hii 0 N) hfr.intervalIntegrable,
      intervalIntegral.integral_comp_sub_right f a, zero_sub]
    have e1 := intervalIntegral.integral_add_adjacent_intervals (hii 0 (N - a)) (hii (N - a) N)
    have e2 := intervalIntegral.integral_add_adjacent_intervals (hii (-a) 0) (hii 0 (N - a))
    linarith
  have hbd : ∀ N : ℝ, a * f (N - a) ≤ ∫ t in (N - a)..N, f t ∧
      ∫ t in (N - a)..N, f t ≤ a * f N := by
    intro N
    rcases le_total 0 a with ha | ha
    · have hab : N - a ≤ N := by linarith
      constructor
      · have hmono := intervalIntegral.integral_mono_on hab intervalIntegrable_const
          (hii _ _) (fun x hx => hf hx.1)
        rwa [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at hmono
      · have hmono := intervalIntegral.integral_mono_on hab (hii _ _) intervalIntegrable_const
          (fun x hx => hf hx.2)
        rwa [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at hmono
    · have hab : N ≤ N - a := by linarith
      rw [intervalIntegral.integral_symm]
      constructor
      · have hmono := intervalIntegral.integral_mono_on hab (hii _ _) intervalIntegrable_const
          (fun x hx => hf hx.2)
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel_left] at hmono
        linarith
      · have hmono := intervalIntegral.integral_mono_on hab intervalIntegrable_const (hii _ _)
          (fun x hx => hf hx.1)
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel_left] at hmono
        linarith
  have hN : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hfN : Tendsto (fun N : ℕ => f N / N) atTop (𝓝 1) := hlim.comp hN
  have hfNa : Tendsto (fun N : ℕ => f ((N : ℝ) - a) / N) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ => f ((N : ℝ) - a) / ((N : ℝ) - a)) atTop (𝓝 1) :=
      hlim.comp (tendsto_atTop_add_const_right _ (-a) hN)
    have h2 : Tendsto (fun N : ℕ => ((N : ℝ) - a) / N) atTop (𝓝 1) := by
      have h : Tendsto (fun N : ℕ => 1 - a / (N : ℝ)) atTop (𝓝 1) := by
        have hconst : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := tendsto_const_nhds
        have hdiv : Tendsto (fun N : ℕ => a / (N : ℝ)) atTop (𝓝 0) := hconst.div_atTop hN
        have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
        have hsub := hone.sub hdiv
        simpa using hsub
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN0
      have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
      have hN0'' : (N : ℝ) ≠ 0 := ne_of_gt hN0'
      field_simp
    have hmul := h1.mul h2
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (⌈a⌉₊ + 1)] with N hN0
    have hN0' : (0 : ℝ) < N := by exact_mod_cast (Nat.succ_pos _).trans hN0
    have hden : (N : ℝ) - a ≠ 0 := by
      have hlarge : (⌈a⌉₊ : ℝ) + 1 < N := by exact_mod_cast hN0
      have hceil : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
      linarith
    field_simp
  have hlow : Tendsto (fun N : ℕ => a * (f ((N : ℝ) - a) / N)) atTop (𝓝 a) := by
    simpa using hfNa.const_mul a
  have hup : Tendsto (fun N : ℕ => a * (f N / N)) atTop (𝓝 a) := by
    simpa using hfN.const_mul a
  have hconst : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ t in (-a)..0, f t) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hN).mul_const (∫ t in (-a)..0, f t)
  have hmain : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ t in ((N : ℝ) - a)..N, f t)
      atTop (𝓝 a) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with N hN0
      have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
      rw [mul_div_assoc', inv_mul_eq_div, div_le_div_iff_of_pos_right hN0']
      exact (hbd N).1
    · filter_upwards [eventually_gt_atTop 0] with N hN0
      have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
      rw [mul_div_assoc', inv_mul_eq_div, div_le_div_iff_of_pos_right hN0']
      exact (hbd N).2
  have h := hmain.sub hconst
  rw [sub_zero] at h
  refine h.congr fun N => ?_
  rw [hid N, mul_sub]

theorem stationary_hitting_limit_properties
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (r : Plane →L[ℝ] ℝ)
    (hr : IsSupporting μ r) {ν : ProbabilityMeasure X} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hν : Tendsto (fun k => R418.Exist.lawPM r P (φ k)) atTop (𝓝 ν)) :
    R418.IsStationaryExtension P (ν : Measure X) τX πX ∧
      R418.IsDominatedCocycle (ν : Measure X) τX πX bX ∧
      (∀ᵐ ξ ∂(ν : Measure X), ∀ x, arrowPath (dX ξ) x ∈ rays (πX ξ) x) ∧
      (∀ᵐ ξ ∂(ν : Measure X), ∀ x i j, i ≤ j →
        bX ξ (arrowPath (dX ξ) x i) (arrowPath (dX ξ) x j) =
          (passageTime (πX ξ) (arrowPath (dX ξ) x i) (arrowPath (dX ξ) x j) : ℝ)) ∧
      (∀ z : Z2, Integrable (fun ξ => bX ξ 0 z) (ν : Measure X) ∧
        ∫ ξ, bX ξ 0 z ∂(ν : Measure X) = r (toPlane z)) := by
  have hr0 : r ≠ 0 := R418.Exist.ne_zero_of_isSupporting hr
  obtain ⟨hHit, hMeanLimit⟩ := tendsto_mean_hit_div_of_assumptionA2 P hP μ hμ r hr
  have hstat : R418.IsStationaryExtension P (ν : Measure X) τX πX := by
    refine ⟨?_, R418.Exist.shiftX_zero, R418.Exist.shiftX_add,
      R418.Exist.measurePreserving_envOf hν, R418.Exist.envOf_shiftX⟩
    intro z
    refine ⟨(R418.Exist.continuous_shiftX z).measurable, ?_⟩
    have hε : Tendsto
        (fun k => ENNReal.ofReal |r (toPlane z)| / ENNReal.ofReal (φ k + 1)) atTop (𝓝 0) :=
      R418.Exist.tendsto_ofReal_div_atTop |r (toPlane z)| hφ
    have hmap := AhlbergHoffman.WeakLimit.map_eq_self_of_tendsto hν
      (R418.Exist.continuous_shiftX z) hε (fun k A hA =>
        lawN_preimage_shiftX_le_of_assumptionA2 P hP r (φ k) z hA)
    have hmap' := congrArg (fun m : ProbabilityMeasure X => (m : Measure X)) hmap
    simpa only [ProbabilityMeasure.toMeasure_map] using hmap'
  have hcons := R418.Exist.ae_constraints hr0 hν
  have harr := R418.Exist.ae_arrow_le hφ hν
  have hmetric : ∀ᵐ ξ ∂(ν : Measure X), AhlbergHoffman.A2.IsMetricConfig (πX ξ) :=
    hstat.ae_factor (AhlbergHoffman.A2.ae_isMetricConfig P hP)
  have hdom : R418.IsDominatedCocycle (ν : Measure X) τX πX bX := by
    refine ⟨fun x y => measurable_pi_apply _, fun ξ z x y => rfl, ?_, ?_⟩
    · filter_upwards [hcons] with ξ hc using hc.2.1
    · filter_upwards [hcons] with ξ hc x y using
        R418.Exist.abs_le_passageTime_of_walkCostX hc.1 (hc.2.2.1 x y)
  have hrays : ∀ᵐ ξ ∂(ν : Measure X), ∀ x,
      arrowPath (dX ξ) x ∈ rays (πX ξ) x := by
    filter_upwards [hcons, harr] with ξ hc ha x
    obtain ⟨hw, hadd, hwalk, hok⟩ := hc
    have hk : ∀ y, ∃ k : Fin 4, ξ (R418.Exist.aIdx y) = (k : ℕ) ∧
        ξ (R418.Exist.bIdx y (y + Planar.unitVec k)) = ξ (R418.Exist.wIdx
          (R418.Exist.nbrEdge y k)) := by
      intro y
      rcases hok y with hfour | h
      · have hle := ha y
        have : (4 : ℝ) ≤ 3 := by simpa [hfour] using hle
        norm_num at this
      · exact h
    have hadj : ∀ y, grid.Adj y (R418.Exist.succX ξ y) := by
      intro y
      obtain ⟨k, hk₁, -⟩ := hk y
      rw [R418.Exist.succX_of_eq hk₁]
      exact R418.Exist.grid_adj_add_unitVec y k
    have hcal : ∀ y, bX ξ y (R418.Exist.succX ξ y) =
        (πX ξ ⟨s(y, R418.Exist.succX ξ y), hadj y⟩ : ℝ) := by
      intro y
      obtain ⟨k, hk₁, hk₂⟩ := hk y
      have hs := R418.Exist.succX_of_eq hk₁
      have he : (⟨s(y, R418.Exist.succX ξ y), hadj y⟩ : Edge) =
          R418.Exist.nbrEdge y k := by
        apply Subtype.ext
        simp [R418.Exist.nbrEdge, hs]
      rw [he]
      rw [R418.Exist.bX, hs, hk₂]
      show ξ (R418.Exist.wIdx (R418.Exist.nbrEdge y k)) =
        (R418.Exist.envOf ξ (R418.Exist.nbrEdge y k) : ℝ)
      rw [R418.Exist.envOf, Real.coe_toNNReal _ (hw _)]
    have hpath := R418.Exist.isRay_forwardPath hadj hcal hadd
      (fun x y => (le_abs_self _).trans
        (R418.Exist.abs_le_passageTime_of_walkCostX hw (hwalk x y))) x
    have hd : (fun y => y + (R418.Exist.succX ξ y - y)) = R418.Exist.succX ξ := by
      funext y
      abel
    have hpath' : arrowPath (dX ξ) x = R418.forwardPath (R418.Exist.succX ξ) x := by
      funext k
      change ((fun y => y + (R418.Exist.succX ξ y - y))^[k]) x =
        (R418.Exist.succX ξ)^[k] x
      rw [hd]
    rw [hpath']
    exact ⟨R418.forwardPath_zero _ _, hpath.1⟩
  have hcalibrated : ∀ᵐ ξ ∂(ν : Measure X), ∀ x i j, i ≤ j →
      bX ξ (arrowPath (dX ξ) x i) (arrowPath (dX ξ) x j) =
        (passageTime (πX ξ) (arrowPath (dX ξ) x i) (arrowPath (dX ξ) x j) : ℝ) := by
    filter_upwards [hcons, harr] with ξ hc ha x i j hij
    obtain ⟨hw, hadd, hwalk, hok⟩ := hc
    have hk : ∀ y, ∃ k : Fin 4, ξ (R418.Exist.aIdx y) = (k : ℕ) ∧
        ξ (R418.Exist.bIdx y (y + Planar.unitVec k)) = ξ (R418.Exist.wIdx
          (R418.Exist.nbrEdge y k)) := by
      intro y
      rcases hok y with hfour | h
      · have hle := ha y
        have : (4 : ℝ) ≤ 3 := by simpa [hfour] using hle
        norm_num at this
      · exact h
    have hadj : ∀ y, grid.Adj y (R418.Exist.succX ξ y) := by
      intro y
      obtain ⟨k, hk₁, -⟩ := hk y
      rw [R418.Exist.succX_of_eq hk₁]
      exact R418.Exist.grid_adj_add_unitVec y k
    have hcal : ∀ y, bX ξ y (R418.Exist.succX ξ y) =
        (πX ξ ⟨s(y, R418.Exist.succX ξ y), hadj y⟩ : ℝ) := by
      intro y
      obtain ⟨k, hk₁, hk₂⟩ := hk y
      have hs := R418.Exist.succX_of_eq hk₁
      have he : (⟨s(y, R418.Exist.succX ξ y), hadj y⟩ : Edge) =
          R418.Exist.nbrEdge y k := by
        apply Subtype.ext
        simp [R418.Exist.nbrEdge, hs]
      rw [he]
      rw [R418.Exist.bX, hs, hk₂]
      show ξ (R418.Exist.wIdx (R418.Exist.nbrEdge y k)) =
        (R418.Exist.envOf ξ (R418.Exist.nbrEdge y k) : ℝ)
      rw [R418.Exist.envOf, Real.coe_toNNReal _ (hw _)]
    have hforward := R418.Exist.isRay_forwardPath hadj hcal hadd
      (fun x y => (le_abs_self _).trans
        (R418.Exist.abs_le_passageTime_of_walkCostX hw (hwalk x y))) x
    have hd : (fun y => y + (R418.Exist.succX ξ y - y)) = R418.Exist.succX ξ := by
      funext y
      abel
    have hpath : arrowPath (dX ξ) x = R418.forwardPath (R418.Exist.succX ξ) x := by
      funext k
      change ((fun y => y + (R418.Exist.succX ξ y - y))^[k]) x =
        (R418.Exist.succX ξ)^[k] x
      rw [hd]
    have hij' : i ≤ j := hij
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij'
    rw [hpath]
    exact hforward.2 i m
  have hmean : ∀ z : Z2, Integrable (fun ξ => bX ξ 0 z) (ν : Measure X) ∧
      ∫ ξ, bX ξ 0 z ∂(ν : Measure X) = r (toPlane z) := by
    intro z
    have hui : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧ ∀ k,
        ∫⁻ ξ, ENNReal.ofReal (|bX ξ 0 z| - M) ∂
            ((R418.Exist.lawPM r P (φ k) : ProbabilityMeasure X) : Measure X)
          ≤ ENNReal.ofReal ε := by
      intro ε hε
      obtain ⟨M, hM, htail⟩ := R418.Exist.exists_lintegral_ofReal_sub_le
        (AhlbergHoffman.A2.integrable_passageTime_of_moment hP.moment 0 z) hε
      exact ⟨M, hM, fun k => (R418.Exist.lintegral_lawN_b_le hr0 (φ k) z M).trans htail⟩
    obtain ⟨hint, hlim⟩ := AhlbergHoffman.WeakLimit.tendsto_integral_of_tendsto_of_uniformIntegrable
      hν (continuous_apply (R418.Exist.bIdx 0 z)) hui
    refine ⟨hint, tendsto_nhds_unique hlim ?_⟩
    have haverage := tendsto_average_sub_of_monotone
      (f := R418.Exist.meanHit P r)
      (fun x y hxy => integral_mono (hHit x 0) (hHit y 0)
        (fun ω => R418.Exist.hit_mono hr0 hxy ω 0)) hMeanLimit
      (r (toPlane z))
    have haverage' := haverage.comp
      ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
    have hfinite : Tendsto
        (fun k => ∫ ξ, bX ξ 0 z ∂
          ((R418.Exist.lawPM r P (φ k) : ProbabilityMeasure X) : Measure X)) atTop
        (𝓝 (r (toPlane z))) := by
      refine haverage'.congr fun k => ?_
      rw [R418.Exist.coe_lawPM]
      rw [integral_lawN_b_of_assumptionA2 P hP r hr0 hHit (φ k) z]
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    exact hfinite
  exact ⟨hstat, hdom, hrays, hcalibrated, hmean⟩

end AhlbergHoffman.A2.PartA
