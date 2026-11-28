/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Exist.Mean
public import AhlbergHoffman.R418.Metric.Moving
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The existence proposition: `f(t) / t → 1`

See `Exist/Mean` for the outline.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.R418.Exist

variable {ρ : Plane →L[ℝ] ℝ} {P : Measure Config} {μ : PlaneNorm}

/-! ### Rounding and radial limits -/

theorem norm_le_abs_add_abs (u : Plane) : ‖u‖ ≤ |u 0| + |u 1| := by
  conv_lhs => rw [Convex.decomp u]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  simp [norm_smul, Convex.e0, Convex.e1]

/-- Rounding a point of the plane to the lattice. -/
theorem exists_round_point (w : Plane) : ∃ z : ℤ × ℤ, ‖toPlane z - w‖ ≤ 1 := by
  refine ⟨(round (w 0), round (w 1)), (norm_le_abs_add_abs _).trans ?_⟩
  have h0 := abs_sub_round (w 0)
  have h1 := abs_sub_round (w 1)
  simp only [PiLp.sub_apply, Shape.toPlane_apply_zero, Shape.toPlane_apply_one]
  rw [abs_sub_comm] at h0 h1
  linarith

/-- The radial limits of the shape theorem. -/
theorem tendsto_radial {ω : Config}
    (h : Tendsto (fun z : ℤ × ℤ => |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖)
      cofinite (𝓝 0)) {v : ℤ × ℤ} (hv : v ≠ 0) :
    Tendsto (fun n : ℕ => (passageTime ω 0 (n • v) : ℝ) / n) atTop (𝓝 (μ.1 (toPlane v))) := by
  have hinj : Function.Injective fun n : ℕ => n • v := fun a b hab => by
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
    simp only [nsmul_eq_mul] at h1 h2
    have h1' : a = b ∨ v.1 = 0 := by simpa using h1
    have h2' : a = b ∨ v.2 = 0 := by simpa using h2
    rcases h1' with h | h
    · exact h
    rcases h2' with h' | h'
    · exact h'
    exact absurd (Prod.ext h h') hv
  have h' := h.comp hinj.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at h'
  have hvn : 0 < ‖toPlane v‖ := norm_pos_iff.2 (Shape.toPlane_ne_zero hv)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h3 := h'.mul_const ‖toPlane v‖
  rw [zero_mul] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp_apply, Shape.toPlane_nsmul, map_smul_eq_mul, norm_smul,
    Real.norm_natCast]
  rw [Real.norm_eq_abs, show (passageTime ω 0 (n • v) : ℝ) / n - μ.1 (toPlane v) =
    ((passageTime ω 0 (n • v) : ℝ) - n * μ.1 (toPlane v)) / n by field_simp, abs_div,
    abs_of_pos hn0]
  field_simp

/-- A lattice `q` with `ρ(q) > 0` and `E T(0, q) ≤ (1 + ε) ρ(q)`. -/
theorem exists_lattice_mean_le [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (hμ : IsShapeNorm P μ) (hρ : IsSupporting μ ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℤ × ℤ, 0 < ρ (toPlane q) ∧
      ∫ ω, (passageTime ω 0 q : ℝ) ∂P ≤ (1 + ε) * ρ (toPlane q) := by
  obtain ⟨F, hF, hiid, -, -⟩ := id hP
  obtain ⟨p, hμp, hρp, -⟩ := hρ
  obtain ⟨C₁, hC₁0, hC₁⟩ := Convex.exists_le_mul_norm μ.1
  set C₂ := ‖ρ‖ with hC₂
  -- a lattice direction close to `p`
  obtain ⟨k, hk⟩ := exists_nat_gt ((2 / ε) * (C₁ + (1 + ε / 2) * C₂) + C₂)
  obtain ⟨v, hv⟩ := exists_round_point ((k : ℝ) • p)
  have hρv : (k : ℝ) - C₂ ≤ ρ (toPlane v) := by
    have h1 : |ρ (toPlane v - (k : ℝ) • p)| ≤ C₂ * ‖toPlane v - (k : ℝ) • p‖ := by
      rw [← Real.norm_eq_abs]; exact ρ.le_opNorm _
    rw [map_sub, map_smul, smul_eq_mul, hρp, mul_one, abs_le] at h1
    nlinarith [norm_nonneg ρ]
  have hμv : μ.1 (toPlane v) ≤ k + C₁ := by
    have h1 := map_add_le_add μ.1 ((k : ℝ) • p) (toPlane v - (k : ℝ) • p)
    rw [add_sub_cancel, map_smul_eq_mul, Real.norm_natCast, hμp, mul_one] at h1
    have h2 := hC₁ (toPlane v - (k : ℝ) • p)
    nlinarith
  have hkC : (2 / ε) * (C₁ + (1 + ε / 2) * C₂) ≤ k - C₂ := by linarith
  have hρv0 : 0 < ρ (toPlane v) := by
    have : 0 ≤ (2 / ε) * (C₁ + (1 + ε / 2) * C₂) := by positivity
    linarith
  have hratio : μ.1 (toPlane v) ≤ (1 + ε / 2) * ρ (toPlane v) := by
    have h1 : C₁ + (1 + ε / 2) * C₂ ≤ ε / 2 * (k - C₂) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hε] at hkC
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hρv (by positivity : (0:ℝ) ≤ 1 + ε / 2),
      mul_nonneg hε.le (norm_nonneg ρ)]
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [toPlane_zero', map_zero] at hρv0
    exact lt_irrefl _ hρv0
  -- Kingman's radial limit is the shape norm
  have hint : Integrable (fun ω => (passageTime ω 0 v : ℝ)) P :=
    integrable_passageTime_of_assumptionA1 hP 0 v
  have hne : (ae P).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero P)
  obtain ⟨ω, h1, h2⟩ := ((Shape.ae_tendsto_passageTime_div hiid hv0 hint).and hμ).exists
  have heq := tendsto_nhds_unique h1 (tendsto_radial h2 hv0)
  have hlt : (⨅ n : ℕ, (∫ ω, (passageTime ω 0 ((n + 1) • v) : ℝ) ∂P) / (n + 1)) <
      μ.1 (toPlane v) + ε / 2 * ρ (toPlane v) := by
    rw [heq]; linarith [mul_pos (half_pos hε) hρv0]
  obtain ⟨n, hn⟩ := exists_lt_of_ciInf_lt hlt
  refine ⟨(n + 1) • v, ?_, ?_⟩
  · rw [Shape.toPlane_nsmul, map_smul, smul_eq_mul]; push_cast; positivity
  · rw [Shape.toPlane_nsmul, map_smul, smul_eq_mul]
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    rw [div_lt_iff₀ hn1] at hn
    push_cast
    nlinarith

/-- Subadditivity: `f(t) ≤ (t / ρ(q) + 1) E T(0, q)`. -/
theorem meanHit_le [IsProbabilityMeasure P] (hP : AssumptionA1 P) {q : ℤ × ℤ}
    (hq : 0 < ρ (toPlane q)) {t : ℝ} (ht : 0 ≤ t) :
    meanHit P ρ t ≤ (t / ρ (toPlane q) + 1) * ∫ ω, (passageTime ω 0 q : ℝ) ∂P := by
  obtain ⟨F, hF, hiid, -, -⟩ := id hP
  set n := ⌈t / ρ (toPlane q)⌉₊ with hn
  have hnq : t ≤ ρ (toPlane (n • q)) := by
    rw [Shape.toPlane_nsmul, map_smul, smul_eq_mul, ← div_le_iff₀ hq]
    exact Nat.le_ceil _
  have hmp : MeasurePreserving (⇑(Shape.shift q)) P P := Shape.measurePreserving_shift hiid q
  have hint : Integrable (fun ω => (passageTime ω 0 q : ℝ)) P :=
    integrable_passageTime_of_assumptionA1 hP 0 q
  have hsum : ∫ ω, birkhoffSum (⇑(Shape.shift q)) (fun ω => (passageTime ω 0 q : ℝ)) n ω ∂P =
      n * ∫ ω, (passageTime ω 0 q : ℝ) ∂P := by
    simp only [birkhoffSum]
    rw [integral_finsetSum (f := fun k ω => (passageTime ((⇑(Shape.shift q))^[k] ω) 0 q : ℝ)) _
      fun k _ => (hmp.iterate k).integrable_comp_of_integrable hint]
    rw [Finset.sum_congr rfl fun k _ => integral_comp_eq (hmp.iterate k)
      hint.aestronglyMeasurable]
    simp
  have hle : meanHit P ρ t ≤
      ∫ ω, birkhoffSum (⇑(Shape.shift q)) (fun ω => (passageTime ω 0 q : ℝ)) n ω ∂P := by
    refine integral_mono (integrable_hit hP (fun h => by rw [h] at hq; simp at hq) t 0)
      (integrable_birkhoffSum hmp hint n) fun ω => ?_
    exact (hit_le_passageTime ω 0 hnq).trans (Shape.passageTime_nsmul_le_birkhoffSum q n ω)
  rw [hsum] at hle
  refine hle.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun ω => NNReal.coe_nonneg _))
  exact (Nat.ceil_lt_add_one (div_nonneg ht hq.le)).le

/-- The lower bound in mean: on `{R_{εc} ≤ ε t}`, `h_t(0) ≥ (1 - 2ε) t`. -/
theorem meanHit_ge [IsProbabilityMeasure P] (hP : AssumptionA1 P) (hρ : IsSupporting μ ρ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) {c : ℝ} (hcμ : ∀ x, c * ‖x‖ ≤ μ.1 x) {t : ℝ} (ht : 0 ≤ t) :
    (1 - 2 * ε) * t * P.real {ω | excess μ (ε * c) ω ≤ ENNReal.ofReal (ε * t)} ≤
      meanHit P ρ t := by
  have hρ0 := ne_zero_of_isSupporting hρ
  set A := {ω | excess μ (ε * c) ω ≤ ENNReal.ofReal (ε * t)} with hA
  have hAm : MeasurableSet A := measurableSet_le (measurable_excess μ _) measurable_const
  have hpt : ∀ ω, A.indicator (fun _ => (1 - 2 * ε) * t) ω ≤ hit ρ t ω 0 := by
    intro ω
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      have hne : excess μ (ε * c) ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hω
      set M := (excess μ (ε * c) ω).toNNReal with hM
      have hMle : excess μ (ε * c) ω ≤ M := by rw [hM, ENNReal.coe_toNNReal hne]
      have hMt : (M : ℝ) ≤ ε * t := by
        rw [hM, ENNReal.coe_toNNReal_eq_toReal]
        exact ENNReal.toReal_le_of_le_ofReal (by positivity) hω
      have hlow : ENNReal.ofReal ((1 - 2 * ε) * t) ≤ hitE ρ t ω 0 := by
        refine le_iInf fun z => ?_
        split_ifs with hz
        · rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal]
          have h1 := abs_sub_le_of_excess_le hMle z
          have h2 := hcμ (toPlane z)
          have h3 := Convex.IsSupporting.le μ.2 hρ (toPlane z)
          have h4 : ε * (c * ‖toPlane z‖) ≤ ε * μ.1 (toPlane z) := mul_le_mul_of_nonneg_left h2 hε.le
          have h5 : (1 - ε) * t ≤ (1 - ε) * μ.1 (toPlane z) :=
            mul_le_mul_of_nonneg_left (hz.trans h3) (by linarith)
          rw [abs_le] at h1
          linarith [h1.1]
        · exact le_top
      exact (ENNReal.ofReal_le_iff_le_toReal (hitE_ne_top (exists_lattice_ge hρ0 t) ω 0)).1 hlow
    · rw [Set.indicator_of_notMem hω]
      exact hit_nonneg t ω 0
  calc (1 - 2 * ε) * t * P.real A = ∫ ω, A.indicator (fun _ => (1 - 2 * ε) * t) ω ∂P := by
        rw [integral_indicator_const _ hAm, smul_eq_mul, mul_comm]
    _ ≤ meanHit P ρ t := integral_mono ((integrable_const _).indicator hAm)
        (integrable_hit hP hρ0 t 0) hpt

theorem tendsto_measure_excess_le [IsProbabilityMeasure P] (hμ : IsShapeNorm P μ) {η : ℝ}
    (hη : 0 < η) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t : ℝ => P.real {ω | excess μ η ω ≤ ENNReal.ofReal (ε * t)}) atTop (𝓝 1) := by
  set s : ℝ → Set Config := fun t => {ω | excess μ η ω ≤ ENNReal.ofReal (ε * t)} with hs
  have hmono : Monotone s := fun t t' htt' ω hω =>
    hω.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left htt' hε.le))
  have hfin : ∀ᵐ ω ∂P, excess μ η ω < ⊤ := by
    filter_upwards [hμ] with ω hω using excess_lt_top hη hω
  have hsub : {ω | excess μ η ω < ⊤} ⊆ ⋃ t, s t := fun ω hω => by
    refine mem_iUnion.2 ⟨(excess μ η ω).toReal / ε, ?_⟩
    show excess μ η ω ≤ ENNReal.ofReal (ε * ((excess μ η ω).toReal / ε))
    rw [mul_div_cancel₀ _ hε.ne', ENNReal.ofReal_toReal (ne_of_lt hω)]
  have h1 : P {ω | excess μ η ω < ⊤} = 1 := by
    rw [← prob_compl_eq_zero_iff (measurableSet_lt (measurable_excess μ η) measurable_const)]
    simpa [compl_ofPred] using ae_iff.1 hfin
  have hU : P (⋃ t, s t) = 1 := le_antisymm prob_le_one (h1 ▸ measure_mono hsub)
  have h := tendsto_measure_iUnion_atTop (μ := P) hmono
  rw [hU] at h
  have h2 := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h
  simpa [Function.comp_def, Measure.real] using h2

/-- **The mean hitting distance.** `f(t) / t → 1`. -/
theorem tendsto_meanHit_div [IsProbabilityMeasure P] (hP : AssumptionA1 P) (hμ : IsShapeNorm P μ)
    (hρ : IsSupporting μ ρ) : Tendsto (fun t => meanHit P ρ t / t) atTop (𝓝 1) := by
  obtain ⟨c, hc, hcμ⟩ := Convex.exists_pos_mul_norm_le μ.2
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rcases lt_or_ge a 0 with ha0 | ha0
    · filter_upwards [eventually_gt_atTop 0] with t ht
      exact ha0.trans_le (div_nonneg (meanHit_nonneg t) ht.le)
    set ε := (1 - a) / 4 with hεdef
    have hε : 0 < ε := by rw [hεdef]; linarith
    have hε1 : ε ≤ 1 / 2 := by rw [hεdef]; linarith
    have hb : a / (1 - 2 * ε) < 1 := by
      rw [div_lt_one (by rw [hεdef]; linarith)]
      rw [hεdef]; linarith
    filter_upwards [(tendsto_measure_excess_le hμ (mul_pos hε hc) hε).eventually
      (lt_mem_nhds hb), eventually_gt_atTop 0] with t hPt ht
    have h1 := meanHit_ge hP hρ hε hε1 hcμ ht.le
    have h12 : 0 < 1 - 2 * ε := by rw [hεdef]; linarith
    rw [div_lt_iff₀ h12] at hPt
    rw [lt_div_iff₀ ht]
    nlinarith
  · set ε := (a - 1) / 2 with hεdef
    have hε : 0 < ε := by rw [hεdef]; linarith
    obtain ⟨q, hq, hTq⟩ := exists_lattice_mean_le hP hμ hρ hε
    filter_upwards [eventually_gt_atTop ((1 + ε) * ρ (toPlane q) / ε)] with t ht
    have ht0 : 0 < t := lt_of_le_of_lt (by positivity) ht
    have h1 := meanHit_le hP hq ht0.le (P := P) (ρ := ρ)
    have h2 : (t / ρ (toPlane q) + 1) * ∫ ω, (passageTime ω 0 q : ℝ) ∂P ≤
        (t / ρ (toPlane q) + 1) * ((1 + ε) * ρ (toPlane q)) :=
      mul_le_mul_of_nonneg_left hTq (by positivity)
    have h3 : (t / ρ (toPlane q) + 1) * ((1 + ε) * ρ (toPlane q)) = (1 + ε) * (t + ρ (toPlane q)) := by
      field_simp
    rw [div_lt_iff₀ ht0]
    rw [div_lt_iff₀ hε] at ht
    nlinarith

/-- `N⁻¹ ∫₀ᴺ (f(t) - f(t - r)) dt → r`. -/
theorem tendsto_average_meanHit_sub [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (hμ : IsShapeNorm P μ) (hρ : IsSupporting μ ρ) (r : ℝ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
      ∫ t in (0 : ℝ)..N, (meanHit P ρ t - meanHit P ρ (t - r))) atTop (𝓝 r) := by
  set f := meanHit P ρ with hfdef
  have hρ0 := ne_zero_of_isSupporting hρ
  have hf : Monotone f := meanHit_mono hP hρ0
  have hfr : Monotone fun t => f (t - r) := fun a b hab => hf (by linarith)
  have hlim := tendsto_meanHit_div hP hμ hρ
  have hii : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b => hf.intervalIntegrable
  -- the identity
  have hid : ∀ N : ℝ, ∫ t in (0 : ℝ)..N, (f t - f (t - r)) =
      (∫ t in (N - r)..N, f t) - ∫ t in (-r)..0, f t := by
    intro N
    rw [intervalIntegral.integral_sub (hii 0 N) hfr.intervalIntegrable,
      intervalIntegral.integral_comp_sub_right f r, zero_sub]
    have e1 := intervalIntegral.integral_add_adjacent_intervals (hii 0 (N - r)) (hii (N - r) N)
    have e2 := intervalIntegral.integral_add_adjacent_intervals (hii (-r) 0) (hii 0 (N - r))
    linarith
  -- bounds on the end interval
  have hbd : ∀ N : ℝ, r * f (N - r) ≤ ∫ t in (N - r)..N, f t ∧
      ∫ t in (N - r)..N, f t ≤ r * f N := by
    intro N
    rcases le_total 0 r with hr | hr
    · have hab : N - r ≤ N := by linarith
      constructor
      · have := intervalIntegral.integral_mono_on hab intervalIntegrable_const (hii _ _)
          (fun x hx => hf hx.1)
        rwa [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at this
      · have := intervalIntegral.integral_mono_on hab (hii _ _) intervalIntegrable_const
          (fun x hx => hf hx.2)
        rwa [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at this
    · have hab : N ≤ N - r := by linarith
      rw [intervalIntegral.integral_symm]
      constructor
      · have := intervalIntegral.integral_mono_on hab (hii _ _) intervalIntegrable_const
          (fun x hx => hf hx.2)
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel_left] at this
        linarith
      · have := intervalIntegral.integral_mono_on hab intervalIntegrable_const (hii _ _)
          (fun x hx => hf hx.1)
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel_left] at this
        linarith
  -- limits of the bounds
  have hN : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hfN : Tendsto (fun N : ℕ => f N / N) atTop (𝓝 1) := hlim.comp hN
  have hfNr : Tendsto (fun N : ℕ => f (N - r) / N) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ => f (N - r) / (N - r)) atTop (𝓝 1) :=
      hlim.comp (tendsto_atTop_add_const_right _ (-r) hN)
    have h2 : Tendsto (fun N : ℕ => ((N : ℝ) - r) / N) atTop (𝓝 1) := by
      have : Tendsto (fun N : ℕ => 1 - r / (N : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hN)
      rw [sub_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN0
      have : (0 : ℝ) < N := by exact_mod_cast hN0
      field_simp
    have := h1.mul h2
    rw [one_mul] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop (⌈r⌉₊ + 1)] with N hN0
    have h0 : (0 : ℝ) < N := by exact_mod_cast (Nat.succ_pos _).trans hN0
    have hr : (N : ℝ) - r ≠ 0 := by
      have : (⌈r⌉₊ : ℝ) + 1 < N := by exact_mod_cast hN0
      linarith [Nat.le_ceil r]
    field_simp
  have hlow : Tendsto (fun N : ℕ => r * (f (N - r) / N)) atTop (𝓝 r) := by
    simpa using hfNr.const_mul r
  have hup : Tendsto (fun N : ℕ => r * (f N / N)) atTop (𝓝 r) := by
    simpa using hfN.const_mul r
  have hconst : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ t in (-r)..0, f t) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hN).mul_const (∫ t in (-r)..0, f t)
  have hmain : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ t in ((N : ℝ) - r)..N, f t) atTop (𝓝 r) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with N hN0
      have h0 : (0 : ℝ) < N := by exact_mod_cast hN0
      rw [mul_div_assoc', inv_mul_eq_div, div_le_div_iff_of_pos_right h0]
      exact (hbd N).1
    · filter_upwards [eventually_gt_atTop 0] with N hN0
      have h0 : (0 : ℝ) < N := by exact_mod_cast hN0
      rw [mul_div_assoc', inv_mul_eq_div, div_le_div_iff_of_pos_right h0]
      exact (hbd N).2
  have := hmain.sub hconst
  rw [sub_zero] at this
  refine this.congr fun N => ?_
  rw [hid N, mul_sub]

end AhlbergHoffman.R418.Exist
