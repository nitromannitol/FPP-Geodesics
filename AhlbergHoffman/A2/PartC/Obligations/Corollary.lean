/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.PartC.LineCountAux
public import AhlbergHoffman.A2.PartC.LineCountAux.Window
public import AhlbergHoffman.A2.PartC.LineCountAux.LowerBoundCount
public import AhlbergHoffman.A2.PartC.Obligations.Midpoint
public import Mathlib.Analysis.Convex.Segment

/-!
# Sublinear straight-line intersection

The corollary on intersections of geodesics with straight lines. Its proof uses the uniform
midpoint decay, the lattice-point counts, the uniform integrability condition in A2 (of
`T(0, v)/|v|`) and the shape theorem.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.PartC

/-- **Intersection with the segment**: `E|Geo(0, v) ∩ [0, v]| = o(|v|)`. -/
theorem tendsto_chord_intersection (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    Tendsto (fun v : ℤ × ℤ => (∫⁻ ω, (({z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧
        z ∈ p.support) ∧ toPlane z ∈ segment ℝ 0 (toPlane v)}.encard : ℕ∞) : ℝ≥0∞) ∂P) /
        ENNReal.ofReal ‖toPlane v‖) cofinite (𝓝 0) := by
  have hwindowOne : Tendsto (fun v : ℤ × ℤ =>
      (∫⁻ ω, (({z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧
        z ∈ p.support) ∧ (∃ t : ℝ, toPlane z = t • toPlane v) ∧
        |(z.1 : ℝ)| ≤ ‖toPlane v‖ ∧ |(z.2 : ℝ)| ≤ ‖toPlane v‖}.encard : ℕ∞) : ℝ≥0∞) ∂P) /
        ENNReal.ofReal ‖toPlane v‖) cofinite (𝓝 0) := by
    simpa using
      (tendsto_line_window_intersection_of_uniform P hP 1
        (tendsto_midpoint_uniform P hP))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hwindowOne
    (fun _ => zero_le) ?_
  intro v
  apply ENNReal.div_le_div_right
  apply lintegral_mono
  intro ω
  change ((({z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧ z ∈ p.support) ∧
    toPlane z ∈ segment ℝ 0 (toPlane v)}.encard : ℕ∞) : ℝ≥0∞)) ≤
    ((({z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧ z ∈ p.support) ∧
      (∃ t : ℝ, toPlane z = t • toPlane v) ∧
      |(z.1 : ℝ)| ≤ ‖toPlane v‖ ∧ |(z.2 : ℝ)| ≤ ‖toPlane v‖}.encard : ℕ∞) : ℝ≥0∞))
  have hsubset :
      {z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧ z ∈ p.support) ∧
        toPlane z ∈ segment ℝ 0 (toPlane v)} ⊆
      {z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧ z ∈ p.support) ∧
        (∃ t : ℝ, toPlane z = t • toPlane v) ∧
        |(z.1 : ℝ)| ≤ ‖toPlane v‖ ∧ |(z.2 : ℝ)| ≤ ‖toPlane v‖} := by
    intro z hz
    rcases hz with ⟨hgeo, hsegment⟩
    rw [segment_eq_image] at hsegment
    rcases hsegment with ⟨t, ht, hzt⟩
    rcases ht with ⟨ht0, ht1⟩
    have hplane : toPlane z = t • toPlane v := by
      simpa using hzt.symm
    have htabs : |t| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have hfst : (z.1 : ℝ) = t * (v.1 : ℝ) := by
      have h := congrArg (fun x : Plane => x 0) hplane
      simpa [Shape.toPlane_apply_zero, PiLp.smul_apply] using h
    have hsnd : (z.2 : ℝ) = t * (v.2 : ℝ) := by
      have h := congrArg (fun x : Plane => x 1) hplane
      simpa [Shape.toPlane_apply_one, PiLp.smul_apply] using h
    refine ⟨hgeo, ⟨t, hplane⟩, ?_, ?_⟩
    · calc
        |(z.1 : ℝ)| = |t| * |(v.1 : ℝ)| := by rw [hfst, abs_mul]
        _ ≤ 1 * |(v.1 : ℝ)| := mul_le_mul_of_nonneg_right htabs (abs_nonneg _)
        _ = |(v.1 : ℝ)| := one_mul _
        _ ≤ ‖toPlane v‖ := Shape.abs_fst_le_norm_toPlane v
    · calc
        |(z.2 : ℝ)| = |t| * |(v.2 : ℝ)| := by rw [hsnd, abs_mul]
        _ ≤ 1 * |(v.2 : ℝ)| := mul_le_mul_of_nonneg_right htabs (abs_nonneg _)
        _ = |(v.2 : ℝ)| := one_mul _
        _ ≤ ‖toPlane v‖ := Shape.abs_snd_le_norm_toPlane v
  exact_mod_cast Set.encard_mono hsubset

/-- **Intersection with the line, in a window**: for fixed `M`,
`E|Geo(0, v) ∩ L_{0,v} ∩ K_{M|v|}| = o(|v|)`. -/
theorem tendsto_line_window_intersection (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (M : ℝ) :
    Tendsto (fun v : ℤ × ℤ => (∫⁻ ω, (({z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧
        z ∈ p.support) ∧ (∃ t : ℝ, toPlane z = t • toPlane v) ∧
        |(z.1 : ℝ)| ≤ M * ‖toPlane v‖ ∧ |(z.2 : ℝ)| ≤ M * ‖toPlane v‖}.encard : ℕ∞) : ℝ≥0∞) ∂P) /
        ENNReal.ofReal ‖toPlane v‖) cofinite (𝓝 0) := tendsto_line_window_intersection_of_uniform P hP M
  (tendsto_midpoint_uniform P hP)

/-- **Intersection with the line, lower bound on the weights**: if `P(ω_e ≥ a₀) = 1` with `a₀ > 0`, then
`E|Geo(0, v) ∩ L_{0,v}| = o(|v|)`. -/
theorem tendsto_line_intersection_of_lowerBound (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (a₀ : ℝ) (ha₀ : 0 < a₀) (hlow : ∀ e : Edge, P {ω | a₀ ≤ (ω e : ℝ)} = 1) :
    Tendsto (fun v : ℤ × ℤ => (∫⁻ ω, (({z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧
        z ∈ p.support) ∧ ∃ t : ℝ, toPlane z = t • toPlane v}.encard : ℕ∞) : ℝ≥0∞) ∂P) /
        ENNReal.ofReal ‖toPlane v‖) cofinite (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ∞ with htop | htop
  · subst ε
    exact Eventually.of_forall fun _ => le_top
  have hεreal : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
  let K := lowerBound_moment_constant P
  have hKtop : K < ∞ := lowerBound_moment_constant_lt_top P hP
  let M : ℝ := max 1 (4 * K.toReal / (a₀ ^ 2 * ε.toReal) + 1)
  have hM : 1 ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := le_trans (by norm_num) hM
  have hdenReal : 0 < a₀ ^ 2 * ε.toReal := mul_pos (sq_pos_of_ne_zero ha₀.ne') hεreal
  have hMbound : 4 * K.toReal / (a₀ ^ 2 * ε.toReal) ≤ M := by
    dsimp [M]
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_max_right _ _)
  have hMmul : 4 * K.toReal ≤ M * (a₀ ^ 2 * ε.toReal) :=
    (div_le_iff₀ hdenReal).1 hMbound
  have hMmul' : 4 * K.toReal ≤ ε.toReal * (a₀ ^ 2 * M) := by
    calc
      4 * K.toReal ≤ M * (a₀ ^ 2 * ε.toReal) := hMmul
      _ = ε.toReal * (a₀ ^ 2 * M) := by ring
  have hrealTail : K.toReal ≤ ε.toReal / 4 * (a₀ ^ 2 * M) := by
    nlinarith [hMmul']
  have hthreshold : ENNReal.ofReal a₀ * ENNReal.ofReal M =
      ENNReal.ofReal (a₀ * M) := (ENNReal.ofReal_mul ha₀.le).symm
  have hdenom : ENNReal.ofReal a₀ * (ENNReal.ofReal a₀ * ENNReal.ofReal M) =
      ENNReal.ofReal (a₀ ^ 2 * M) := by
    calc
      ENNReal.ofReal a₀ * (ENNReal.ofReal a₀ * ENNReal.ofReal M) =
          ENNReal.ofReal a₀ * ENNReal.ofReal (a₀ * M) := by rw [ENNReal.ofReal_mul ha₀.le]
      _ = ENNReal.ofReal (a₀ * (a₀ * M)) := by rw [← ENNReal.ofReal_mul ha₀.le]
      _ = ENNReal.ofReal (a₀ ^ 2 * M) := by congr 1; ring
  have hKdiv : K / ENNReal.ofReal (a₀ ^ 2 * M) ≤ ENNReal.ofReal (ε.toReal / 4) := by
    have hd0 : ENNReal.ofReal (a₀ ^ 2 * M) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (mul_pos (sq_pos_of_ne_zero ha₀.ne') (lt_of_lt_of_le zero_lt_one hM))).ne'
    apply (ENNReal.div_le_iff hd0 ENNReal.ofReal_ne_top).2
    calc
      K = ENNReal.ofReal K.toReal := (ENNReal.ofReal_toReal hKtop.ne).symm
      _ ≤ ENNReal.ofReal (ε.toReal / 4 * (a₀ ^ 2 * M)) :=
        ENNReal.ofReal_le_ofReal hrealTail
      _ = ENNReal.ofReal (ε.toReal / 4) * ENNReal.ofReal (a₀ ^ 2 * M) :=
        ENNReal.ofReal_mul (by positivity)
  have htailBound : 2 * (K / ENNReal.ofReal (a₀ ^ 2 * M)) ≤
      ENNReal.ofReal (ε.toReal / 2) := by
    calc
      2 * (K / ENNReal.ofReal (a₀ ^ 2 * M)) ≤ 2 * ENNReal.ofReal (ε.toReal / 4) :=
        by gcongr
      _ = ENNReal.ofReal (ε.toReal / 2) := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
  have hwindow := tendsto_line_window_intersection P hP M
  rw [ENNReal.tendsto_nhds_zero] at hwindow
  have hwindowEventually := hwindow (ENNReal.ofReal (ε.toReal / 2))
    (ENNReal.ofReal_pos.2 (by positivity : 0 < ε.toReal / 2))
  have hnormEventually : ∀ᶠ v : ℤ × ℤ in cofinite, 1 ≤ ‖toPlane v‖ :=
    Shape.tendsto_norm_toPlane_cofinite.eventually (eventually_ge_atTop 1)
  have hmetricAE : ∀ᵐ ω ∂P, IsMetricConfig ω := AhlbergHoffman.A2.ae_isMetricConfig P hP
  have hlowAE : ∀ᵐ ω ∂P, ∀ e : Edge, a₀ ≤ (ω e : ℝ) := by
    apply ae_all_iff.2
    intro e
    have hmeas : MeasurableSet {ω : Config | a₀ ≤ (ω e : ℝ)} :=
      measurableSet_le measurable_const ((measurable_pi_apply e).coe_nnreal_real)
    apply (ae_iff_measure_eq hmeas.nullMeasurableSet).2
    rw [hlow e, measure_univ]
  filter_upwards [hwindowEventually, hnormEventually] with v hwindowSmall hv
  let r := ENNReal.ofReal ‖toPlane v‖
  let a := ENNReal.ofReal a₀
  let m := ENNReal.ofReal M
  let X : Config → ℝ≥0∞ := fun ω => (passageTime ω 0 v : ℝ≥0∞) / r
  let G : Config → ℝ≥0∞ := fun ω => (((lowerBound_lineSet v ω).encard : ℕ∞) : ℝ≥0∞)
  let W : Config → ℝ≥0∞ := fun ω => (((lowerBound_lineWindowSet M v ω).encard : ℕ∞) : ℝ≥0∞)
  have hpoint : ∀ᵐ ω ∂P,
      G ω / r ≤ W ω / r +
        (X ω / a + 1) * ({ω' | ENNReal.ofReal (a₀ * M) ≤ X ω'}.indicator
          (fun _ => (1 : ℝ≥0∞)) ω) := by
    filter_upwards [hmetricAE, hlowAE] with ω hmetric hweights
    simpa [G, W, X, r, a, lowerBound_lineSet, lowerBound_lineWindowSet, geoVertexEvent] using
      (lowerBound_line_count_pointwise hmetric a₀ ha₀ hweights M hM v hv)
  have hXmeas : Measurable X := by
    dsimp [X]
    exact (Shape.measurable_passageTime 0 v).coe_nnreal_ennreal.div_const r
  have hWmeas : Measurable W := by
    dsimp [W]
    exact measurable_lowerBound_lineWindow_count M hM0 v
  have hlintegral :
      (∫⁻ ω, G ω / r ∂P) ≤ (∫⁻ ω, W ω / r ∂P) +
        ∫⁻ ω, (X ω / a + 1) *
          ({ω' | ENNReal.ofReal (a₀ * M) ≤ X ω'}.indicator
            (fun _ => (1 : ℝ≥0∞)) ω) ∂P := by
    calc
      (∫⁻ ω, G ω / r ∂P) ≤
          ∫⁻ ω, W ω / r + (X ω / a + 1) *
            ({ω' | ENNReal.ofReal (a₀ * M) ≤ X ω'}.indicator
              (fun _ => (1 : ℝ≥0∞)) ω) ∂P := lintegral_mono_ae hpoint
      _ = (∫⁻ ω, W ω / r ∂P) +
          ∫⁻ ω, (X ω / a + 1) *
            ({ω' | ENNReal.ofReal (a₀ * M) ≤ X ω'}.indicator
              (fun _ => (1 : ℝ≥0∞)) ω) ∂P :=
        lintegral_add_left (hWmeas.div_const r) _
  have hr0 : r ≠ 0 := by
    dsimp [r]
    exact (ENNReal.ofReal_pos.2 (lt_of_lt_of_le (by norm_num) hv)).ne'
  have hscale (f : Config → ℝ≥0∞) :
      (∫⁻ ω, f ω / r ∂P) = (∫⁻ ω, f ω ∂P) / r := by
    have hfun : (fun ω => f ω / r) = fun ω => r⁻¹ * f ω := by
      funext ω
      simp [div_eq_mul_inv, mul_comm]
    rw [hfun, lintegral_const_mul' r⁻¹ f (ENNReal.inv_ne_top.2 hr0)]
    simp [div_eq_mul_inv, mul_comm]
  rw [hscale G, hscale W] at hlintegral
  have hnorm : 1 ≤ ‖toPlane v‖ := hv
  have hXmoment : ∫⁻ ω, (X ω) ^ 2 ∂P ≤ K := by
    simpa [X, r, K] using lowerBound_normalized_passageTime_moment P hP v hnorm
  have ha0E : a ≠ 0 := (ENNReal.ofReal_pos.2 ha₀).ne'
  have haTop : a ≠ ∞ := ENNReal.ofReal_ne_top
  have hc0 : a * m ≠ 0 := mul_ne_zero ha0E (ENNReal.ofReal_pos.2 (lt_of_lt_of_le zero_lt_one hM)).ne'
  have hcTop : a * m ≠ ∞ := ENNReal.mul_ne_top haTop ENNReal.ofReal_ne_top
  have hm1 : 1 ≤ m := by
    dsimp [m]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hM
  have hac : a ≤ a * m := by
    calc
      a = a * 1 := (mul_one _).symm
      _ ≤ a * m := by gcongr
  have htailEq : (fun ω => (X ω / a + 1) *
      ({ω' | ENNReal.ofReal (a₀ * M) ≤ X ω'}.indicator
        (fun _ => (1 : ℝ≥0∞)) ω)) = fun ω => (X ω / a + 1) *
      ({ω' | a * m ≤ X ω'}.indicator (fun _ => (1 : ℝ≥0∞)) ω) := by
    funext ω
    rw [show a * m = ENNReal.ofReal (a₀ * M) by
      dsimp [a, m]
      exact (ENNReal.ofReal_mul ha₀.le).symm]
  have htailMoment := lowerBound_lintegral_tail (P := P) hXmeas ha0E haTop hc0 hcTop hac
  have htail :
      ∫⁻ ω, (X ω / a + 1) *
        ({ω' | ENNReal.ofReal (a₀ * M) ≤ X ω'}.indicator
          (fun _ => (1 : ℝ≥0∞)) ω) ∂P ≤ ENNReal.ofReal (ε.toReal / 2) := by
    rw [show (fun ω => (X ω / a + 1) *
        ({ω' | ENNReal.ofReal (a₀ * M) ≤ X ω'}.indicator
          (fun _ => (1 : ℝ≥0∞)) ω)) = fun ω => (X ω / a + 1) *
        ({ω' | a * m ≤ X ω'}.indicator (fun _ => (1 : ℝ≥0∞)) ω) from htailEq]
    calc
      ∫⁻ ω, (X ω / a + 1) *
          ({ω' | a * m ≤ X ω'}.indicator (fun _ => (1 : ℝ≥0∞)) ω) ∂P ≤
        2 * ((∫⁻ ω, (X ω) ^ 2 ∂P) / (a * (a * m))) := htailMoment
      _ ≤ 2 * (K / (a * (a * m))) := by gcongr
      _ = 2 * (K / ENNReal.ofReal (a₀ ^ 2 * M)) := by
        rw [show a * (a * m) = ENNReal.ofReal (a₀ ^ 2 * M) by
          dsimp [a, m]
          exact hdenom]
      _ ≤ ENNReal.ofReal (ε.toReal / 2) := by
        simpa [mul_comm] using htailBound
  have hwindowEq (v : ℤ × ℤ) :
      (∫⁻ ω, (((lowerBound_lineWindowSet M v ω).encard : ℕ∞) : ℝ≥0∞) ∂P) =
        ∫⁻ ω, ((({z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧
          z ∈ p.support) ∧ (∃ t : ℝ, toPlane z = t • toPlane v) ∧
          |(z.1 : ℝ)| ≤ M * ‖toPlane v‖ ∧ |(z.2 : ℝ)| ≤ M * ‖toPlane v‖}.encard : ℕ∞) : ℝ≥0∞)) ∂P := by
    refine lintegral_congr fun ω => ?_
    congr 1
  have hwindowSmall' :
      (∫⁻ ω, W ω ∂P) / r ≤ ENNReal.ofReal (ε.toReal / 2) := by
    have hsmall := hwindowSmall
    rw [← hwindowEq v] at hsmall
    simpa [W, r] using hsmall
  calc
    (∫⁻ ω, G ω ∂P) / r ≤ (∫⁻ ω, W ω ∂P) / r +
        ∫⁻ ω, (X ω / a + 1) *
          ({ω' | ENNReal.ofReal (a₀ * M) ≤ X ω'}.indicator
            (fun _ => (1 : ℝ≥0∞)) ω) ∂P := hlintegral
    _ ≤ ENNReal.ofReal (ε.toReal / 2) + ENNReal.ofReal (ε.toReal / 2) :=
      add_le_add hwindowSmall' htail
    _ = ε := by
      calc
        ENNReal.ofReal (ε.toReal / 2) + ENNReal.ofReal (ε.toReal / 2) =
            ENNReal.ofReal (ε.toReal / 2 + ε.toReal / 2) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        _ = ENNReal.ofReal ε.toReal := by congr 1; ring
        _ = ε := ENNReal.ofReal_toReal htop

/-- **Intersection with the line, in probability**: `|Geo(0, v) ∩ L_{0,v}|/|v| → 0` in probability. -/
theorem tendsto_line_intersection_probability (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun v : ℤ × ℤ => P {ω | ENNReal.ofReal (ε * ‖toPlane v‖) <
        (({z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧ z ∈ p.support) ∧
          ∃ t : ℝ, toPlane z = t • toPlane v}.encard : ℕ∞) : ℝ≥0∞)}) cofinite (𝓝 0) := by
  obtain ⟨μ, hμ, -, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  obtain ⟨c, hc, hcμ⟩ := Convex.exists_pos_mul_norm_le μ.2
  obtain ⟨C, hC0, hCμ⟩ := Convex.exists_le_mul_norm μ.1
  let M : ℝ := 3 * C / c + 1
  have hM0 : 0 ≤ M := by
    dsimp [M]
    positivity
  have hM1 : 1 ≤ M := by
    dsimp [M]
    have hratio : 0 ≤ C / c := div_nonneg hC0 hc.le
    have hmul : 3 * C / c = 3 * (C / c) := by ring
    rw [hmul]
    linarith
  have hMratio : 2 * C / c + 1 ≤ M := by
    dsimp [M]
    have hratio : 0 ≤ C / c := div_nonneg hC0 hc.le
    have hmul₁ : 2 * C / c = 2 * (C / c) := by ring
    have hmul₂ : 3 * C / c = 3 * (C / c) := by ring
    rw [hmul₁, hmul₂]
    linarith

  let shapeBad : ℝ → Set Config := fun R =>
    {ω | ∃ z : ℤ × ℤ, R ≤ ‖toPlane z‖ ∧
      (c / 2) * ‖toPlane z‖ < |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)|}
  have hshapeBadMeas (R : ℝ) : MeasurableSet (shapeBad R) := by
    have hset : shapeBad R = ⋃ z : ℤ × ℤ, ⋃ (_ : R ≤ ‖toPlane z‖),
        {ω | (c / 2) * ‖toPlane z‖ <
          |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)|} := by
      ext ω
      simp [shapeBad]
    rw [hset]
    refine MeasurableSet.iUnion fun z => MeasurableSet.iUnion fun _ => ?_
    exact measurableSet_lt measurable_const
      (continuous_abs.measurable.comp
        ((Shape.measurable_passageTime_real 0 z).sub measurable_const))
  have hshapeBadAnti : Antitone shapeBad := by
    intro R R' hRR' ω hω
    rcases hω with ⟨z, hz, hdev⟩
    exact ⟨z, hRR'.trans hz, hdev⟩
  have hshapeBadIntersection : P (⋂ R : ℝ, shapeBad R) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hμ)
    intro hconv
    have hev := hconv.eventually (Iio_mem_nhds (by positivity : 0 < c / 2))
    rw [Filter.eventually_cofinite] at hev
    obtain ⟨R, hR⟩ := (hev.image fun z => ‖toPlane z‖).bddAbove
    obtain ⟨z, hz, hdev⟩ := Set.mem_iInter.1 hω (max R 1 + 1)
    have hzpos : 0 < ‖toPlane z‖ := by linarith [le_max_right R 1]
    have hz' : c / 2 ≤
        |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖ := by
      rw [le_div_iff₀ hzpos]
      exact hdev.le
    have := hR ⟨z, not_lt.2 hz', rfl⟩
    linarith [le_max_left R 1]
  have hshapeBadLimit : Tendsto (fun R : ℝ => P (shapeBad R)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := P)
      (fun R => (hshapeBadMeas R).nullMeasurableSet) hshapeBadAnti
      ⟨0, measure_ne_top _ _⟩
    rw [hshapeBadIntersection] at h
    exact h
  have hshapeBadAlong : Tendsto (fun v : ℤ × ℤ => P (shapeBad ‖toPlane v‖))
      cofinite (𝓝 0) :=
    hshapeBadLimit.comp Shape.tendsto_norm_toPlane_cofinite

  let lineCount : (ℤ × ℤ) → Config → ℝ≥0∞ := fun v ω =>
    (((lowerBound_lineSet v ω).encard : ℕ∞) : ℝ≥0∞)
  let windowCount : (ℤ × ℤ) → Config → ℝ≥0∞ := fun v ω =>
    (((lowerBound_lineWindowSet M v ω).encard : ℕ∞) : ℝ≥0∞)
  let windowMoment : (ℤ × ℤ) → ℝ≥0∞ := fun v => ∫⁻ ω, windowCount v ω ∂P
  change Tendsto (fun v => P {ω | ENNReal.ofReal (ε * ‖toPlane v‖) < lineCount v ω})
    cofinite (𝓝 0)
  have hwindow := tendsto_line_window_intersection P hP M
  have hwindowRatio : Tendsto
      (fun v : ℤ × ℤ => windowMoment v / ENNReal.ofReal ‖toPlane v‖) cofinite (𝓝 0) := by
    simpa [windowMoment, windowCount, lowerBound_lineWindowSet, geoVertexEvent] using hwindow
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  rcases eq_or_ne δ ∞ with htop | htop
  · subst δ
    exact Eventually.of_forall fun _ => le_top
  have hδhalf : 0 < δ / 2 := ENNReal.div_pos hδ.ne' (by norm_num)
  have ha : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.2 hε
  have hbadEventually := (ENNReal.tendsto_nhds_zero.mp hshapeBadAlong) (δ / 2) hδhalf
  have hratioEventually := (ENNReal.tendsto_nhds_zero.mp hwindowRatio)
    (δ / 2 * ENNReal.ofReal ε) (ENNReal.mul_pos hδhalf.ne' ha.ne')
  have hnormEventually : ∀ᶠ v : ℤ × ℤ in cofinite, 1 ≤ ‖toPlane v‖ :=
    Shape.tendsto_norm_toPlane_cofinite.eventually (eventually_ge_atTop 1)
  filter_upwards [hbadEventually, hratioEventually, hnormEventually] with v hbadSmall hratioSmall hnorm
  let n : ℝ := ‖toPlane v‖
  let r : ℝ≥0∞ := ENNReal.ofReal n
  let a : ℝ≥0∞ := ENNReal.ofReal ε
  let threshold : ℝ≥0∞ := ENNReal.ofReal (ε * n)
  have hnormM : n ≤ M * n := by
    calc
      n = 1 * n := by ring
      _ ≤ M * n := mul_le_mul_of_nonneg_right hM1 (norm_nonneg _)
  have hn0 : 0 < n := by dsimp [n]; linarith
  have hr0 : r ≠ 0 := (ENNReal.ofReal_pos.2 hn0).ne'
  have hra0 : a ≠ 0 := ha.ne'
  have hrTop : r ≠ ∞ := ENNReal.ofReal_ne_top
  have hthreshold0 : threshold ≠ 0 := (ENNReal.ofReal_pos.2 (mul_pos hε hn0)).ne'
  have hthresholdTop : threshold ≠ ∞ := ENNReal.ofReal_ne_top
  have hthreshold : a * r = threshold := by
    dsimp [a, r, threshold, n]
    exact (ENNReal.ofReal_mul hε.le).symm

  have hlineSubset (ω : Config) (hω : ω ∉ shapeBad n) :
      lowerBound_lineSet v ω ⊆ lowerBound_lineWindowSet M v ω := by
    intro z hz
    rcases hz with ⟨hgeo, hline⟩
    have hcoord : |(z.1 : ℝ)| ≤ ‖toPlane z‖ ∧ |(z.2 : ℝ)| ≤ ‖toPlane z‖ := by
      have h0 := Convex.abs_apply_le_norm (toPlane z) 0
      have h1 := Convex.abs_apply_le_norm (toPlane z) 1
      exact ⟨by simpa only [Shape.toPlane_apply_zero] using h0,
        by simpa only [Shape.toPlane_apply_one] using h1⟩
    have hshapeError (y : ℤ × ℤ) (hy : n ≤ ‖toPlane y‖) :
        |(passageTime ω 0 y : ℝ) - μ.1 (toPlane y)| ≤ (c / 2) * ‖toPlane y‖ := by
      by_contra h
      exact hω ⟨y, hy, lt_of_not_ge h⟩
    have hnormBound : ‖toPlane z‖ ≤ M * n := by
      by_contra hnorm
      have hlarge : n < ‖toPlane z‖ := hnormM.trans_lt (lt_of_not_ge hnorm)
      obtain ⟨p, hp, hmem⟩ := hgeo
      have hpass := AhlbergHoffman.A2.passageTime_le_of_mem_support ω p hmem
      have hT : (passageTime ω 0 z : ℝ) ≤ (passageTime ω 0 v : ℝ) := by
        calc
          (passageTime ω 0 z : ℝ) ≤ (walkCost ω p : ℝ) := by exact_mod_cast hpass
          _ = (passageTime ω 0 v : ℝ) := by exact_mod_cast hp
      have hlow : (c / 2) * ‖toPlane z‖ ≤ (passageTime ω 0 z : ℝ) := by
        have hzerr := hshapeError z hlarge.le
        have hzerrLower := neg_le_of_abs_le hzerr
        have hμz := hcμ (toPlane z)
        nlinarith
      have hupp : (passageTime ω 0 v : ℝ) ≤ (C + c / 2) * n := by
        have hverr := hshapeError v le_rfl
        have hverrUpper := le_of_abs_le hverr
        have hμv := hCμ (toPlane v)
        dsimp [n]
        nlinarith
      have hcoeff : c / 2 * (2 * C / c + 1) = C + c / 2 := by
        field_simp [hc.ne']
      have hmul : (c / 2) * ‖toPlane z‖ ≤
          (c / 2) * ((2 * C / c + 1) * n) := by
        calc
          (c / 2) * ‖toPlane z‖ ≤ (C + c / 2) * n := hlow.trans (hT.trans hupp)
          _ = (c / 2) * ((2 * C / c + 1) * n) := by rw [← hcoeff]; ring
      have hnormSmall : ‖toPlane z‖ ≤ (2 * C / c + 1) * n :=
        le_of_mul_le_mul_left hmul (by positivity)
      have hnormSmall' : ‖toPlane z‖ ≤ M * n :=
        hnormSmall.trans (mul_le_mul_of_nonneg_right hMratio (norm_nonneg _))
      exact (not_lt_of_ge hnormSmall') (lt_of_not_ge hnorm)
    exact ⟨hgeo, hline, hcoord.1.trans hnormBound, hcoord.2.trans hnormBound⟩

  have hcountMono (ω : Config) (hω : ω ∉ shapeBad n) : lineCount v ω ≤ windowCount v ω := by
    have henc := Set.encard_mono (hlineSubset ω hω)
    change ((lowerBound_lineSet v ω).encard : ℝ≥0∞) ≤
      ((lowerBound_lineWindowSet M v ω).encard : ℝ≥0∞)
    exact_mod_cast henc
  have hcover : {ω | threshold < lineCount v ω} ⊆
      shapeBad n ∪ {ω | threshold < windowCount v ω} := by
    intro ω hω
    by_cases hbad : ω ∈ shapeBad n
    · exact Or.inl hbad
    · exact Or.inr (lt_of_lt_of_le hω (hcountMono ω hbad))
  have hwindowMomentBound : windowMoment v ≤ (δ / 2) * threshold := by
    have hratio : windowMoment v / r ≤ (δ / 2) * a := by
      simpa [n, r, a] using hratioSmall
    have hmul : windowMoment v ≤ ((δ / 2) * a) * r :=
      (ENNReal.div_le_iff hr0 hrTop).1 hratio
    calc
      windowMoment v ≤ ((δ / 2) * a) * r := hmul
      _ = (δ / 2) * (a * r) := by ac_rfl
      _ = (δ / 2) * threshold := by rw [hthreshold]
  have hwindowProbability : P {ω | threshold < windowCount v ω} ≤ δ / 2 := by
    calc
      P {ω | threshold < windowCount v ω} ≤ P {ω | threshold ≤ windowCount v ω} :=
        measure_mono (show {ω | threshold < windowCount v ω} ⊆
            {ω | threshold ≤ windowCount v ω} from by
          intro ω hω
          simp only [Set.mem_ofPred_eq] at hω ⊢
          exact hω.le)
      _ ≤ windowMoment v / threshold :=
        MeasureTheory.meas_ge_le_lintegral_div
          (measurable_lowerBound_lineWindow_count M hM0 v).aemeasurable hthreshold0
          hthresholdTop
      _ ≤ δ / 2 := (ENNReal.div_le_iff hthreshold0 hthresholdTop).2 hwindowMomentBound
  calc
    P {ω | threshold < lineCount v ω} ≤ P (shapeBad n) +
        P {ω | threshold < windowCount v ω} := by
          calc
            _ ≤ P (shapeBad n ∪ {ω | threshold < windowCount v ω}) := measure_mono hcover
            _ ≤ P (shapeBad n) + P {ω | threshold < windowCount v ω} := measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hbadSmall hwindowProbability
    _ = δ := ENNReal.add_halves δ

end AhlbergHoffman.A2.PartC
