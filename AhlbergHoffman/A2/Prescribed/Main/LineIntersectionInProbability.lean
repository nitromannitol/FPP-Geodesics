/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Main.Slopes
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem
public import AhlbergHoffman.A2.PartC.LineCountAux
public import AhlbergHoffman.A2.PartC.LineCountAux.Window
public import AhlbergHoffman.A2.PartC.LineCountAux.LowerBoundCount
public import AhlbergHoffman.A2.PartC.LineCountAux.LowerBoundMoment
public import AhlbergHoffman.A2.Core
public import Mathlib.Analysis.Convex.Segment
public import AhlbergHoffman.A2.Prescribed.Main.MidpointDecay
public import AhlbergHoffman.A2.Prescribed.Main.LineWindowIntersection

/-!
# Proof of `AhlbergHoffman.A2.geodesic_line_intersection_tendsto_probability`

The statement is the same as that of `AhlbergHoffman/A2/Surface/Main/LineIntersectionInProbability.lean`. The proof assembles the lemmas of this development.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology
open AhlbergHoffman.A2.PartC

namespace AhlbergHoffman.A2.Prescribed.Main

/-- **Corollary 1.2 (c)**. Under A2, `|Geo(0, v) ∩ L_{0,v}| / |v| → 0` in
probability as `|v| → ∞`: for every `ε > 0`, `P(|Geo(0, v) ∩ L_{0,v}| > ε|v|) → 0`. -/
theorem geodesic_line_intersection_tendsto_probability (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun v : ℤ × ℤ => P {ω | ENNReal.ofReal (ε * ‖toPlane v‖) <
        (({z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧ z ∈ p.support) ∧
          ∃ t : ℝ, toPlane z = t • toPlane v}.encard : ℕ∞) : ℝ≥0∞)}) cofinite (𝓝 0) :=
  by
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
  have hwindow := geodesic_line_window_intersection P hP M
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

end AhlbergHoffman.A2.Prescribed.Main
