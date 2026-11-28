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
# Proof of `AhlbergHoffman.A2.geodesic_line_intersection_of_lowerBound`

The statement is the same as that of `AhlbergHoffman/A2/Surface/Main/LineIntersectionOfLowerBound.lean`. The proof assembles the lemmas of this development.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology
open AhlbergHoffman.A2.PartC

namespace AhlbergHoffman.A2.Prescribed.Main

/-- **Corollary 1.2 (b), second part**. Under A2, if `P(ω_e ≥ a₀) = 1` for a
constant `a₀ > 0`, then `E|Geo(0, v) ∩ L_{0,v}| = o(|v|)` as `|v| → ∞`. -/
theorem geodesic_line_intersection_of_lowerBound (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (a₀ : ℝ) (ha₀ : 0 < a₀) (hlow : ∀ e : Edge, P {ω | a₀ ≤ (ω e : ℝ)} = 1) :
    Tendsto (fun v : ℤ × ℤ => (∫⁻ ω, (({z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧
        z ∈ p.support) ∧ ∃ t : ℝ, toPlane z = t • toPlane v}.encard : ℕ∞) : ℝ≥0∞) ∂P) /
        ENNReal.ofReal ‖toPlane v‖) cofinite (𝓝 0) :=
  by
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
  have hwindow := geodesic_line_window_intersection P hP M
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

end AhlbergHoffman.A2.Prescribed.Main
