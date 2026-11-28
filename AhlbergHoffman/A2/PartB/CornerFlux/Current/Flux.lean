/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Current.Signed

/-!
# The signed flux through an edge
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux

open Contour CrossingState Cur

variable {L : Config → ℝ} {B : Config → ℝ → Cocycle}

theorem ofReal_eq_ofReal_max (x : ℝ) : ENNReal.ofReal x = ENNReal.ofReal (max x 0) := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]

/-- A strip integral is the integral of the positive part. -/
theorem lintegral_strip_eq (P : Measure Config) [IsProbabilityMeasure P]
    (g : Config → ℝ → ℝ) (hint : ∀ᵐ ω ∂P, IntegrableOn (fun t => g ω t) (Ioc 0 (L ω)))
    (hF : Integrable (fun ω => ∫ t in Ioc 0 (L ω), max (g ω t) 0) P) :
    ∫⁻ ω, (∫⁻ t in Ioo 0 (L ω), ENNReal.ofReal (g ω t)) ∂P =
      ENNReal.ofReal (∫ ω, (∫ t in Ioc 0 (L ω), max (g ω t) 0) ∂P) := by
  have hnn : 0 ≤ᵐ[P] fun ω => ∫ t in Ioc 0 (L ω), max (g ω t) 0 :=
    Filter.Eventually.of_forall fun ω => setIntegral_nonneg measurableSet_Ioc fun t _ =>
      le_max_right _ _
  rw [ofReal_integral_eq_lintegral_ofReal hF hnn]
  refine lintegral_congr_ae ?_
  filter_upwards [hint] with ω hω
  rw [setLIntegral_congr Ioo_ae_eq_Ioc,
    ofReal_integral_eq_lintegral_ofReal hω.pos_part
      (Filter.Eventually.of_forall fun t => le_max_right _ _)]
  exact lintegral_congr fun t => ofReal_eq_ofReal_max _

theorem integrable_posPart_strip (P : Measure Config) [IsProbabilityMeasure P]
    (hL : Measurable L) (g : Config → ℝ → ℝ) (hg : Measurable (fun q : Config × ℝ => g q.1 q.2))
    (hint : ∀ᵐ ω ∂P, IntegrableOn (fun t => g ω t) (Ioc 0 (L ω)))
    {C : Config → ℝ} (hC : Integrable C P)
    (hbd : ∀ᵐ ω ∂P, ∫ t in Ioc 0 (L ω), |g ω t| ≤ C ω) :
    Integrable (fun ω => ∫ t in Ioc 0 (L ω), max (g ω t) 0) P := by
  have hm : Measurable (fun ω => ∫ t in Ioc 0 (L ω), max (g ω t) 0) :=
    Marked.measurable_setIntegral_Ioc (G := fun q : Config × ℝ => max (g q.1 q.2) 0)
      (hg.max measurable_const) (lo := fun _ => 0) (hi := L) measurable_const hL
  refine hC.mono' hm.aestronglyMeasurable ?_
  filter_upwards [hint, hbd] with ω h1 h2
  have h0 : 0 ≤ ∫ t in Ioc 0 (L ω), max (g ω t) 0 :=
    setIntegral_nonneg measurableSet_Ioc fun t _ => le_max_right _ _
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  refine le_trans (setIntegral_mono_on h1.pos_part h1.abs measurableSet_Ioc fun t _ => ?_) h2
  rcases le_total 0 (g ω t) with h | h
  · rw [max_eq_left h, abs_of_nonneg h]
  · rw [max_eq_right h]; exact abs_nonneg _

theorem integrable_endpoint_diff (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {Ga Gb : Config → Vertex → Ray} {τ : Config → ℕ → ℝ}
    {σ : Config → ℕ → Ray} {Ba Bb : Config → Cocycle}
    (hfam : MeasurablePathFamily P L B τ σ Ba Bb)
    (hpath : ∀ᵐ ω ∂P, VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω))
    (z : Vertex) : Integrable (fun ω => Bb ω 0 z - Ba ω 0 z) P := by
  refine ((integrable_passageTime_of_moment' hP.moment 0 z).const_mul 2).mono'
    ((hfam.right_measurable 0 z).sub (hfam.left_measurable 0 z)).aestronglyMeasurable ?_
  filter_upwards [hpath] with ω hω
  have h1 := hω.dominated (L ω) ⟨hω.length_pos.le, le_rfl⟩ 0 z
  have h2 := hω.dominated 0 ⟨le_rfl, hω.length_pos.le⟩ 0 z
  rw [hω.right_endpoint] at h1
  rw [hω.left_endpoint] at h2
  rw [Real.norm_eq_abs]
  calc |Bb ω 0 z - Ba ω 0 z| ≤ |Bb ω 0 z| + |Ba ω 0 z| := abs_sub _ _
    _ ≤ 2 * (passageTime ω 0 z : ℝ) := by linarith

theorem toReal_outSet_sub_inSet (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} {Ga Gb : Config → Vertex → Ray}
    {τ : Config → ℕ → ℝ} {σ : Config → ℕ → Ray} {Ba Bb : Config → Cocycle}
    (hfam : MeasurablePathFamily P L B τ σ Ba Bb)
    (hpath : ∀ᵐ ω ∂P, VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω))
    (hmeans : ∀ z, ∫ ω, Bb ω 0 z - Ba ω 0 z ∂P = (b - a) (toPlane z)) (i : Fin 4) :
    (levelMeasure P L (OutSet L B i)).toReal - (levelMeasure P L (InSet L B i)).toReal =
      -((b - a) (toPlane (corner 0 (i + 1))) - (b - a) (toPlane (corner 0 i))) := by
  have hd := hfam.deriv_measurable
  have hL := hfam.length_measurable
  set x := corner 0 i with hx
  set y := corner 0 (i + 1) with hy
  have hmeasP : ∀ ω z, Measurable (fun t => Profile B ω t z) := fun ω z =>
    (hd 0 z).comp measurable_prodMk_left
  have hint : ∀ᵐ ω ∂P, IntegrableOn (fun t => edgeDrop B i (ω, t)) (Ioc 0 (L ω)) := by
    filter_upwards [hpath] with ω hω
    refine ((integrableOn_profile_diff hω (hmeasP ω) x y).neg).congr_fun (fun t _ => ?_)
      measurableSet_Ioc
    simp only [Pi.neg_apply, edgeDrop, hx, hy]
    ring
  have hT : Integrable (fun ω => 4 * (passageTime ω x y : ℝ)) P :=
    (integrable_passageTime_of_moment' hP.moment x y).const_mul 4
  have hbd : ∀ᵐ ω ∂P, ∫ t in Ioc 0 (L ω), |edgeDrop B i (ω, t)| ≤ 4 * (passageTime ω x y : ℝ) := by
    filter_upwards [hpath] with ω hω
    have h := (derivative_integrals hω x y).1
    rw [intervalIntegral.integral_of_le hω.length_pos.le] at h
    refine le_trans (le_of_eq ?_) h
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    simp only [edgeDrop]
    exact abs_sub_comm _ _
  have hmg : Measurable (fun q : Config × ℝ => edgeDrop B i q) := measurable_edgeDrop hd i
  have hFp := integrable_posPart_strip P hL (fun ω t => edgeDrop B i (ω, t)) hmg hint hT hbd
  have hFm := integrable_posPart_strip P hL (fun ω t => - edgeDrop B i (ω, t)) hmg.neg
    (hint.mono (fun ω h => h.neg)) hT (by
      filter_upwards [hbd] with ω h
      simpa only [abs_neg] using h)
  have h1 : levelMeasure P L (OutSet L B i) =
      ENNReal.ofReal (∫ ω, (∫ t in Ioc 0 (L ω), max (edgeDrop B i (ω, t)) 0) ∂P) := by
    rw [levelMeasure_fibre P hL (measurableSet_outSet hd hL i) (edgeDrop B i) (fibre_outSet i)]
    exact lintegral_strip_eq P (fun ω t => edgeDrop B i (ω, t)) hint hFp
  have h2 : levelMeasure P L (InSet L B i) =
      ENNReal.ofReal (∫ ω, (∫ t in Ioc 0 (L ω), max (- edgeDrop B i (ω, t)) 0) ∂P) := by
    rw [levelMeasure_fibre P hL (measurableSet_inSet hd hL i) (fun q => - edgeDrop B i q)
      (fibre_inSet i)]
    exact lintegral_strip_eq P (fun ω t => - edgeDrop B i (ω, t)) (hint.mono (fun ω h => h.neg)) hFm
  have hn1 : 0 ≤ ∫ ω, (∫ t in Ioc 0 (L ω), max (edgeDrop B i (ω, t)) 0) ∂P :=
    integral_nonneg fun ω => setIntegral_nonneg measurableSet_Ioc fun t _ => le_max_right _ _
  have hn2 : 0 ≤ ∫ ω, (∫ t in Ioc 0 (L ω), max (- edgeDrop B i (ω, t)) 0) ∂P :=
    integral_nonneg fun ω => setIntegral_nonneg measurableSet_Ioc fun t _ => le_max_right _ _
  rw [h1, h2, ENNReal.toReal_ofReal hn1, ENNReal.toReal_ofReal hn2, ← integral_sub hFp hFm]
  have hae : ∀ᵐ ω ∂P, ((∫ t in Ioc 0 (L ω), max (edgeDrop B i (ω, t)) 0) -
      ∫ t in Ioc 0 (L ω), max (- edgeDrop B i (ω, t)) 0) =
      -(Bb ω 0 y - Ba ω 0 y) + (Bb ω 0 x - Ba ω 0 x) := by
    filter_upwards [hpath, hint] with ω hω hi
    have hi2 : IntegrableOn (fun t => - edgeDrop B i (ω, t)) (Ioc 0 (L ω)) := hi.neg
    rw [← integral_sub hi.pos_part hi2.pos_part]
    have hg : ∀ t, max (edgeDrop B i (ω, t)) 0 - max (- edgeDrop B i (ω, t)) 0 =
        -(Profile B ω t y - Profile B ω t x) := fun t => by
      rw [max_zero_sub_max_neg_zero_eq_self]; simp only [edgeDrop]; ring
    simp_rw [hg]
    have hdi : ∫ t in (0:ℝ)..(L ω), (Profile B ω t y - Profile B ω t x) =
        Bb ω x y - Ba ω x y := (derivative_integrals hω x y).2
    rw [integral_neg, ← intervalIntegral.integral_of_le hω.length_pos.le, hdi]
    have e1 := (hω.additive (L ω) ⟨hω.length_pos.le, le_rfl⟩).eq_sub x y
    have e2 := (hω.additive 0 ⟨le_rfl, hω.length_pos.le⟩).eq_sub x y
    rw [hω.right_endpoint] at e1
    rw [hω.left_endpoint] at e2
    rw [e1, e2]
    ring
  have hI1 : Integrable (fun ω => -(Bb ω 0 y - Ba ω 0 y)) P :=
    (integrable_endpoint_diff P hP hfam hpath y).neg
  rw [integral_congr_ae hae, integral_add hI1
    (integrable_endpoint_diff P hP hfam hpath x), integral_neg, hmeans y, hmeans x]
  ring

end AhlbergHoffman.A2.PartB.CornerFlux
