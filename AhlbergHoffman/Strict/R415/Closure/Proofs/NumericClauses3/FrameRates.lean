/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses3.FrameClauses
import Mathlib.Tactic

/-! # Rates and endpoint inequalities of the witness

* `variationRate ≤ V′/50` and `badFineRate ≤ A′/1000` from the caps on `εy, εf` and `‖φ‖ ≤ fb`;
  `rowSizeRate < R′` from `frameStepBound φ ≤ 2 fb + 1`.
* The row and rate tolerances are capped by `a₀, η, δ` with factors `1/100`, and the endpoint
  coordinate `φ(e)₀ ∈ [1/2, 2]`; this gives the corresponding numeric clauses.
-/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses3
open Integrator Recipes Recipes.Access Extraction

/-! ### Real-number cores -/

theorem variation_core {σ V c εf B nφ s : ℝ} (hσ : 0 < σ) (hV : 0 < V) (hc : 0 < c)
    (hεf0 : 0 ≤ εf) (hεf : εf ≤ σ*V*c/(1000*(1+σ/(σ-σ/2))*(B+1))) (hB : 0 ≤ B)
    (hn0 : 0 ≤ nφ) (hn : nφ ≤ B) (hs : s < 1/4) :
    (1 + σ/(σ-σ/2)) * (σ*V/(100*(1+σ/(σ-σ/2))) + (s + 1) * nφ / c * εf) / σ ≤ V/50 := by
  have h2 : σ/(σ-σ/2) = 2 := by field_simp; ring
  rw [h2] at hεf ⊢
  have e1 : (s+1)*nφ ≤ (5/4)*(B+1) := by
    linarith only [hn, mul_le_mul_of_nonneg_left hs.le hn0]
  have e2 : εf*(3000*(B+1)) ≤ σ*V*c := by
    rw [show (1000:ℝ)*(1+2)*(B+1) = 3000*(B+1) by ring] at hεf
    exact (le_div_iff₀ (by positivity)).1 hεf
  have e3 : (s+1)*nφ*εf ≤ σ*V*c/2400 := by
    calc (s+1)*nφ*εf ≤ (5/4)*(B+1)*εf := mul_le_mul_of_nonneg_right e1 hεf0
      _ = (εf*(3000*(B+1)))/2400 := by ring
      _ ≤ σ*V*c/2400 := div_le_div_of_nonneg_right e2 (by norm_num)
  have hT : (s+1)*nφ/c*εf ≤ σ*V/2400 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc]
    linarith
  rw [div_le_iff₀ hσ]
  have hσV : 0 < σ*V := mul_pos hσ hV
  linarith only [hT, hσV]

theorem badFine_core {εf A c ϱ B nφ : ℝ} (hc : 0 < c) (hϱ : 0 < ϱ) (hB : 0 ≤ B)
    (hn : nφ ≤ B) (hεf0 : 0 ≤ εf) (hεf : εf ≤ A*c*ϱ/(1000*(B+1))) :
    εf / (c * ϱ / nφ) ≤ A/1000 := by
  rw [div_div_eq_mul_div, div_le_iff₀ (mul_pos hc hϱ)]
  have e1 : εf*(1000*(B+1)) ≤ A*c*ϱ := (le_div_iff₀ (by positivity)).1 hεf
  have e2 : εf*nφ ≤ εf*(B+1) := mul_le_mul_of_nonneg_left (by linarith) hεf0
  linarith only [e1, e2]

theorem frameStepBound_le (φ : Plane ≃L[ℝ] (Fin 2 → ℝ)) :
    Geometry.frameStepBound φ ≤ 2 * ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ + 1 := by
  unfold Geometry.frameStepBound
  have hx : ‖toPlane (1, 0)‖ ≤ 1 :=
    (Geometry.norm_le_planeL1 _).trans (by simp [planeL1, toPlane])
  have hy : ‖toPlane (0, 1)‖ ≤ 1 :=
    (Geometry.norm_le_planeL1 _).trans (by simp [planeL1, toPlane])
  have h1 := (φ : Plane →L[ℝ] (Fin 2 → ℝ)).le_opNorm (toPlane (1, 0))
  have h2 := (φ : Plane →L[ℝ] (Fin 2 → ℝ)).le_opNorm (toPlane (0, 1))
  have hn := norm_nonneg (φ : Plane →L[ℝ] (Fin 2 → ℝ))
  have h3 : ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ * ‖toPlane (1, 0)‖ ≤
      ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ * 1 := mul_le_mul_of_nonneg_left hx hn
  have h4 : ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ * ‖toPlane (0, 1)‖ ≤
      ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ * 1 := mul_le_mul_of_nonneg_left hy hn
  change ‖φ (toPlane (1, 0))‖ + ‖φ (toPlane (0, 1))‖ + 1 ≤ _
  have e1 : ‖φ (toPlane (1, 0))‖ ≤ ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ * ‖toPlane (1, 0)‖ := h1
  have e2 : ‖φ (toPlane (0, 1))‖ ≤ ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ * ‖toPlane (0, 1)‖ := h2
  linarith

theorem planeL1_orientEnd_le {μ : PlaneNorm} (f : FlatFace μ) (o : Fin 2) :
    planeL1 (orientEnd f o) ≤ planeL1 f.a + planeL1 f.b := by
  have ha : 0 ≤ planeL1 f.a := by unfold planeL1; positivity
  have hb : 0 ≤ planeL1 f.b := by unfold planeL1; positivity
  unfold orientEnd
  split_ifs <;> linarith

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
  (f : FlatFace μ) (r : Request ((sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
  (o : Fin 2)
  (hex : ∃ g : RoadGeometry f,
    sourceFramePredicate f r.s (sourceFramePrecision hPF hp hMoment hμ f r) g)

local notation "SOD" => sourceOrderedData hPF hp hMoment hμ

/-! ### Rate clauses -/

theorem εf_le_variationCap : ((SOD).fine f r o).εf ≤
    ((SOD).fine f r o).σ*((SOD).fine f r o).V'*((SOD).fine f r o).cμ/
      (1000*(1+((SOD).fine f r o).σ/(((SOD).fine f r o).σ-((SOD).fine f r o).σ/2))*
        (sourceFrameBudget f+1)) := by
  have h := fine_εf hPF hp hMoment hμ f r o
  rw [fine_bb] at h
  rw [h]
  exact (min_le_right _ _).trans (min_le_left _ _)

theorem εf_le_badCap : ((SOD).fine f r o).εf ≤
    ((SOD).fine f r o).A'*((SOD).fine f r o).cμ*((SOD).fine f r o).ϱ/
      (1000*(sourceFrameBudget f+1)) := by
  rw [fine_εf]
  exact (min_le_right _ _).trans (min_le_right _ _)

include hex in
theorem variationRate_le :
    variationRate (orientedFrame ((SOD).schedule.plan f r).g o) ((SOD).fine f r o).σ
      ((SOD).fine f r o).bb ((SOD).fine f r o).εy (((SOD).schedule.plan f r).g.s : ℝ)
      ((SOD).fine f r o).cμ ((SOD).fine f r o).εf ≤ ((SOD).fine f r o).V' / 50 := by
  have h := variation_core (fine_σ_pos hPF hp hMoment hμ f r o) (fine_V'_pos hPF hp hMoment hμ f r o)
    (fine_cμ_pos hPF hp hMoment hμ f r o) (fine_εf_nonneg hPF hp hMoment hμ f r o)
    (εf_le_variationCap hPF hp hMoment hμ f r o) (sourceFrameBudget_pos f).le (norm_nonneg _)
    (norm_oriented_le hPF hp hMoment hμ f r o hex)
    (s_lt_quarter ((SOD).schedule.plan f r).g)
  unfold variationRate
  rw [fine_εy, fine_bb]
  exact h

include hex in
theorem variationRate_lt :
    variationRate (orientedFrame ((SOD).schedule.plan f r).g o) ((SOD).fine f r o).σ
      ((SOD).fine f r o).bb ((SOD).fine f r o).εy (((SOD).schedule.plan f r).g.s : ℝ)
      ((SOD).fine f r o).cμ ((SOD).fine f r o).εf < ((SOD).fine f r o).V' := by
  have h := variationRate_le hPF hp hMoment hμ f r o hex
  have := fine_V'_pos hPF hp hMoment hμ f r o
  linarith

include hex in
theorem variation_badFine_lt :
    variationRate (orientedFrame ((SOD).schedule.plan f r).g o) ((SOD).fine f r o).σ
        ((SOD).fine f r o).bb ((SOD).fine f r o).εy (((SOD).schedule.plan f r).g.s : ℝ)
        ((SOD).fine f r o).cμ ((SOD).fine f r o).εf +
      3 * badFineRate (orientedFrame ((SOD).schedule.plan f r).g o) ((SOD).fine f r o).εf
        ((SOD).fine f r o).cμ ((SOD).fine f r o).ϱ < ((SOD).fine f r o).A' := by
  have h1 := variationRate_le hPF hp hMoment hμ f r o hex
  have hA := fine_A'_pos hPF hp hMoment hμ f r o
  have hV : ((SOD).fine f r o).V' ≤ ((SOD).fine f r o).A' / 2 := by
    rw [fine_V']
    exact min_le_left _ _
  have h2 : badFineRate (orientedFrame ((SOD).schedule.plan f r).g o) ((SOD).fine f r o).εf
      ((SOD).fine f r o).cμ ((SOD).fine f r o).ϱ ≤ ((SOD).fine f r o).A' / 1000 :=
    badFine_core (fine_cμ_pos hPF hp hMoment hμ f r o) (fine_ϱ_pos hPF hp hMoment hμ f r o)
      (sourceFrameBudget_pos f).le (norm_oriented_le hPF hp hMoment hμ f r o hex)
      (fine_εf_nonneg hPF hp hMoment hμ f r o) (εf_le_badCap hPF hp hMoment hμ f r o)
  linarith

include hex in
theorem rowSizeRate_lt :
    rowSizeRate (orientedFrame ((SOD).schedule.plan f r).g o) (((SOD).schedule.plan f r).g.s : ℝ)
      ((SOD).fine f r o).σ (lengthConstant P F μ (min p 2)) (planeL1 (orientEnd f o)) <
      ((SOD).fine f r o).R' := by
  have hσ := fine_σ_pos hPF hp hMoment hμ f r o
  have hfb := sourceFrameBudget_pos f
  have hn := norm_oriented_le hPF hp hMoment hμ f r o hex
  have hfs := frameStepBound_le (orientedFrame ((SOD).schedule.plan f r).g o)
  have hfs1 := Geometry.one_le_frameStepBound (orientedFrame ((SOD).schedule.plan f r).g o)
  have hK := one_le_lengthConstant P F μ (min p 2)
  have hla := planeL1_orientEnd_le f o
  have hla0 : 0 ≤ planeL1 (orientEnd f o) := by unfold planeL1; positivity
  have hs := s_lt_quarter ((SOD).schedule.plan f r).g
  have hs0 := s_pos' ((SOD).schedule.plan f r).g
  have hmax : max 0 (lengthConstant P F μ (min p 2)) = lengthConstant P F μ (min p 2) :=
    max_eq_right (by linarith)
  unfold rowSizeRate
  rw [fine_R', hmax]
  set K := lengthConstant P F μ (min p 2)
  set L := planeL1 f.a + planeL1 f.b
  set S := Geometry.frameStepBound (orientedFrame ((SOD).schedule.plan f r).g o)
  set s := (((SOD).schedule.plan f r).g.s : ℝ)
  set B := sourceFrameBudget f
  have e1 : S ≤ 2 * B + 1 := by linarith
  have e2 : K * (planeL1 (orientEnd f o) + 1) ≤ K * (L + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have e3 : S * (K * (planeL1 (orientEnd f o) + 1)) ≤ (2 * B + 1) * (K * (L + 1)) :=
    mul_le_mul e1 e2 (by positivity) (by linarith)
  have e4 : (s + 1) * (S * (K * (planeL1 (orientEnd f o) + 1))) ≤
      (5/4) * ((2 * B + 1) * (K * (L + 1))) :=
    mul_le_mul (by linarith) e3 (by positivity) (by norm_num)
  have e5 : (5/4) * ((2 * B + 1) * (K * (L + 1))) ≤ 10 * (B + 1) * (K + 1) * (L + 1) := by
    have hL : 0 ≤ L := by
      have ha : 0 ≤ planeL1 f.a := by unfold planeL1; positivity
      have hb : 0 ≤ planeL1 f.b := by unfold planeL1; positivity
      linarith
    have hK0 : (0 : ℝ) ≤ K := zero_le_one.trans hK
    linarith only [hfb, hK0, hL, mul_nonneg (mul_nonneg hfb.le hK0) hL, mul_nonneg hfb.le hK0,
      mul_nonneg hfb.le hL, mul_nonneg hK0 hL]
  have e6 : (s + 1) * (S * (K * (planeL1 (orientEnd f o) + 1))) / ((SOD).fine f r o).σ ≤
      10 * (B + 1) * (K + 1) * (L + 1) / ((SOD).fine f r o).σ :=
    div_le_div_of_nonneg_right (e4.trans e5) hσ.le
  linarith

/-! ### Endpoint and tolerance clauses -/

theorem A'_mul_le_a₀ :
    ((1 : ℝ) + ((⌈2 * ((SOD).fine f r o).K⌉₊ + 1 : ℕ) : ℝ)) * ((SOD).fine f r o).A' <
      ((SOD).schedule.plan f r).a₀ := by
  have ha := plan_a₀_pos hPF hp hMoment hμ f r
  have hA := fine_A'_pos hPF hp hMoment hμ f r o
  have h : ((SOD).fine f r o).A' ≤ ((SOD).schedule.plan f r).a₀ /
      (100*((⌈2*((SOD).fine f r o).K⌉₊ : ℝ)+2)) := by
    rw [fine_A']
    exact min_le_left _ _
  rw [le_div_iff₀ (by positivity)] at h
  push_cast
  linarith only [ha, h]

/-- `(1 + q)(⌈2K⌉ + 1) A′ ≤ η/100`. -/
theorem qA'_le_η :
    ((1 : ℝ) + (((SOD).schedule.plan f r).q : ℝ)) *
        ((⌈2 * ((SOD).fine f r o).K⌉₊ + 1 : ℕ) : ℝ) * ((SOD).fine f r o).A' ≤
      ((SOD).fine f r o).η / 100 := by
  have hA := fine_A'_pos hPF hp hMoment hμ f r o
  have h : ((SOD).fine f r o).A' ≤ ((SOD).fine f r o).η /
      (100*((((SOD).schedule.plan f r).q : ℝ)+1)*((⌈2*((SOD).fine f r o).K⌉₊ : ℝ)+2)) := by
    rw [fine_A']
    exact (min_le_right _ _).trans (min_le_left _ _)
  rw [le_div_iff₀ (by positivity)] at h
  push_cast
  have hq : (0 : ℝ) ≤ (((SOD).schedule.plan f r).q : ℝ) := Nat.cast_nonneg _
  have hX : (0 : ℝ) ≤ (⌈2*((SOD).fine f r o).K⌉₊ : ℝ) := Nat.cast_nonneg _
  have e1 : (1 + (((SOD).schedule.plan f r).q : ℝ)) * ((⌈2*((SOD).fine f r o).K⌉₊ : ℝ) + 1) *
      ((SOD).fine f r o).A' ≤ (1 + (((SOD).schedule.plan f r).q : ℝ)) *
        ((⌈2*((SOD).fine f r o).K⌉₊ : ℝ) + 2) * ((SOD).fine f r o).A' := by
    apply mul_le_mul_of_nonneg_right _ hA.le
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith only [h, e1]

include hex in
theorem qA'_lt_ηφ :
    ((1 : ℝ) + (((SOD).schedule.plan f r).q : ℝ)) *
        ((⌈2 * ((SOD).fine f r o).K⌉₊ + 1 : ℕ) : ℝ) * ((SOD).fine f r o).A' <
      ((SOD).fine f r o).η * orientedFrame ((SOD).schedule.plan f r).g o (orientEnd f o) 0 := by
  have h := qA'_le_η hPF hp hMoment hμ f r o
  have hη := fine_η_pos hPF hp hMoment hμ f r o
  have hφ := (end_bounds hPF hp hMoment hμ f r o hex).1
  have : ((SOD).fine f r o).η * (1/2) ≤
      ((SOD).fine f r o).η * orientedFrame ((SOD).schedule.plan f r).g o (orientEnd f o) 0 :=
    mul_le_mul_of_nonneg_left hφ hη.le
  linarith

include hex in
theorem V'_lt_δφ :
    ((SOD).fine f r o).V' <
      ((SOD).fine f r o).δ * orientedFrame ((SOD).schedule.plan f r).g o (orientEnd f o) 0 := by
  have hδ := fine_δ_pos hPF hp hMoment hμ f r o
  have hφ := (end_bounds hPF hp hMoment hμ f r o hex).1
  have h : ((SOD).fine f r o).V' ≤ ((SOD).fine f r o).δ / 100 := by
    rw [fine_V']
    exact min_le_right _ _
  have : ((SOD).fine f r o).δ * (1/2) ≤
      ((SOD).fine f r o).δ * orientedFrame ((SOD).schedule.plan f r).g o (orientEnd f o) 0 :=
    mul_le_mul_of_nonneg_left hφ hδ.le
  linarith

include hex in
theorem c_add_qA'_lt_φ :
    ((SOD).schedule.plan f r).c + ((1 : ℝ) + (((SOD).schedule.plan f r).q : ℝ)) *
        ((⌈2 * ((SOD).fine f r o).K⌉₊ + 1 : ℕ) : ℝ) * ((SOD).fine f r o).A' <
      orientedFrame ((SOD).schedule.plan f r).g o (orientEnd f o) 0 := by
  have h := qA'_le_η hPF hp hMoment hμ f r o
  have hφ := (end_bounds hPF hp hMoment hμ f r o hex).1
  have hη : ((SOD).fine f r o).η ≤ 1/400 := by
    rw [fine_η, plan_c]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num))
  rw [plan_c]
  linarith

include hex in
theorem φ_lt_C :
    orientedFrame ((SOD).schedule.plan f r).g o (orientEnd f o) 0 < ((SOD).schedule.plan f r).C := by
  have hφ := (end_bounds hPF hp hMoment hμ f r o hex).2.1
  rw [plan_C]
  linarith

include hex in
theorem εφ_lt_e :
    ((SOD).fine f r o).ε * orientedFrame ((SOD).schedule.plan f r).g o (orientEnd f o) 0 <
      ((SOD).schedule.plan f r).e := by
  have hφ := (end_bounds hPF hp hMoment hμ f r o hex).2.1
  have hε := fine_ε_pos hPF hp hMoment hμ f r o
  have he := plan_e_pos hPF hp hMoment hμ f r
  have h : ((SOD).fine f r o).ε ≤ ((SOD).schedule.plan f r).e / 100 := by
    rw [fine_ε]
    exact min_le_left _ _
  have : ((SOD).fine f r o).ε * orientedFrame ((SOD).schedule.plan f r).g o (orientEnd f o) 0 ≤
      ((SOD).fine f r o).ε * 2 := mul_le_mul_of_nonneg_left hφ hε.le
  linarith

include hex in
theorem εφ_lt_Cν :
    ((SOD).fine f r o).ε * orientedFrame ((SOD).schedule.plan f r).g o (orientEnd f o) 0 <
      ((SOD).schedule.plan f r).C * ((SOD).schedule.plan f r).ν := by
  have hφ := (end_bounds hPF hp hMoment hμ f r o hex).2.1
  have hε := fine_ε_pos hPF hp hMoment hμ f r o
  have hν := plan_ν_pos hPF hp hMoment hμ f r
  have h : ((SOD).fine f r o).ε ≤ ((SOD).schedule.plan f r).ν / 100 := by
    rw [fine_ε]
    exact min_le_right _ _
  have : ((SOD).fine f r o).ε * orientedFrame ((SOD).schedule.plan f r).g o (orientEnd f o) 0 ≤
      ((SOD).fine f r o).ε * 2 := mul_le_mul_of_nonneg_left hφ hε.le
  rw [plan_C]
  linarith

theorem shape_c_ge : 1000000 ≤ ((SOD).shape f r o).c := by
  have hfb := sourceFrameBudget_pos f
  rw [shape_c]
  have h1 : 1 ≤ (sourceFrameBudget f + 1)^4 := one_le_pow₀ (by linarith)
  have h2 : 1 ≤ max 0 (lengthConstant P F μ (min p 2)) + 1 := by
    have := le_max_left 0 (lengthConstant P F μ (min p 2))
    linarith
  have h3 : 1 ≤ planeL1 f.a + planeL1 f.b + 1 := by
    have ha : 0 ≤ planeL1 f.a := by unfold planeL1; positivity
    have hb : 0 ≤ planeL1 f.b := by unfold planeL1; positivity
    linarith
  have h12 := one_le_mul_of_one_le_of_one_le h1 h2
  have h123 := one_le_mul_of_one_le_of_one_le h12 h3
  linarith only [h123]

include hex in
theorem eCoord_zero_lt_c :
    eCoord ((SOD).shape f r o).E 0
        (orientedFrame ((SOD).schedule.plan f r).g o (orientEnd f o)) < ((SOD).shape f r o).c := by
  have h := (eCoord_end_bounds hPF hp hMoment hμ f r o hex).1
  have hc := shape_c_ge hPF hp hMoment hμ f r o
  linarith

include hex in
/-- The thin-box size against the shape constant `c`. -/
theorem thin_box_lt :
    matAbsSum ((SOD).shape f r o).E *
      (eCoord ((SOD).shape f r o).E 0
          (orientedFrame ((SOD).schedule.plan f r).g o (orientEnd f o)) +
        eCoord ((SOD).shape f r o).E 1
          (orientedFrame ((SOD).schedule.plan f r).g o (orientEnd f o)) +
        4 * ((SOD).shape f r o).H *
          (Geometry.frameStepBound (orientedFrame ((SOD).schedule.plan f r).g o) *
            (lengthConstant P F μ (min p 2) * (planeL1 (orientEnd f o) + 1)) /
          ((SOD).fine f r o).K)) <
      ((SOD).shape f r o).c := by
  obtain ⟨he0, he1⟩ := eCoord_end_bounds hPF hp hMoment hμ f r o hex
  have hfb := sourceFrameBudget_pos f
  have hδ := shape_δ_pos hPF hp hMoment hμ f r o
  have ht1 : min (1/100) (((SOD).shape f r o).δ/(1000*(sourceFrameBudget f+1))) ≤ 1/100 :=
    min_le_left _ _
  have ht0 : 0 < min (1/100) (((SOD).shape f r o).δ/(1000*(sourceFrameBudget f+1))) :=
    lt_min (by norm_num) (by positivity)
  have hrs0 : 0 < (r.s : ℝ) := Rat.cast_pos.2 r.hs
  have hrs1 : (r.s : ℝ) < 1/10 := r.hsη.trans_le (min_le_right _ _)
  have hmin : min (1/10) (max 0 (r.s : ℝ)) = (r.s : ℝ) := by
    rw [max_eq_right hrs0.le, min_eq_right hrs1.le]
  have hM : matAbsSum ((SOD).shape f r o).E ≤ 222/100 := by
    rw [shape_E, matAbsSum_tilted, hmin, abs_of_pos (by positivity)]
    linarith
  have hM0 := matAbsSum_nonneg ((SOD).shape f r o).E
  -- the cluster term
  set K := lengthConstant P F μ (min p 2) with hKdef
  have hK := one_le_lengthConstant P F μ (min p 2)
  set S := Geometry.frameStepBound (orientedFrame ((SOD).schedule.plan f r).g o)
  have hS : S ≤ 2 * sourceFrameBudget f + 1 :=
    (frameStepBound_le _).trans (by linarith [norm_oriented_le hPF hp hMoment hμ f r o hex])
  have hS1 : 1 ≤ S := Geometry.one_le_frameStepBound _
  set L := planeL1 f.a + planeL1 f.b with hL
  have hL0 : 0 ≤ L := by
    have ha : 0 ≤ planeL1 f.a := by unfold planeL1; positivity
    have hb : 0 ≤ planeL1 f.b := by unfold planeL1; positivity
    linarith
  have hla := planeL1_orientEnd_le f o
  have hla0 : 0 ≤ planeL1 (orientEnd f o) := by unfold planeL1; positivity
  set X := sourceFrameBudget f + 1 with hX
  have hX1 : 1 ≤ X := by linarith
  have hR : (0 : ℝ) < (candidateRadius 66 (sourceCandidates p) : ℝ) + 1 := by positivity
  have hHK : 4 * ((SOD).shape f r o).H * (S * (K * (planeL1 (orientEnd f o) + 1)) /
      ((SOD).fine f r o).K) = 40 * X * (S * (K * (planeL1 (orientEnd f o) + 1))) := by
    rw [shape_H, fine_K]
    field_simp
    ring
  have hT : S * (K * (planeL1 (orientEnd f o) + 1)) ≤ 2 * X * (K * (L + 1)) :=
    mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
      (by positivity) (by positivity)
  have hcsum : eCoord ((SOD).shape f r o).E 0
        (orientedFrame ((SOD).schedule.plan f r).g o (orientEnd f o)) +
      eCoord ((SOD).shape f r o).E 1
        (orientedFrame ((SOD).schedule.plan f r).g o (orientEnd f o)) +
      40 * X * (S * (K * (planeL1 (orientEnd f o) + 1))) ≤
        151/50 + 80 * (X^2 * K * (L + 1)) := by
    have e1 : 40 * X * (S * (K * (planeL1 (orientEnd f o) + 1))) ≤ 40 * X * (2 * X * (K * (L + 1))) :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    linarith only [he0, he1, ht1, e1]
  rw [hHK]
  have hsu0 : 0 ≤ 151/50 + 80 * (X^2 * K * (L + 1)) := by positivity
  have hprod : matAbsSum ((SOD).shape f r o).E *
      (eCoord ((SOD).shape f r o).E 0
          (orientedFrame ((SOD).schedule.plan f r).g o (orientEnd f o)) +
        eCoord ((SOD).shape f r o).E 1
          (orientedFrame ((SOD).schedule.plan f r).g o (orientEnd f o)) +
        40 * X * (S * (K * (planeL1 (orientEnd f o) + 1)))) ≤
      222/100 * (151/50 + 80 * (X^2 * K * (L + 1))) :=
    (mul_le_mul_of_nonneg_left hcsum hM0).trans (mul_le_mul_of_nonneg_right hM hsu0)
  have hc : ((SOD).shape f r o).c = 1000000 * X^4 * (K + 1) * (L + 1) := by
    rw [shape_c, max_eq_right (by linarith : (0:ℝ) ≤ K)]
  rw [hc]
  set W := X^4 * (K + 1) * (L + 1)
  have hX2 : X^2 ≤ X^4 := pow_le_pow_right₀ hX1 (by norm_num)
  have hX4 : 1 ≤ X^4 := one_le_pow₀ hX1
  have hW1 : 1 ≤ W := by
    have h1 : 1 ≤ X^4 * (K + 1) := one_le_mul_of_one_le_of_one_le hX4 (by linarith)
    exact one_le_mul_of_one_le_of_one_le h1 (by linarith)
  have hXKL : X^2 * K * (L + 1) ≤ W := by
    have h1 : X^2 * K ≤ X^4 * (K + 1) :=
      mul_le_mul hX2 (by linarith) (by linarith) (by positivity)
    exact mul_le_mul_of_nonneg_right h1 (by linarith)
  linarith only [ht0, ht1, hprod, hW1, hXKL]

end AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses3
