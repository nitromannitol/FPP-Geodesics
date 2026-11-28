/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.RegisteredIncrements

/-! # A fixed envelope for the eight marked anchors near slot zero

Only seven nearest-neighbor differences occur, irrespective of the scale.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

open AhlbergHoffman.Strict.R415.Integrator

def rowErrorEnvelope (E : (ℤ × ℤ) → ℝ) (j : ℤ) : ℝ :=
  |E (j,-2)-E (j,-1)| + |E (j,-1)-E (j,0)| + |E (j,1)-E (j,0)|

def anchorErrorEnvelope (E : (ℤ × ℤ) → ℝ) : ℝ :=
  rowErrorEnvelope E 0 + rowErrorEnvelope E 1 + |E (1,0)-E (0,0)|

theorem rowErrorEnvelope_nonneg (E : (ℤ × ℤ) → ℝ) (j : ℤ) : 0 ≤ rowErrorEnvelope E j := by
  unfold rowErrorEnvelope; positivity

theorem anchorErrorEnvelope_nonneg (E : (ℤ × ℤ) → ℝ) : 0 ≤ anchorErrorEnvelope E := by
  exact add_nonneg (add_nonneg (rowErrorEnvelope_nonneg E 0) (rowErrorEnvelope_nonneg E 1))
    (abs_nonneg _)

theorem rowErrorEnvelope_bound (E : (ℤ × ℤ) → ℝ) (j k : ℤ) (hk : k ∈ Icc (-2) 1) :
    |E (j,k)-E (j,0)| ≤ rowErrorEnvelope E j := by
  have htri := abs_sub_le (E (j,-2)) (E (j,-1)) (E (j,0))
  have h1 := abs_nonneg (E (j,-2)-E (j,-1))
  have h2 := abs_nonneg (E (j,-1)-E (j,0))
  have h3 := abs_nonneg (E (j,1)-E (j,0))
  obtain ⟨hlo,hhi⟩ := hk
  interval_cases k <;> simp only [rowErrorEnvelope,sub_self,abs_zero] <;> linarith

theorem anchorErrorEnvelope_bound (E : (ℤ × ℤ) → ℝ) (j k : ℤ)
    (hj : j ∈ Icc 0 1) (hk : k ∈ Icc (-2) 1) :
    |E (j,k)-E (0,0)| ≤ anchorErrorEnvelope E := by
  have h0 := rowErrorEnvelope_nonneg E 0
  have h1 := rowErrorEnvelope_nonneg E 1
  have h2 := abs_nonneg (E (1,0)-E (0,0))
  have hr := rowErrorEnvelope_bound E j k hk
  have ht := abs_sub_le (E (1,k)) (E (1,0)) (E (0,0))
  obtain ⟨hlo,hhi⟩ := hj
  interval_cases j <;> unfold anchorErrorEnvelope <;> linarith

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

omit [IsProbabilityMeasure F] in
theorem integrable_anchorErrorEnvelope (I : Run P p S) (E : (ℤ × ℤ) → I.Ω → ℝ)
    (hE : ∀ z, Integrable (E z) (I.Q F)) :
    Integrable (fun ω => anchorErrorEnvelope (fun z => E z ω)) (I.Q F) := by
  have hr j : Integrable (fun ω => rowErrorEnvelope (fun z => E z ω) j) (I.Q F) :=
    (((hE _).sub (hE _)).abs.add ((hE _).sub (hE _)).abs).add ((hE _).sub (hE _)).abs
  exact ((hr 0).add (hr 1)).add ((hE _).sub (hE _)).abs

omit [IsProbabilityMeasure F] in
theorem integral_anchorErrorEnvelope_le (I : Run P p S) (E : (ℤ × ℤ) → I.Ω → ℝ)
    (hE : ∀ z, Integrable (E z) (I.Q F)) (B : ℝ)
    (hB : ∀ z z', |z.1-z'.1| + |z.2-z'.2| ≤ 1 →
      (∫ ω, |E z ω-E z' ω| ∂I.Q F) ≤ B) :
    (∫ ω, anchorErrorEnvelope (fun z => E z ω) ∂I.Q F) ≤ 7*B := by
  have hr j : Integrable (fun ω => rowErrorEnvelope (fun z => E z ω) j) (I.Q F) :=
    (((hE _).sub (hE _)).abs.add ((hE _).sub (hE _)).abs).add ((hE _).sub (hE _)).abs
  have hb j : (∫ ω, rowErrorEnvelope (fun z => E z ω) j ∂I.Q F) ≤ 3*B := by
    have h1 := hB (j,-2) (j,-1) (by norm_num)
    have h2 := hB (j,-1) (j,0) (by norm_num)
    have h3 := hB (j,1) (j,0) (by norm_num)
    have he1 := integral_add (((hE (j,-2)).sub (hE (j,-1))).abs.add
      ((hE (j,-1)).sub (hE (j,0))).abs) ((hE (j,1)).sub (hE (j,0))).abs
    have he2 := integral_add ((hE (j,-2)).sub (hE (j,-1))).abs ((hE (j,-1)).sub (hE (j,0))).abs
    simp only [Pi.add_apply,Pi.sub_apply] at he1 he2
    unfold rowErrorEnvelope
    rw [he1,he2]
    linarith only [h1,h2,h3]
  have hh := hB (1,0) (0,0) (by norm_num)
  have he1 := integral_add ((hr 0).add (hr 1)) ((hE (1,0)).sub (hE (0,0))).abs
  have he2 := integral_add (hr 0) (hr 1)
  simp only [Pi.add_apply,Pi.sub_apply] at he1 he2
  unfold anchorErrorEnvelope
  rw [he1,he2]
  linarith only [hb 0,hb 1,hh]

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
