/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses3.FrameClauses
public import AhlbergHoffman.Strict.R415.Closure.Defs.Choices
import Mathlib.Tactic

/-! # The exterior geometry factor at the source frame

`sourceDesign` scales its envelope window by `exteriorGeometryFactor g o`. At a frame within the
source precision of the face endpoints the factor is `1`, so every design quantity of the source
schedule equals its unscaled value. With `hᵢ = h(frame⁻¹ eᵢ) ≥ 0` (the frame vectors lie in the face
cone) and the frame coordinates of the face endpoints within `(1 + s) fb prec ≤ 1/8000` of the
identity (`frame_end`), the identities `h(f.a) = h(f.b) = 1` force `hᵢ ∈ [3/4, 4/3]`; then
`a = h₀ + s h₁`, `b = h₁ + s h₀` give `max (a/b, b/a, 1/a, 1/b) ≤ 2`. When the factor is `1` the
separation of `sourceDesign` still dominates its envelope and support radii
(`sourceDesign_sep_of_factor`, used by `cut_uniform` and `access_tail_uniform`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.Design2

open Integrator Recipes Recipes.Access Extraction

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- The face form on a frame preimage, by linearity. -/
theorem h_frame_symm (g : RoadGeometry f) (x : Fin 2 → ℝ) :
    f.h (g.frame.symm x) = x 0 * f.h (g.frame.symm (Pi.single 0 1)) +
      x 1 * f.h (g.frame.symm (Pi.single 1 1)) := by
  have hx : x = x 0 • (Pi.single 0 1 : Fin 2 → ℝ) + x 1 • (Pi.single 1 1 : Fin 2 → ℝ) := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hx]
  rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The face form is nonnegative on the frame vectors (they lie in the face cone). -/
theorem h_frame_symm_single_nonneg (g : RoadGeometry f) (i : Fin 2) :
    0 ≤ f.h (g.frame.symm (Pi.single i 1)) := by
  obtain ⟨α, β, hα, hβ, he⟩ := g.in_cone i
  rw [he, map_add, map_smul, map_smul, (Roads.face_form_endpoints f).1,
    (Roads.face_form_endpoints f).2, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  linarith

/-- **The exterior geometry factor is `1` at a frame within the source precision.** -/
theorem exteriorGeometryFactor_eq_one (g : RoadGeometry f) {s : ℚ} {prec : ℝ}
    (h : sourceFramePredicate f s prec g)
    (hprec : (1 + (g.s : ℝ)) * sourceFrameBudget f * prec ≤ 1/8000) (hprec' : prec ≤ 1/10000)
    (o : Fin 2) : exteriorGeometryFactor g o = 1 := by
  set h₀ := f.h (g.frame.symm (Pi.single 0 1)) with hh₀
  set h₁ := f.h (g.frame.symm (Pi.single 1 1)) with hh₁
  have h0n := h_frame_symm_single_nonneg g 0
  have h1n := h_frame_symm_single_nonneg g 1
  obtain ⟨ha0, ha1⟩ := NumericClauses3.frame_end g h 0
  obtain ⟨hb1, hb0⟩ := NumericClauses3.frame_end g h 1
  have hA : f.h f.a = g.frame f.a 0 * h₀ + g.frame f.a 1 * h₁ := by
    have := h_frame_symm g (g.frame f.a)
    rwa [ContinuousLinearEquiv.symm_apply_apply] at this
  have hB : f.h f.b = g.frame f.b 0 * h₀ + g.frame f.b 1 * h₁ := by
    have := h_frame_symm g (g.frame f.b)
    rwa [ContinuousLinearEquiv.symm_apply_apply] at this
  rw [(Roads.face_form_endpoints f).1] at hA
  rw [(Roads.face_form_endpoints f).2] at hB
  have e0 : orientEnd f 0 = f.a := rfl
  have e1 : orientEnd f 1 = f.b := rfl
  have t0 : Gauges.transverse 0 = 1 := rfl
  have t1 : Gauges.transverse 1 = 0 := rfl
  rw [e0] at ha0 ha1
  rw [e1] at hb1 hb0
  rw [t0] at ha1
  rw [t1] at hb0
  set ε := (1 + (g.s : ℝ)) * sourceFrameBudget f * prec with hε
  have hε8 : ε ≤ 1/8000 := hprec
  rw [abs_le] at ha0 hb1
  rw [abs_lt] at ha1 hb0
  -- the frame coordinates of the face endpoints
  set x₀ := g.frame f.a 0
  set x₁ := g.frame f.a 1
  set y₀ := g.frame f.b 0
  set y₁ := g.frame f.b 1
  have hp0 : 0 < prec := by linarith [ha1.1, ha1.2]
  have P1 : (1 - ε) * h₀ ≤ x₀ * h₀ := mul_le_mul_of_nonneg_right (by linarith [ha0.1]) h0n
  have P2 : -prec * h₁ ≤ x₁ * h₁ := mul_le_mul_of_nonneg_right (by linarith [ha1.1]) h1n
  have P3 : (1 - ε) * h₁ ≤ y₁ * h₁ := mul_le_mul_of_nonneg_right (by linarith [hb1.1]) h1n
  have P4 : -prec * h₀ ≤ y₀ * h₀ := mul_le_mul_of_nonneg_right (by linarith [hb0.1]) h0n
  have Q1 : x₀ * h₀ ≤ (1 + ε) * h₀ := mul_le_mul_of_nonneg_right (by linarith [ha0.2]) h0n
  have Q2 : x₁ * h₁ ≤ prec * h₁ := mul_le_mul_of_nonneg_right (by linarith [ha1.2]) h1n
  have Q3 : y₁ * h₁ ≤ (1 + ε) * h₁ := mul_le_mul_of_nonneg_right (by linarith [hb1.2]) h1n
  have Q4 : y₀ * h₀ ≤ prec * h₀ := mul_le_mul_of_nonneg_right (by linarith [hb0.2]) h0n
  -- linear bounds on the products
  have hε0 : 0 ≤ ε := by linarith [ha0.1, ha0.2]
  have E0 : ε * h₀ ≤ 1/8000 * h₀ := mul_le_mul_of_nonneg_right hε8 h0n
  have E1 : ε * h₁ ≤ 1/8000 * h₁ := mul_le_mul_of_nonneg_right hε8 h1n
  have E0' : 0 ≤ ε * h₀ := mul_nonneg hε0 h0n
  have E1' : 0 ≤ ε * h₁ := mul_nonneg hε0 h1n
  have R0 : prec * h₀ ≤ 1/10000 * h₀ := mul_le_mul_of_nonneg_right hprec' h0n
  have R1 : prec * h₁ ≤ 1/10000 * h₁ := mul_le_mul_of_nonneg_right hprec' h1n
  have R0' : 0 ≤ prec * h₀ := mul_nonneg hp0.le h0n
  have R1' : 0 ≤ prec * h₁ := mul_nonneg hp0.le h1n
  have A1 : (1 - ε) * h₀ - prec * h₁ ≤ 1 := by linarith
  have A2 : (1 - ε) * h₁ - prec * h₀ ≤ 1 := by linarith
  have A3 : 1 ≤ (1 + ε) * h₀ + prec * h₁ := by linarith
  have A4 : 1 ≤ (1 + ε) * h₁ + prec * h₀ := by linarith
  have h0hi : h₀ ≤ 4/3 := by linarith
  have h1hi : h₁ ≤ 4/3 := by linarith
  have h0lo : 3/4 ≤ h₀ := by linarith
  have h1lo : 3/4 ≤ h₁ := by linarith
  have hs0 : 0 ≤ (g.s : ℝ) := (NumericClauses3.s_pos' g).le
  have hs4 : (g.s : ℝ) < 1/4 := NumericClauses3.s_lt_quarter g
  -- the two road rates
  have hdA : f.h (Roads.directionA g) = h₀ + (g.s : ℝ) * h₁ := by
    unfold Roads.directionA
    rw [map_add, map_smul, smul_eq_mul]
  have hdB : f.h (Roads.directionB g) = h₁ + (g.s : ℝ) * h₀ := by
    unfold Roads.directionB
    rw [map_add, map_smul, smul_eq_mul]
  have hρ : ∀ a b : ℝ, (a = h₀ + (g.s : ℝ) * h₁ ∧ b = h₁ + (g.s : ℝ) * h₀) ∨
      (a = h₁ + (g.s : ℝ) * h₀ ∧ b = h₀ + (g.s : ℝ) * h₁) →
      max (max (a / b) (b / a)) (max (1 / a) (1 / b)) / 2 ≤ 1 := by
    intro a b hab
    have S0 : (g.s : ℝ) * h₀ ≤ 4/3 * (g.s : ℝ) := by
      have := mul_le_mul_of_nonneg_left h0hi hs0; linarith
    have S1 : (g.s : ℝ) * h₁ ≤ 4/3 * (g.s : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1hi hs0; linarith
    have S0' : 3/4 * (g.s : ℝ) ≤ (g.s : ℝ) * h₀ := by
      have := mul_le_mul_of_nonneg_left h0lo hs0; linarith
    have S1' : 3/4 * (g.s : ℝ) ≤ (g.s : ℝ) * h₁ := by
      have := mul_le_mul_of_nonneg_left h1lo hs0; linarith
    have ha : 3/4 * (1 + (g.s : ℝ)) ≤ a ∧ a ≤ 4/3 * (1 + (g.s : ℝ)) := by
      rcases hab with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> constructor <;> linarith
    have hb : 3/4 * (1 + (g.s : ℝ)) ≤ b ∧ b ≤ 4/3 * (1 + (g.s : ℝ)) := by
      rcases hab with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> constructor <;> linarith
    have ha0 : 0 < a := by linarith
    have hb0 : 0 < b := by linarith
    have hab' : a ≤ 2 * b := by linarith
    have hba' : b ≤ 2 * a := by linarith
    have q1 : a / b ≤ 2 := (div_le_iff₀ hb0).mpr (by linarith)
    have q2 : b / a ≤ 2 := (div_le_iff₀ ha0).mpr (by linarith)
    have q3 : 1 / a ≤ 2 := (div_le_iff₀ ha0).mpr (by linarith)
    have q4 : 1 / b ≤ 2 := (div_le_iff₀ hb0).mpr (by linarith)
    have hmax : max (max (a / b) (b / a)) (max (1 / a) (1 / b)) ≤ 2 :=
      max_le (max_le q1 q2) (max_le q3 q4)
    linarith
  have hle : max (max (f.h (Recipes.Output.outputDirection g o) /
        f.h (Recipes.Output.outputDirection g (Gauges.transverse o)))
      (f.h (Recipes.Output.outputDirection g (Gauges.transverse o)) /
        f.h (Recipes.Output.outputDirection g o)))
      (max (1 / f.h (Recipes.Output.outputDirection g o))
        (1 / f.h (Recipes.Output.outputDirection g (Gauges.transverse o)))) / 2 ≤ 1 := by
    fin_cases o
    · exact hρ _ _ (Or.inl ⟨hdA, hdB⟩)
    · exact hρ _ _ (Or.inr ⟨hdB, hdA⟩)
  unfold exteriorGeometryFactor
  have hc : ⌈max (max (f.h (Recipes.Output.outputDirection g o) /
        f.h (Recipes.Output.outputDirection g (Gauges.transverse o)))
      (f.h (Recipes.Output.outputDirection g (Gauges.transverse o)) /
        f.h (Recipes.Output.outputDirection g o)))
      (max (1 / f.h (Recipes.Output.outputDirection g o))
        (1 / f.h (Recipes.Output.outputDirection g (Gauges.transverse o)))) / 2⌉₊ ≤ 1 :=
    Nat.ceil_le.mpr (by exact_mod_cast hle)
  simp only
  omega

/-- **The separation dominates the envelope and support radii when the factor is `1`.** The
separation of `sourceDesign` is computed from the unscaled window. -/
theorem sourceDesign_sep_of_factor {p : ℝ} (g : RoadGeometry f) (o : Fin 2) (H m : ℕ)
    (hG : exteriorGeometryFactor g o = 1) :
    2 * (RealizedAccess.envelopeRadius (sourceDesign p g o H m) H +
      (sourceDesign p g o H m).supportRadius + 2) ≤ (sourceDesign p g o H m).separation := by
  simp only [sourceDesign, RealizedAccess.envelopeRadius, hG, mul_one]
  omega

/-- **The envelope radius equals the support radius when the factor is `1`.** -/
theorem envelopeRadius_le_supportRadius_of_factor {p : ℝ} (g : RoadGeometry f) (o : Fin 2)
    (H m : ℕ) (hG : exteriorGeometryFactor g o = 1) :
    RealizedAccess.envelopeRadius (sourceDesign p g o H m) H ≤
      (sourceDesign p g o H m).supportRadius := by
  have h : (sourceDesign p g o H m).window = cutWindow H := by
    show cutWindow H * exteriorGeometryFactor g o = cutWindow H
    rw [hG, mul_one]
  have h2 : RealizedAccess.envelopeRadius (sourceDesign p g o H m) H =
      100 * (8 * H + 20 + 4 + (sourceDesign p g o H m).window + 1) := rfl
  have h3 : (sourceDesign p g o H m).supportRadius = 100 * (8 * H + 20 + 4 + cutWindow H + 1) := rfl
  omega

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
  (f : FlatFace μ) (r : Request ((sourceOrderedData hPF hp hMoment hμ).schedule.constants f))

include hPF hp hMoment hμ in
/-- **At the source frame the exterior geometry factor is `1`**, given the frame existence
(`source_frame_exists` for this face and request). -/
theorem exteriorGeometryFactor_source
    (hex : ∃ g : RoadGeometry f,
      sourceFramePredicate f r.s (sourceFramePrecision hPF hp hMoment hμ f r) g) (o : Fin 2) :
    exteriorGeometryFactor ((sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o = 1 :=
  exteriorGeometryFactor_eq_one _ (NumericClauses3.chosen_spec hPF hp hMoment hμ f r hex)
    (NumericClauses3.prec_small hPF hp hMoment hμ f r).1
    (NumericClauses3.prec_small hPF hp hMoment hμ f r).2 o

include hPF hp hMoment hμ in
/-- The same for the plan of a run of the source schedule, from its frame predicate. -/
theorem exteriorGeometryFactor_framePred
    {t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants}
    (I : Run P p (sourceSchedule hPF hp hMoment hμ t))
    (hpred : sourceFramePredicate I.f I.request.s
      (sourceFramePrecision hPF hp hMoment hμ I.f I.request) I.plan.g)
    (o : Fin 2) : exteriorGeometryFactor I.plan.g o = 1 :=
  exteriorGeometryFactor_eq_one _ hpred
    (NumericClauses3.prec_small hPF hp hMoment hμ I.f I.request).1
    (NumericClauses3.prec_small hPF hp hMoment hμ I.f I.request).2 o

include hPF hp hMoment hμ in
/-- The same for the plan of a run of the source schedule. -/
theorem exteriorGeometryFactor_run
    {t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants}
    (I : Run P p (sourceSchedule hPF hp hMoment hμ t))
    (hex : ∃ g : RoadGeometry I.f,
      sourceFramePredicate I.f I.request.s (sourceFramePrecision hPF hp hMoment hμ I.f I.request) g)
    (o : Fin 2) : exteriorGeometryFactor I.plan.g o = 1 :=
  exteriorGeometryFactor_source hPF hp hMoment hμ I.f I.request hex o

end AhlbergHoffman.Strict.R415.Closure.Proofs.Design2
