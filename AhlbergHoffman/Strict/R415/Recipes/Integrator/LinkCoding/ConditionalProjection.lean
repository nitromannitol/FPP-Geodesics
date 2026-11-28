/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.SpatialPeriods

/-! # Conditional projection estimates with phases held fixed

These are
textbook conditional-expectation arguments on the actual shared world.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

open AhlbergHoffman.Strict.R415.Integrator

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

def phaseProjection (I : Run P p S) (m : MeasurableSpace I.Ω) (f : I.Ω → ℝ) : I.Ω → ℝ :=
  fun ω => (I.Q F)[f | m] ω - (I.Q F)[f | Fields.phaseSigma (I := I)] ω

omit [IsProbabilityMeasure F] in
theorem integrable_phaseProjection (I : Run P p S) (m : MeasurableSpace I.Ω)
    (f : I.Ω → ℝ) : Integrable (phaseProjection (F := F) I m f) (I.Q F) :=
  integrable_condExp.sub integrable_condExp

omit [IsProbabilityMeasure F] in
theorem integral_abs_sub_le_add (I : Run P p S) {f g : I.Ω → ℝ}
    (hf : Integrable f (I.Q F)) (hg : Integrable g (I.Q F)) :
    (∫ ω, |f ω - g ω| ∂I.Q F) ≤ (∫ ω, |f ω| ∂I.Q F) + ∫ ω, |g ω| ∂I.Q F := by
  calc
    _ ≤ ∫ ω, |f ω| + |g ω| ∂I.Q F :=
      integral_mono (hf.sub hg).abs (hf.abs.add hg.abs) (fun _ => abs_sub _ _)
    _ = _ := integral_add hf.abs hg.abs

omit [IsProbabilityMeasure F] in
theorem integral_abs_phaseProjection_le (I : Run P p S) (m : MeasurableSpace I.Ω)
    (f : I.Ω → ℝ) :
    (∫ ω, |phaseProjection (F := F) I m f ω| ∂I.Q F) ≤ 2 * ∫ ω, |f ω| ∂I.Q F := by
  calc
    _ ≤ (∫ ω, |(I.Q F)[f | m] ω| ∂I.Q F) +
        ∫ ω, |(I.Q F)[f | Fields.phaseSigma (I := I)] ω| ∂I.Q F :=
      integral_abs_sub_le_add I integrable_condExp integrable_condExp
    _ ≤ (∫ ω, |f ω| ∂I.Q F) + ∫ ω, |f ω| ∂I.Q F :=
      add_le_add (integral_abs_condExp_le _) (integral_abs_condExp_le _)
    _ = _ := (two_mul _).symm

omit [IsProbabilityMeasure F] in
theorem phaseProjection_sub (I : Run P p S) (m : MeasurableSpace I.Ω)
    {f g : I.Ω → ℝ} (hf : Integrable f (I.Q F)) (hg : Integrable g (I.Q F)) :
    phaseProjection (F := F) I m (f - g) =ᵐ[I.Q F]
      fun ω => phaseProjection (F := F) I m f ω - phaseProjection (F := F) I m g ω := by
  filter_upwards [condExp_sub hf hg m, condExp_sub hf hg (Fields.phaseSigma (I := I))]
    with ω hm hp
  simp only [phaseProjection, Pi.sub_apply] at *
  rw [hm, hp]
  ring

omit [IsProbabilityMeasure F] in
theorem integral_abs_window_difference_le (I : Run P p S)
    {a b : MeasurableSpace I.Ω} {f e : I.Ω → ℝ} (hf : Integrable f (I.Q F))
    (he : Integrable e (I.Q F)) (heq : (I.Q F)[e | a] =ᵐ[I.Q F] (I.Q F)[e | b]) :
    (∫ ω, |phaseProjection (F := F) I a f ω - phaseProjection (F := F) I b f ω| ∂I.Q F) ≤
      2 * ∫ ω, |f ω - e ω| ∂I.Q F := by
  have hid : (fun ω => phaseProjection (F := F) I a f ω - phaseProjection (F := F) I b f ω) =ᵐ[I.Q F]
      fun ω => (I.Q F)[f - e | a] ω - (I.Q F)[f - e | b] ω := by
    filter_upwards [condExp_sub hf he a, condExp_sub hf he b, heq] with ω ha hb hab
    simp only [phaseProjection, Pi.sub_apply] at *
    rw [ha, hb, hab]
    ring
  calc
    _ = ∫ ω, |(I.Q F)[f - e | a] ω - (I.Q F)[f - e | b] ω| ∂I.Q F :=
      integral_congr_ae (hid.fun_comp abs)
    _ ≤ (∫ ω, |(I.Q F)[f - e | a] ω| ∂I.Q F) +
        ∫ ω, |(I.Q F)[f - e | b] ω| ∂I.Q F :=
      integral_abs_sub_le_add I integrable_condExp integrable_condExp
    _ ≤ (∫ ω, |(f - e) ω| ∂I.Q F) + ∫ ω, |(f - e) ω| ∂I.Q F :=
      add_le_add (integral_abs_condExp_le _) (integral_abs_condExp_le _)
    _ = _ := (two_mul _).symm

theorem integral_abs_condExp_sub_le (I : Run P p S)
    {m : MeasurableSpace I.Ω} (hm : m ≤ MeasurableSpace.pi) {f e : I.Ω → ℝ}
    (hf : Integrable f (I.Q F)) (he : Integrable e (I.Q F)) (hem : Measurable[m] e) :
    (∫ ω, |(I.Q F)[f | m] ω - f ω| ∂I.Q F) ≤ 2 * ∫ ω, |f ω - e ω| ∂I.Q F := by
  have heq : (I.Q F)[e | m] = e := condExp_of_stronglyMeasurable (μ := I.Q F) hm hem.stronglyMeasurable he
  have hid : (fun ω => (I.Q F)[f | m] ω - f ω) =ᵐ[I.Q F]
      fun ω => (I.Q F)[f - e | m] ω - (f - e) ω := by
    filter_upwards [condExp_sub hf he m] with ω hω
    simp only [Pi.sub_apply, heq] at hω ⊢
    rw [hω]
    ring
  calc
    _ = ∫ ω, |(I.Q F)[f - e | m] ω - (f - e) ω| ∂I.Q F :=
      integral_congr_ae (hid.fun_comp abs)
    _ ≤ (∫ ω, |(I.Q F)[f - e | m] ω| ∂I.Q F) + ∫ ω, |(f - e) ω| ∂I.Q F :=
      integral_abs_sub_le_add I integrable_condExp (hf.sub he)
    _ ≤ (∫ ω, |(f - e) ω| ∂I.Q F) + ∫ ω, |(f - e) ω| ∂I.Q F :=
      add_le_add (integral_abs_condExp_le _) le_rfl
    _ = _ := (two_mul _).symm

omit [IsProbabilityMeasure F] in
theorem integral_abs_phaseProjection_le_of_eq_zero (I : Run P p S)
    {m : MeasurableSpace I.Ω} {f e : I.Ω → ℝ}
    (hf : Integrable f (I.Q F)) (he : Integrable e (I.Q F))
    (heq : phaseProjection (F := F) I m e =ᵐ[I.Q F] fun _ => 0) :
    (∫ ω, |phaseProjection (F := F) I m f ω| ∂I.Q F) ≤ 2 * ∫ ω, |f ω - e ω| ∂I.Q F := by
  have hid : phaseProjection (F := F) I m f =ᵐ[I.Q F] phaseProjection (F := F) I m (f - e) := by
    filter_upwards [phaseProjection_sub I m hf he, heq] with ω hω heω
    simpa only [heω, sub_zero] using hω.symm
  calc
    _ = ∫ ω, |phaseProjection (F := F) I m (f - e) ω| ∂I.Q F :=
      integral_congr_ae (hid.fun_comp abs)
    _ ≤ _ := integral_abs_phaseProjection_le I m (f - e)

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
