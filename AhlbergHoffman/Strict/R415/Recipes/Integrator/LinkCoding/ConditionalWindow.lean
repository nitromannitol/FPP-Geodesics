/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.ConditionalCells
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.CellGeometry

/-! # Summing conditional projection errors along the lattice detour

The analytical part of the window proof is carried out on `I.Ω`
with conditioning on all phases, rather than a deterministic mean.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

open AhlbergHoffman.Strict.R415.Integrator

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

omit [IsProbabilityMeasure F] in
theorem integral_abs_window_sub_le (I : Run P p S)
    (a b : MeasurableSpace I.Ω) {f g : I.Ω → ℝ}
    (hf : Integrable f (I.Q F)) (hg : Integrable g (I.Q F)) :
    (∫ ω, |phaseProjection (F := F) I a (f - g) ω -
      phaseProjection (F := F) I b (f - g) ω| ∂I.Q F) ≤
      (∫ ω, |phaseProjection (F := F) I a f ω - phaseProjection (F := F) I b f ω| ∂I.Q F) +
      ∫ ω, |phaseProjection (F := F) I a g ω - phaseProjection (F := F) I b g ω| ∂I.Q F := by
  have hid : (fun ω => phaseProjection (F := F) I a (f - g) ω -
      phaseProjection (F := F) I b (f - g) ω) =ᵐ[I.Q F]
      fun ω => (phaseProjection (F := F) I a f ω - phaseProjection (F := F) I b f ω) -
        (phaseProjection (F := F) I a g ω - phaseProjection (F := F) I b g ω) := by
    filter_upwards [phaseProjection_sub I a hf hg, phaseProjection_sub I b hf hg]
      with ω ha hb
    rw [ha, hb]
    ring
  calc
    _ = ∫ ω, |(phaseProjection (F := F) I a f ω - phaseProjection (F := F) I b f ω) -
        (phaseProjection (F := F) I a g ω - phaseProjection (F := F) I b g ω)| ∂I.Q F :=
      integral_congr_ae (hid.fun_comp abs)
    _ ≤ _ := integral_abs_sub_le_add I
      ((integrable_phaseProjection I a f).sub (integrable_phaseProjection I b f))
      ((integrable_phaseProjection I a g).sub (integrable_phaseProjection I b g))

omit [IsProbabilityMeasure F] in
theorem integral_abs_window_along_path (I : Run P p S)
    (a b : MeasurableSpace I.Ω) (v : I.Ω → ℝ) (u : ℕ → I.Ω → ℝ)
    (hv : Integrable v (I.Q F)) (hu : ∀ k, Integrable (u k) (I.Q F)) (ε : ℝ)
    (hzero : (∫ ω, |phaseProjection (F := F) I a (v - u 0) ω -
      phaseProjection (F := F) I b (v - u 0) ω| ∂I.Q F) ≤ 2 * ε)
    (hstep : ∀ k, (∫ ω, |phaseProjection (F := F) I a (u (k + 1) - u k) ω -
      phaseProjection (F := F) I b (u (k + 1) - u k) ω| ∂I.Q F) ≤ 2 * ε) (k : ℕ) :
    (∫ ω, |phaseProjection (F := F) I a (v - u k) ω -
      phaseProjection (F := F) I b (v - u k) ω| ∂I.Q F) ≤ 2 * ((k : ℝ) + 1) * ε := by
  induction k with
  | zero => simpa only [Nat.cast_zero, zero_add, mul_one] using hzero
  | succ k ih =>
    have hid : v - u (k + 1) = (v - u k) - (u (k + 1) - u k) := by
      funext ω
      simp only [Pi.sub_apply]
      ring
    rw [hid]
    have ht := integral_abs_window_sub_le I a b (hv.sub (hu k))
      ((hu (k + 1)).sub (hu k))
    have hs := hstep k
    simp only [Nat.cast_add, Nat.cast_one]
    linarith only [ht, ih, hs]

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
