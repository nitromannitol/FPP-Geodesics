/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.AccessFields
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.Envelope.FixedPeriods
import Mathlib.Tactic

/-! # The assembly of the marked gauge envelope mean

`marked_gauge_envelope_mean` bounds the mean of `∑_ℓ sup_k |g_{ℓ,k} − m|` over the near labels `ℓ` and
the marks `k` of the window, at a phase template. At a template the window of marks is one fixed
finite set (`centerLevel_withPhases`: the center level reads the sample only through phases), so the
mean is at most `#labels · (2W + 1)` times a bound for one mark (`window_sum_lintegral_le`). For one
mark, `|g − m| ≤ |g − E_π V| + |E_π V − m|` (`integral_abs_sub_le_of`); `template_gauge_identities`
bounds the first term by the reference increments, `reference_increment_mean` bounds those, and
`template_centering_mean` bounds the second.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.Design2

open Integrator Recipes Recipes.Access

/-- The mean of `|g − m|` through an intermediate constant `e`. -/
theorem integral_abs_sub_le_of {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {g : Ω → ℝ} (hg : Integrable g Q) {e m A B : ℝ}
    (h1 : ∫ ω, |g ω - e| ∂Q ≤ A) (h2 : |e - m| ≤ B) :
    ∫ ω, |g ω - m| ∂Q ≤ A + B := by
  have hi1 : Integrable (fun ω => |g ω - e|) Q := (hg.sub (integrable_const e)).abs
  calc ∫ ω, |g ω - m| ∂Q ≤ ∫ ω, (|g ω - e| + |e - m|) ∂Q := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (hi1.add (integrable_const _)) (Filter.Eventually.of_forall fun ω => ?_)
        calc |g ω - m| = |(g ω - e) + (e - m)| := by rw [sub_add_sub_cancel]
          _ ≤ |g ω - e| + |e - m| := abs_add_le _ _
    _ = ∫ ω, |g ω - e| ∂Q + |e - m| := by
        rw [integral_add hi1 (integrable_const _), integral_const, probReal_univ, one_smul]
    _ ≤ A + B := add_le_add h1 h2

/-- **One mark.** If `E|g − e| ≤ 2/M Σ_a Δ_a` with every `Δ_a ≤ C₂ X`, and `|e − m| ≤ C₃ X`, then
`E|g − m| ≤ (2 C₂ + C₃) X`. -/
theorem mean_bound_of_parts {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {g : Ω → ℝ} (hg : Integrable g Q) {M : ℕ} (hM : 0 < M)
    (Δ : Fin M → ℝ) {e m C₂ C₃ X : ℝ}
    (h1 : ∫ ω, |g ω - e| ∂Q ≤ 2 * (∑ a, Δ a) / (M : ℝ))
    (h2 : ∀ a, Δ a ≤ C₂ * X) (h3 : |e - m| ≤ C₃ * X) :
    ∫ ω, |g ω - m| ∂Q ≤ (2 * C₂ + C₃) * X := by
  have hsum : ∑ a, Δ a ≤ (M : ℝ) * (C₂ * X) := by
    calc ∑ a, Δ a ≤ ∑ _a : Fin M, C₂ * X := Finset.sum_le_sum fun a _ => h2 a
      _ = (M : ℝ) * (C₂ * X) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have h1' : ∫ ω, |g ω - e| ∂Q ≤ 2 * C₂ * X := by
    refine h1.trans ?_
    rw [div_le_iff₀ hMpos]
    nlinarith
  exact (integral_abs_sub_le_of hg h1' h3).trans_eq (by ring)

/-- **The window sum.** If the window center does not depend on the sample, the mean of the sum
over `s` of the suprema over the marks of a window of half-length `W` is at most
`#s · (2W + 1)` times a bound for one mark. -/
theorem window_sum_lintegral_le {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] (s : Finset RoadLabel) (lo : RoadLabel → Ω → ℝ)
    (hlo : ∀ ℓ ω ω', lo ℓ ω = lo ℓ ω') (W : ℕ) (f : RoadLabel → ℤ → Ω → ℝ)
    (hf : ∀ ℓ k, Integrable (f ℓ k) Q) {B : ℝ}
    (hfB : ∀ ℓ k, ∫ ω, |f ℓ k ω| ∂Q ≤ B) :
    ∫⁻ ω, (∑ ℓ ∈ s, ⨆ (k : ℤ) (_ : (k : ℝ) ∈ Icc (lo ℓ ω - W) (lo ℓ ω + W)),
        ENNReal.ofReal |f ℓ k ω|) ∂Q ≤
      ENNReal.ofReal ((s.card : ℝ) * ((2 * W + 1 : ℕ) : ℝ) * B) := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure Q
  let T : RoadLabel → Finset ℤ := fun ℓ => Finset.Icc ⌈lo ℓ ω₀ - W⌉ ⌊lo ℓ ω₀ + W⌋
  have hmem : ∀ ℓ ω (k : ℤ), (k : ℝ) ∈ Icc (lo ℓ ω - W) (lo ℓ ω + W) → k ∈ T ℓ := by
    intro ℓ ω k hk
    rw [hlo ℓ ω ω₀] at hk
    exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr hk.1, Int.le_floor.mpr hk.2⟩
  have hcard : ∀ ℓ, (T ℓ).card ≤ 2 * W + 1 := by
    intro ℓ
    have h1 : (⌊lo ℓ ω₀ + W⌋ : ℝ) ≤ lo ℓ ω₀ + W := Int.floor_le _
    have h2 : lo ℓ ω₀ - W ≤ (⌈lo ℓ ω₀ - W⌉ : ℝ) := Int.le_ceil _
    have h3 : ((⌊lo ℓ ω₀ + W⌋ - ⌈lo ℓ ω₀ - W⌉ : ℤ) : ℝ) ≤ ((2 * W : ℕ) : ℝ) := by
      push_cast
      linarith
    have h4 : (⌊lo ℓ ω₀ + W⌋ - ⌈lo ℓ ω₀ - W⌉ : ℤ) ≤ ((2 * W : ℕ) : ℤ) := by exact_mod_cast h3
    show (Finset.Icc ⌈lo ℓ ω₀ - W⌉ ⌊lo ℓ ω₀ + W⌋).card ≤ 2 * W + 1
    rw [Int.card_Icc]
    omega
  have hmeas : ∀ ℓ k, AEMeasurable (fun ω => ENNReal.ofReal |f ℓ k ω|) Q :=
    fun ℓ k => (hf ℓ k).abs.aemeasurable.ennreal_ofReal
  have hlint : ∀ ℓ k, ∫⁻ ω, ENNReal.ofReal |f ℓ k ω| ∂Q ≤ ENNReal.ofReal B := by
    intro ℓ k
    rw [← ofReal_integral_eq_lintegral_ofReal (hf ℓ k).abs
      (Filter.Eventually.of_forall fun _ => abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hfB ℓ k)
  calc _ ≤ ∫⁻ ω, (∑ ℓ ∈ s, ∑ k ∈ T ℓ, ENNReal.ofReal |f ℓ k ω|) ∂Q := by
        refine lintegral_mono fun ω => Finset.sum_le_sum fun ℓ _ => iSup₂_le fun k hk => ?_
        exact Finset.single_le_sum (f := fun k => ENNReal.ofReal |f ℓ k ω|)
          (fun _ _ => zero_le) (hmem ℓ ω k hk)
    _ = ∑ ℓ ∈ s, ∑ k ∈ T ℓ, ∫⁻ ω, ENNReal.ofReal |f ℓ k ω| ∂Q := by
        rw [lintegral_finsetSum' _ fun ℓ _ => Finset.aemeasurable_fun_sum _ fun k _ => hmeas ℓ k]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        rw [lintegral_finsetSum' _ fun k _ => hmeas ℓ k]
    _ ≤ ∑ ℓ ∈ s, ∑ _k ∈ T ℓ, ENNReal.ofReal B :=
        Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun k _ => hlint ℓ k
    _ ≤ ∑ _ℓ ∈ s, ((2 * W + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal B := by
        refine Finset.sum_le_sum fun ℓ _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_left (by exact_mod_cast hcard ℓ) _
    _ = ENNReal.ofReal ((s.card : ℝ) * ((2 * W + 1 : ℕ) : ℝ) * B) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
          mul_assoc]

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- At a phase template the center level of a label reads no spatial input. -/
theorem centerLevel_withPhases (I : Run P p S) (o : Fin 2) (ℓ : RoadLabel) (c : ℤ × ℤ)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ω ω' : I.Ω) :
    RealizedAccess.centerLevel I o ℓ c (withPhases I π ω) =
      RealizedAccess.centerLevel I o ℓ c (withPhases I π ω') := by
  simp only [RealizedAccess.centerLevel, Gauges.displacement,
    Recipes.Integrator.Envelope.phase_withPhases]

end AhlbergHoffman.Strict.R415.Closure.Proofs.Design2
