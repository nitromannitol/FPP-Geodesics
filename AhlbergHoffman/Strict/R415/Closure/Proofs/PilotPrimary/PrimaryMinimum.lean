/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.Measurable
public import AhlbergHoffman.Strict.R415.Recipes.Primary.Reduction

/-! # The primary minimum

`Z_i = min(B_i, L_i)` with `L_i = X_i/β + E_i`. The positive tail is bounded by the baseline
competitor, `Z_i ≤ B_i`; the negative tail by the crossing envelope, `L_i β ≥ −U` with
`E U ≤ CN β`. Pathwise `|Z_i| ≤ |B_i| + U/β`, so `E|Z_i| ≤ CB + CN`. The crossing lower bound and the
baseline bound enter only as the explicit premises `hI5`, `hI9` of `primaryMinimum_bound_of` (their
exact statements).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary

open Integrator Recipes Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem measurable_primaryMinimum (I : Run P p S) (o : Fin 2) (i : ℤ) :
    Measurable (primaryMinimum hPF hp hMoment hμ I o i) := by
  have hX : Measurable (phasedX hPF hp hMoment hμ I (Links.primaryLink I o) i) :=
    measurable_toReal_phasedInfimum hPF hp hMoment hμ I _ i _
  exact (measurable_baseline hPF hp hMoment hμ I o i).min
    ((hX.div_const _).add (measurable_error hPF hp hMoment hμ I o i))

/-- **The primary minimum bound**, from the crossing lower bound and the baseline bound. `E|Z_i| ≤ CB + CN`. -/
theorem primaryMinimum_bound_of
    (hI5 : ∃ CN : StructuralConstant μ, ∀ (S : Schedule μ) (I : Run P p S),
      Closure.Improvement.Side I → ∀ (o : Fin 2) (i : ℤ), ∃ U : I.Ω → ℝ,
        Integrable U (I.Q F) ∧ (∀ ω, 0 ≤ U ω) ∧ (∫ ω, U ω ∂I.Q F) ≤ CN.at I * I.β ∧
        ∀ᵐ ω ∂I.Q F, -U ω ≤ crossing hPF hp hMoment hμ I o i ω * I.β)
    (hI9 : ∃ CB : StructuralConstant μ, ∀ (S : Schedule μ) (I : Run P p S),
      Closure.Improvement.Side I → ∀ (o : Fin 2) (i : ℤ),
        Integrable (baseline hPF hp hMoment hμ I o i) (I.Q F) ∧
        (∫ ω, |baseline hPF hp hMoment hμ I o i ω| ∂I.Q F) ≤ CB.at I) :
    ∃ C₀ : StructuralConstant μ, ∀ (S : Schedule μ) (I : Run P p S),
      Closure.Improvement.Side I → ∀ (o : Fin 2) (i : ℤ),
        Integrable (primaryMinimum hPF hp hMoment hμ I o i) (I.Q F) ∧
        (∫ ω, |primaryMinimum hPF hp hMoment hμ I o i ω| ∂I.Q F) ≤ C₀.at I := by
  obtain ⟨CN, hCN⟩ := hI5
  obtain ⟨CB, hCB⟩ := hI9
  refine ⟨fun f H Cnet => CB f H Cnet + CN f H Cnet, ?_⟩
  intro S I hI o i
  have hβ := I.β_pos
  obtain ⟨hBi, hBm⟩ := hCB S I hI o i
  obtain ⟨U, hUi, hU0, hUm, hUl⟩ := hCN S I hI o i
  have hbound : ∀ᵐ ω ∂I.Q F, |primaryMinimum hPF hp hMoment hμ I o i ω| ≤
      |baseline hPF hp hMoment hμ I o i ω| + U ω / I.β := by
    filter_upwards [hUl] with ω hω
    have he : primaryMinimum hPF hp hMoment hμ I o i ω =
        min (baseline hPF hp hMoment hμ I o i ω) (crossing hPF hp hMoment hμ I o i ω) := rfl
    rw [he]
    exact (Recipes.Primary.abs_min_le _ _).trans
      (add_le_add le_rfl (Recipes.Primary.max_neg_le_of_lower hβ hω (hU0 ω)))
  have hgi : Integrable (fun ω => |baseline hPF hp hMoment hμ I o i ω| + U ω / I.β) (I.Q F) :=
    hBi.abs.add (hUi.div_const _)
  have hmeas :=
    (measurable_primaryMinimum hPF hp hMoment hμ I o i).aestronglyMeasurable (μ := I.Q F)
  have hint : Integrable (primaryMinimum hPF hp hMoment hμ I o i) (I.Q F) :=
    hgi.mono' hmeas (hbound.mono fun ω hω => by rwa [Real.norm_eq_abs])
  refine ⟨hint, ?_⟩
  calc (∫ ω, |primaryMinimum hPF hp hMoment hμ I o i ω| ∂I.Q F)
      ≤ ∫ ω, (|baseline hPF hp hMoment hμ I o i ω| + U ω / I.β) ∂I.Q F :=
        integral_mono_ae hint.abs hgi hbound
    _ = (∫ ω, |baseline hPF hp hMoment hμ I o i ω| ∂I.Q F) + (∫ ω, U ω ∂I.Q F) / I.β := by
        rw [integral_add hBi.abs (hUi.div_const _), integral_div]
    _ ≤ CB.at I + CN.at I * I.β / I.β := by
        gcongr
    _ = StructuralConstant.at (fun f H Cnet => CB f H Cnet + CN f H Cnet) I := by
        rw [mul_div_assoc, div_self hβ.ne', mul_one]
        simp only [StructuralConstant.at]

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary
