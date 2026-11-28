/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.RegisteredFormula

/-! # Gauge increments for every registration within half a row

The local-comparison premise is an explicit hypothesis.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

open AhlbergHoffman.Strict.R415.Integrator

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

theorem conditionalGauge_two_steps (I : Run P p S) {Λ : Type*} [Nonempty Λ]
    (cell : I.Coord → ℤ × ℤ) (V : (ℤ × ℤ) → Λ → I.Ω → ℝ)
    (hV : ∀ z l, Integrable (V z l) (I.Q F)) (l₀ : Λ) (H : ℕ) (ε : ℝ)
    (hlocal : LocalIncrementApproximation (F := F) I cell V H ε)
    (u v : ℤ × ℤ) (l l' : Λ) (huv : |u.1-v.1| + |u.2-v.2| ≤ 2) :
    let R := 8 * H + 20
    (∫ ω, |conditionalGauge (F := F) I cell V l₀ R v l' ω -
      conditionalGauge (F := F) I cell V l₀ R u l ω - V v l' ω + V u l ω| ∂I.Q F) ≤
      2 * (16 * (R : ℝ) + 6) * ε := by
  intro R
  obtain ⟨t,ht,ht'⟩ := exists_two_steps huv
  let E z l := conditionalGauge (F := F) I cell V l₀ R z l - V z l
  have hi z l : Integrable (E z l) (I.Q F) :=
    (integrable_conditionalGauge I cell V l₀ R z l).sub (hV z l)
  have h1 := conditionalGauge_increment_le I cell V hV l₀ H ε hlocal u t l l₀ ht
  have h2 := conditionalGauge_increment_le I cell V hV l₀ H ε hlocal t v l₀ l' ht'
  have hbound := integral_abs_sub_le_add I ((hi v l').sub (hi t l₀))
    ((hi u l).sub (hi t l₀))
  have heq : (fun ω => (E v l' ω - E t l₀ ω) - (E u l ω - E t l₀ ω)) =
      fun ω => E v l' ω - E u l ω := by funext ω; ring
  simp only [Pi.sub_apply] at hbound
  simp_rw [show ∀ ω, (E v l' ω-E t l₀ ω)-(E u l ω-E t l₀ ω) = E v l' ω-E u l ω from fun ω => congrFun heq ω] at hbound
  have he1 : (fun ω => |E t l₀ ω - E u l ω|) =
      fun ω => |conditionalGauge (F := F) I cell V l₀ R t l₀ ω -
        conditionalGauge (F := F) I cell V l₀ R u l ω - V t l₀ ω + V u l ω| := by
    funext ω; congr 1; dsimp only [E,Pi.sub_apply]; ring
  have he2 : (fun ω => |E v l' ω - E t l₀ ω|) =
      fun ω => |conditionalGauge (F := F) I cell V l₀ R v l' ω -
        conditionalGauge (F := F) I cell V l₀ R t l₀ ω - V v l' ω + V t l₀ ω| := by
    funext ω; congr 1; dsimp only [E,Pi.sub_apply]; ring
  have he : (fun ω => |E v l' ω - E u l ω|) =
      fun ω => |conditionalGauge (F := F) I cell V l₀ R v l' ω -
        conditionalGauge (F := F) I cell V l₀ R u l ω - V v l' ω + V u l ω| := by
    funext ω; congr 1; dsimp only [E,Pi.sub_apply]; ring
  simp_rw [abs_sub_comm (E u l _) (E t l₀ _)] at hbound
  rw [he,he1,he2] at hbound
  linarith only [hbound,h1,h2]

variable (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
