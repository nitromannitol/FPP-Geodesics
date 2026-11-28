/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericChoice.RateWitness
import Mathlib.Tactic

/-! # The uniform scale threshold

For each orientation the rate facts give the conditions of `MetricScaleF`, `FineScaleF`,
`ColumnScaleF` and `ThinScaleF` eventually in `n` (`eventually_scaleBounds`). Together with the
three frame conditions `100(1 + ‖frame‖) ≤ n`, `‖frame‖/n ≤ s/1000` and `scaleThreshold ≤ n`
they hold for all `n ≥ N`, and `max N 1` is a threshold. A run with the source plan has
`β ≥ c₀`, and its `sourceScale` is the conjunction of the 27 conditions at its scale
(`sourceScale_of`).
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.NumericChoice

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Closure
  AhlbergHoffman.Strict.R415.Recipes.Extraction

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]

omit [IsProbabilityMeasure F] in
/-- `sourceScale` from the four scale structures at the run's scale. -/
theorem sourceScale_of {S : Schedule μ} (I : Run P p S) {b : Plan I.f} (hb : I.plan = b)
    (o : Fin 2) (θ : Recipes.Access.ThinShape) (ch : ExtractionChoices) {c₀ : ℝ}
    (hβ : c₀ ≤ I.β)
    (h : (∀ β : ℝ, c₀ ≤ β → MetricScaleF b o ch (Geometry.extractionChi (min p 2))
        (lengthConstant P F μ (min p 2)) (I.n : ℕ) β) ∧
      FineScaleF b o ch (orientedFrame b.g o) (Geometry.extractionChi (min p 2))
        (lengthConstant P F μ (min p 2)) (I.n : ℕ) ∧
      ColumnScaleF b o ch (orientedFrame b.g o) (Geometry.extractionChi (min p 2))
        (lengthConstant P F μ (min p 2)) (I.n : ℕ) ∧
      ThinScaleF b o θ ch (orientedFrame b.g o) (lengthConstant P F μ (min p 2)) (I.n : ℕ)) :
    sourceScale (F := F) I o θ ch := by
  subst hb
  obtain ⟨hm, hf, hc, ht⟩ := h
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hm I.β hβ
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hf
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := hc
  obtain ⟨t1, t2, t3⟩ := ht
  unfold sourceScale
  exact ⟨m1, m2, m3, m4, m5, m6, f1, f2, f3, f4, f5, f6, f7, c1, c2, c3, c4, c5, c6, c7, c8, c9,
    c10, c11, t1, t2, t3⟩

variable (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- A uniform scale threshold exists once the rate facts hold in both orientations. -/
theorem threshold_exists_of (f : FlatFace μ) (r : Request (sourceConstants hPF hp hMoment hμ f))
    (C c₀ : ℝ) (hc₀ : 0 < c₀)
    (hr : ∀ o, RateFacts (sourceRequestData hPF hp hMoment hμ f r).1 o
      ((sourceRequestData hPF hp hMoment hμ f r).2.1 o)
      ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o)
      (orientedFrame (sourceRequestData hPF hp hMoment hμ f r).1.g o)
      (Geometry.extractionChi (min p 2)) (lengthConstant P F μ (min p 2))) :
    ∃ N : ℕ, sourceThresholdPredicate hPF hp hMoment hμ f r C c₀ N := by
  have hs : (0 : ℝ) < ((sourceRequestData hPF hp hMoment hμ f r).1.g.s : ℝ) := by
    exact_mod_cast (sourceRequestData hPF hp hMoment hμ f r).1.g.s_pos
  have hev := Filter.eventually_all.2 fun o => eventually_scaleBounds (hr o) hc₀
  have h2 := tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (100 * (1 + ‖((sourceRequestData hPF hp hMoment hμ f r).1.g.frame :
      Plane →L[ℝ] (Fin 2 → ℝ))‖))
  have h3 := tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (1000 * ‖((sourceRequestData hPF hp hMoment hμ f r).1.g.frame :
      Plane →L[ℝ] (Fin 2 → ℝ))‖ / ((sourceRequestData hPF hp hMoment hμ f r).1.g.s : ℝ))
  have h4 := Filter.eventually_ge_atTop
    (Recipes.Integrator.LocalComparison.scaleThreshold
      (sourceRequestData hPF hp hMoment hμ f r).1 : ℕ)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hev.and (h2.and (h3.and h4)))
  refine ⟨max N 1, ?_⟩
  unfold sourceThresholdPredicate
  refine ⟨lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro S I hf hplan _ hc₀' hNn _
  subst hf
  have hplan' : I.plan = (sourceRequestData hPF hp hMoment hμ I.f r).1 := eq_of_heq hplan
  obtain ⟨hsc, hA, hB, hT⟩ := hN (I.n : ℕ) (le_trans (le_max_left _ _) hNn)
  have hβ : c₀ ≤ I.β := by rw [← hc₀']; exact I.lower
  have hn : (0 : ℝ) < ((I.n : ℕ) : ℝ) := by exact_mod_cast I.n.pos
  refine ⟨?_, ?_, ?_, fun o => sourceScale_of I hplan' o _ _ hβ (hsc o)⟩
  · rw [hplan']; exact hA
  · rw [hplan', div_le_div_iff₀ hn (by norm_num)]
    have := (div_le_iff₀ hs).mp hB
    linarith
  · rw [hplan']; exact hT

end AhlbergHoffman.Strict.R415.Closure.Proofs.NumericChoice
