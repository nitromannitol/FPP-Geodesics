/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Obligations.BothArms.DyadicFatouBoundAuxPathwise
public import Mathlib.Dynamics.Ergodic.Conservative

/-!
# Helpers: the Fatou bound of Section 13 (assembly)

Poincaré recurrence gives, for almost every `ω` and every dyadic interval of every depth, a return of `ω` to the
marks with coefficient in the interval if `ω` is one of them. With the pathwise bound `liminf_t X_t ≥ Mδ` on the
marks (`eventually_ofReal_le_depthSum`), Fatou's lemma and `E X_t ≤ kk (hi - lo)` (`lintegral_depthSum_le`) give
`Mδ P(N) ≤ kk (hi - lo)` (Part I, Section 13).
-/

@[expose] public section

open MeasureTheory Filter Set Topology ENNReal

namespace AhlbergHoffman.Ordinary.DyadicFatouBoundAux

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Almost every path returns to every dyadic marked set that contains it. -/
theorem ae_return_dyadic (P : Measure Ω) [IsProbabilityMeasure P] {θ : Ω → Ω} (hθ : MeasurePreserving θ P P)
    {N : Set Ω} (hN : MeasurableSet N) {σ : Ω → ℝ} (hσ : Measurable σ) (lo hi : ℝ) :
    ∀ᵐ ω ∂P, ∀ t l : ℕ,
      ω ∈ N ∩ {ω' | dyadicPt lo hi t l < σ ω' ∧ σ ω' < dyadicPt lo hi t (l + 1)} →
        ∃ j : ℕ, 0 < j ∧
          θ^[j] ω ∈ N ∩ {ω' | dyadicPt lo hi t l < σ ω' ∧ σ ω' < dyadicPt lo hi t (l + 1)} := by
  rw [ae_all_iff]
  intro t
  rw [ae_all_iff]
  intro l
  have hE : MeasurableSet
      (N ∩ {ω' | dyadicPt lo hi t l < σ ω' ∧ σ ω' < dyadicPt lo hi t (l + 1)}) :=
    hN.inter ((measurableSet_lt measurable_const hσ).inter (measurableSet_lt hσ measurable_const))
  filter_upwards [hθ.conservative.ae_mem_imp_frequently_image_mem hE.nullMeasurableSet] with ω h hω
  obtain ⟨j, hj, hj0⟩ := ((h hω).and_eventually (eventually_gt_atTop 0)).exists
  exact ⟨j, hj0, hj⟩

/-- **The Fatou bound of Section 13**, the content of `AhlbergHoffman.Ordinary.ofReal_mul_measure_marked_le`. -/
theorem ofReal_mul_measure_le {P : Measure Ω} [IsProbabilityMeasure P]
    (θ : Ω → Ω) (hθ : MeasurePreserving θ P P) (N : Set Ω) (hN : MeasurableSet N) (σ : Ω → ℝ)
    (hσ : Measurable σ) (D : Ω → ℕ → ℝ) (hD : ∀ j : ℕ, Measurable fun ω => D ω j) (hD0 : ∀ ω j, 0 ≤ D ω j)
    (lo hi kk Mδ : ℝ) (hlh : lo ≤ hi) (hkk : 0 ≤ kk)
    (A : ℝ → ℝ → Ω → ℕ → ℕ → ℝ)
    (hA : ∀ α β ω i j l, i ≤ j → j ≤ l → A α β ω i j + A α β ω j l = A α β ω i l)
    (hlin : ∀ α β : ℝ, lo ≤ α → α ≤ β → β ≤ hi → ∀ᵐ ω ∂P, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ N' i j : ℕ, i ≤ j → j ≤ N' → A α β ω i j ≤ ((j - i : ℕ) : ℝ) * (kk * (β - α)) + N' * ε N')
    (hbound : ∀ α β : ℝ, lo ≤ α → α ≤ β → β ≤ hi → ∀ᵐ ω ∂P, ∀ i j : ℕ, i < j → θ^[i] ω ∈ N → θ^[j] ω ∈ N →
      α < σ (θ^[i] ω) → σ (θ^[i] ω) < β → α < σ (θ^[j] ω) → σ (θ^[j] ω) < β →
        D (θ^[i] ω) (j - i) ≤ A α β ω i j)
    (hrange : ∀ ω ∈ N, σ ω ∈ Icc lo hi)
    (hnodiv : ∀ᵐ ω ∂P, ω ∈ N → ∀ t l : ℕ, σ ω ≠ lo + (hi - lo) * (l : ℝ) / 2 ^ t)
    (hdist : ∀ᵐ ω ∂P, ∀ i j : ℕ, i < j → θ^[i] ω ∈ N → θ^[j] ω ∈ N → σ (θ^[i] ω) ≠ σ (θ^[j] ω))
    (hev : ∀ᵐ ω ∂P, ω ∈ N → ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → Mδ ≤ D ω j) :
    ENNReal.ofReal Mδ * P N ≤ ENNReal.ofReal (kk * (hi - lo)) := by
  have hle : ∀ᵐ ω ∂P, N.indicator (fun _ => ENNReal.ofReal Mδ) ω ≤
      liminf (fun t => depthSum θ N σ D lo hi t ω) atTop := by
    filter_upwards [hnodiv, hdist, hev, ae_return_dyadic P hθ hN hσ lo hi] with ω h1 h2 h3 h4
    by_cases hω : ω ∈ N
    · rw [Set.indicator_of_mem hω]
      refine le_liminf_of_le (by isBoundedDefault) ?_
      exact eventually_ofReal_le_depthSum hω (hrange ω hω) (h1 hω)
        (fun j hj hjN => by simpa using h2 0 j hj hω hjN) h4 (h3 hω)
    · rw [Set.indicator_of_notMem hω]
      exact zero_le
  have hfatou := lintegral_liminf_le (μ := P) (u := atTop)
    (f := fun t => depthSum θ N σ D lo hi t)
    (fun t => measurable_depthSum hθ.measurable hN hσ hD lo hi t)
  calc ENNReal.ofReal Mδ * P N = ∫⁻ ω, N.indicator (fun _ => ENNReal.ofReal Mδ) ω ∂P := by
        rw [lintegral_indicator hN, setLIntegral_const]
    _ ≤ ∫⁻ ω, liminf (fun t => depthSum θ N σ D lo hi t ω) atTop ∂P := lintegral_mono_ae hle
    _ ≤ liminf (fun t => ∫⁻ ω, depthSum θ N σ D lo hi t ω ∂P) atTop := hfatou
    _ ≤ ENNReal.ofReal (kk * (hi - lo)) :=
        liminf_le_of_frequently_le' (Eventually.of_forall fun t =>
          lintegral_depthSum_le P θ hθ N hN σ hσ D hD hD0 lo hi kk hlh hkk A hA hlin hbound t).frequently

end AhlbergHoffman.Ordinary.DyadicFatouBoundAux
