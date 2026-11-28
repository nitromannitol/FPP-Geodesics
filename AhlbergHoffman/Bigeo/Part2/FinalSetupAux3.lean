/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part2.BinBoundAux
public import AhlbergHoffman.Bigeo.Part2.BigeoShiftAux
public import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Set-up helpers for P2-20: the choice of `K`
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

/-- **Choice of `K`** from P1-31 (`h31`, its first clause) and P1-32 (`h32`). -/
theorem exists_K (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    {S : CanonicalData μ D₀} (hS : IsCanonicalData P μ D₀ S) (J : Chart μ D₀)
    (h31 : ∀ᵐ ω ∂P, ∀ z : ℤ × ℤ, ∃ H : ℕ, Confined J ω z H)
    (h32 : ∀ᵐ ω ∂P, ∀ (z : ℤ × ℤ) (H : ℝ), 1 ≤ H → (ω ∈ S.tildeR J z H ↔ Confined J ω z H))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ k : ℤ, (P (S.tildeR J (J.site k) (K : ℝ))ᶜ).toReal ≤ ε := by
  set T : ℕ → Set Config := fun n => S.tildeR J 0 ((max n 1 : ℕ) : ℝ) with hT
  have hTm : ∀ n, MeasurableSet (T n)ᶜ := fun n => (hS.measurableSet_tildeR J _ _).compl
  have hlim : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∈ (T n)ᶜ ↔ ω ∈ (∅ : Set Config) := by
    filter_upwards [h31, h32] with ω h1 h2
    obtain ⟨H, hH⟩ := h1 0
    refine eventually_atTop.2 ⟨H, fun n hn => ?_⟩
    simp only [mem_empty_iff_false, iff_false, mem_compl_iff, not_not, hT]
    rw [h2 0 _ (by exact_mod_cast le_max_right n 1)]
    exact hH.mono (by exact_mod_cast hn.trans (le_max_left n 1))
  have hconv := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P) atTop
    MeasurableSet.empty hTm hlim
  rw [measure_empty] at hconv
  have hconv' : Tendsto (fun n => (P (T n)ᶜ).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv
    simpa [Function.comp_def] using this
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hconv'.eventually (gt_mem_nhds hε))
  refine ⟨max N 1, le_max_right _ _, fun k => ?_⟩
  have hshift : (S.tildeR J (J.site k) ((max N 1 : ℕ) : ℝ))ᶜ =
      R418.envAct (J.site k) ⁻¹' (T N)ᶜ := by
    ext ω
    simp only [mem_compl_iff, mem_preimage, hT]
    rw [← tildeR_shift hS J 0 (J.site k) _ ω, zero_add]
  rw [hshift, measure_envAct_preimage P hP]
  exact (hN N le_rfl).le

end AhlbergHoffman.Bigeo.Part2
