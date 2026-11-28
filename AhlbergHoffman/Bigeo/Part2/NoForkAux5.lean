/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.NoForkAux4

/-!
# Absence of forks, helpers 5: the expectation bound

Integrating the pathwise bound: `n ∑_x P(x fork) ≤ 4 ∑_e E[N_e] + n (2n+1)² P(G_nᶜ)`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

theorem integral_fork_bound {P : Measure Config} {S : CanonicalData μ D₀}
    (hS : IsCanonicalData P μ D₀ S) (J : Chart μ D₀) (b₀ : ℝ≥0) {n : ℕ} (hn : 2 ≤ n) (H : ℝ)
    (Eb : Finset Edge)
    (hEb : ∀ e : Edge, (∀ w ∈ (e : Sym2 (ℤ × ℤ)), |w.1| ≤ 2 * (n : ℤ) ∧ |w.2| ≤ 2 * (n : ℤ)) → e ∈ Eb)
    (hN : ∀ e : Edge, AEMeasurable (fun ω => (edgeMult S J b₀ H ω e : ℝ≥0∞)) P)
    (hA : ∀ x, NullMeasurableSet (forkEvent S J x) P) :
    (n : ℝ≥0∞) * ∑ x ∈ boxF n, P (forkEvent S J x) ≤
      4 * ∑ e ∈ Eb, ∫⁻ ω, (edgeMult S J b₀ H ω e : ℝ≥0∞) ∂P +
        ((n : ℝ≥0∞) * ((2 * n + 1 : ℕ) ^ 2 : ℕ)) * P (GoodEvent S J b₀ n H)ᶜ := by
  set G := GoodEvent S J b₀ n H with hG
  set M := toMeasurable P Gᶜ with hM
  have hMm : MeasurableSet M := measurableSet_toMeasurable _ _
  have hPM : P M = P Gᶜ := measure_toMeasurable _
  set c : ℝ≥0∞ := (n : ℝ≥0∞) * ((2 * n + 1 : ℕ) ^ 2 : ℕ) with hc
  have hpt : ∀ ω, (n : ℝ≥0∞) * ∑ x ∈ boxF n, (forkEvent S J x).indicator (1 : Config → ℝ≥0∞) ω ≤
      4 * ∑ e ∈ Eb, (edgeMult S J b₀ H ω e : ℝ≥0∞) + M.indicator (fun _ => c) ω := by
    intro ω
    by_cases hω : ω ∈ G
    · exact (pointwise_fork_bound hS J b₀ hn H Eb hEb hω).trans le_self_add
    · have hωM : ω ∈ M := subset_toMeasurable _ _ hω
      rw [Set.indicator_of_mem hωM]
      refine le_trans ?_ le_add_self
      have h1 : ∑ x ∈ boxF n, (forkEvent S J x).indicator (1 : Config → ℝ≥0∞) ω ≤
          ((2 * n + 1 : ℕ) ^ 2 : ℕ) := by
        calc _ ≤ ∑ x ∈ boxF n, (1 : ℝ≥0∞) :=
              Finset.sum_le_sum fun x _ => Set.indicator_le_self' (fun _ _ => zero_le_one) ω |>.trans
                (by simp)
          _ = ((2 * n + 1 : ℕ) ^ 2 : ℕ) := by simp [card_boxF]
      rw [hc]
      gcongr
  have hint := lintegral_mono (μ := P) hpt
  have hL : ∫⁻ ω, (n : ℝ≥0∞) * ∑ x ∈ boxF n, (forkEvent S J x).indicator (1 : Config → ℝ≥0∞) ω ∂P =
      (n : ℝ≥0∞) * ∑ x ∈ boxF n, P (forkEvent S J x) := by
    rw [lintegral_const_mul' _ _ (by simp), lintegral_finsetSum']
    · congr 1
      refine Finset.sum_congr rfl fun x _ => lintegral_indicator_one₀ (hA x)
    · intro x _
      exact (measurable_one.aemeasurable).indicator₀ (hA x)
  have hSum : AEMeasurable (fun ω => 4 * ∑ e ∈ Eb, (edgeMult S J b₀ H ω e : ℝ≥0∞)) P := by
    refine AEMeasurable.const_mul ?_ _
    have := Finset.aemeasurable_sum Eb (fun e _ => hN e)
    convert this using 1
    ext ω; simp
  have hR : ∫⁻ ω, (4 * ∑ e ∈ Eb, (edgeMult S J b₀ H ω e : ℝ≥0∞) + M.indicator (fun _ => c) ω) ∂P =
      4 * ∑ e ∈ Eb, ∫⁻ ω, (edgeMult S J b₀ H ω e : ℝ≥0∞) ∂P + c * P M := by
    rw [lintegral_add_left' hSum, lintegral_const_mul' _ _ (by simp), lintegral_finsetSum' _ (fun e _ => hN e),
      lintegral_indicator_const hMm]
  rw [hL, hR, hPM] at hint
  exact hint

end AhlbergHoffman.Bigeo.Part2
