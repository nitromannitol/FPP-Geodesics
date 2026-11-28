/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Obligations.Differences.UniformBoundAuxGeometry
public import AhlbergHoffman.R418.Metric.Box

/-!
# The density of passing sites for the upper error

Source: Part I, Section 7 and (7.4) ("Choose a deterministic cutoff with positive
probability of passing it at zero. The density argument for (M) applies to its set of passing sites."). With the
event `goodSet μ ε K` of environments satisfying the root-0 upper bound `E_z(0, b) ≤ ε |b| + K`, if the bound
holds almost surely for some `K`, then for every density `θ > 0` a cutoff `K` can be chosen with
`P(goodSet μ ε K) > 1 - θ`, and the square ergodic theorem bounds the density of the sites `p` with
`envAct p ω ∉ goodSet μ ε K` in all large boxes.
-/

@[expose] public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.UniformBoundAux

/-- **The passing event**: environments satisfying the root-0 upper bound
`T(0, z) - T(b, z) - μ(z) + μ(z - b) ≤ ε |b| + K` for all sites `b, z`. -/
def goodSet (μ : PlaneNorm) (ε K : ℝ) : Set Config :=
  {ω | ∀ b z : ℤ × ℤ, (passageTime ω 0 z : ℝ) - passageTime ω b z - μ.1 (toPlane z) + μ.1 (toPlane (z - b)) ≤
    ε * ‖toPlane b‖ + K}

theorem measurableSet_goodSet (μ : PlaneNorm) (ε K : ℝ) : MeasurableSet (goodSet μ ε K) := by
  have h : goodSet μ ε K = ⋂ b : ℤ × ℤ, ⋂ z : ℤ × ℤ, {ω | (passageTime ω 0 z : ℝ) - passageTime ω b z -
      μ.1 (toPlane z) + μ.1 (toPlane (z - b)) ≤ ε * ‖toPlane b‖ + K} := by
    ext ω
    simp [goodSet]
  rw [h]
  refine MeasurableSet.iInter fun b => MeasurableSet.iInter fun z => measurableSet_le ?_ measurable_const
  exact ((((Shape.measurable_passageTime_real 0 z).sub (Shape.measurable_passageTime_real b z)).sub
    measurable_const).add measurable_const)

theorem goodSet_mono (μ : PlaneNorm) (ε : ℝ) {K K' : ℝ} (h : K ≤ K') : goodSet μ ε K ⊆ goodSet μ ε K' :=
  fun _ hω b z => (hω b z).trans (by linarith)

/-- If the root-0 upper bound holds almost surely with some finite constant, a deterministic cutoff `K` makes the
failure probability smaller than any `θ > 0`. -/
theorem exists_nat_real_compl_lt (P : Measure Config) [IsProbabilityMeasure P] (μ : PlaneNorm) (ε : ℝ)
    (h : ∀ᵐ ω ∂P, ∃ K : ℝ, ω ∈ goodSet μ ε K) {θ : ℝ} (hθ : 0 < θ) :
    ∃ K : ℕ, P.real (goodSet μ ε (K : ℝ))ᶜ < θ := by
  set s : ℕ → Set Config := fun K => (goodSet μ ε (K : ℝ))ᶜ with hs
  have hsm : ∀ K, MeasurableSet (s K) := fun K => (measurableSet_goodSet μ ε K).compl
  have hanti : Antitone s := fun a b hab =>
    Set.compl_subset_compl.2 (goodSet_mono μ ε (by exact_mod_cast hab))
  have hinter : P (⋂ K, s K) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 h)
    simp only [mem_iInter, hs, mem_compl_iff] at hω
    simp only [mem_ofPred_eq, not_exists]
    intro K hK
    obtain ⟨N, hN⟩ := exists_nat_ge K
    exact hω N (goodSet_mono μ ε hN hK)
  have htend := tendsto_measure_iInter_atTop (μ := P) (fun K => (hsm K).nullMeasurableSet)
    hanti ⟨0, measure_ne_top P _⟩
  rw [hinter] at htend
  obtain ⟨K, hK⟩ := (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hθ))).exists
  refine ⟨K, ?_⟩
  rw [Measure.real]
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 hK |>.trans_le
    (ENNReal.toReal_ofReal hθ.le).le

open Classical in
/-- **Density of failing sites** (the density argument of (M), Part I, (7.4)): almost surely, for every `m, n` there
are a cutoff `K` and a radius `r₀` such that the sites `p` of the box of radius `r ≥ r₀` where the shifted environment
fails the root-0 upper bound at `ε = 1 / (m + 1)` form a fraction at most `1 / (n + 1)` of the box. -/
theorem ae_density (P : Measure Config) [IsProbabilityMeasure P] {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (μ : PlaneNorm)
    (h : ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ω ∈ goodSet μ ε K) :
    ∀ᵐ ω ∂P, ∀ m n : ℕ, ∃ K : ℕ, ∃ r₀ : ℕ, ∀ r ≥ r₀,
      (((Shape.box r).filter fun p => R418.envAct p ω ∉ goodSet μ (1 / ((m : ℝ) + 1)) (K : ℝ)).card : ℝ) ≤
        1 / ((n : ℝ) + 1) * (2 * r + 1) ^ 2 := by
  refine ae_all_iff.2 fun m => ae_all_iff.2 fun n => ?_
  have hε : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  have hθ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨K, hK⟩ := exists_nat_real_compl_lt P μ (1 / ((m : ℝ) + 1))
    (by filter_upwards [h] with ω hω using hω _ hε) hθ
  filter_upwards [R418.ae_eventually_card_filter_le hPF (measurableSet_goodSet μ (1 / ((m : ℝ) + 1)) K).compl
    hK] with ω ⟨r₀, hr₀⟩
  exact ⟨K, r₀, fun r hr => by convert hr₀ r hr using 4; exact Iff.rfl⟩

end AhlbergHoffman.Ordinary.UniformBoundAux
