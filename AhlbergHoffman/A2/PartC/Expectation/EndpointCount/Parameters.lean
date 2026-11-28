/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Expectation.Probability
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Sequential deterministic choices for the endpoint errors -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal Classical BigOperators

namespace AhlbergHoffman.A2.PartC

theorem expectationEnd_tendsto_nat_mul {f : ℕ → ℝ≥0∞}
    (hf : Tendsto f atTop (𝓝 0)) (M : ℕ) :
    Tendsto (fun k => (M : ℝ≥0∞) * f k) atTop (𝓝 0) := by
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_const_zero,
    mul_zero] using
    tendsto_finsetSum (Finset.range M) (fun _ _ => hf)

theorem expectationEnd_choose_parameters
    (A D D' : ℕ → ℝ≥0∞) (B B' : ℕ → ℕ → ℝ≥0∞)
    (Q Q' T T' : ℕ → ℕ → ℕ → ℝ≥0∞)
    (hA : Tendsto A atTop (𝓝 0)) (hD : Tendsto D atTop (𝓝 0))
    (hD' : Tendsto D' atTop (𝓝 0))
    (hB : ∀ m, Tendsto (B m) atTop (𝓝 0)) (hB' : ∀ m, Tendsto (B' m) atTop (𝓝 0))
    (hT : ∀ m, 1 ≤ m → ∀ n, Tendsto (T m n) atTop (𝓝 0))
    (hT' : ∀ m, 1 ≤ m → ∀ n, Tendsto (T' m n) atTop (𝓝 0))
    (hQ : ∀ m n K, Q m n K ≤ D m + B m n + T m n K)
    (hQ' : ∀ m n K, Q' m n K ≤ D' m + B' m n + T' m n K)
    (M : ℕ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ m n K : ℕ, 1 ≤ m ∧ A m + (M : ℝ≥0∞) * (Q m n K + Q' m n K) ≤ ε := by
  let δ := ε / 3
  have hδ : 0 < δ := ENNReal.div_pos_iff.mpr ⟨hε.ne', by norm_num⟩
  have h0 : Tendsto (fun m => A m + (M : ℝ≥0∞) * (D m + D' m)) atTop (𝓝 0) := by
    simpa only [add_zero] using hA.add (expectationEnd_tendsto_nat_mul
      (by simpa only [add_zero] using hD.add hD') M)
  obtain ⟨m, hm, h0m⟩ := ((eventually_ge_atTop 1).and
    (ENNReal.tendsto_nhds_zero.mp h0 δ hδ)).exists
  have h1 : Tendsto (fun n => (M : ℝ≥0∞) * (B m n + B' m n)) atTop (𝓝 0) :=
    expectationEnd_tendsto_nat_mul (by simpa only [add_zero] using (hB m).add (hB' m)) M
  obtain ⟨n, h1n⟩ := (ENNReal.tendsto_nhds_zero.mp h1 δ hδ).exists
  have h2 : Tendsto (fun K => (M : ℝ≥0∞) * (T m n K + T' m n K)) atTop (𝓝 0) :=
    expectationEnd_tendsto_nat_mul
      (by simpa only [add_zero] using (hT m hm n).add (hT' m hm n)) M
  obtain ⟨K, h2K⟩ := (ENNReal.tendsto_nhds_zero.mp h2 δ hδ).exists
  refine ⟨m, n, K, hm, ?_⟩
  calc
    A m + (M : ℝ≥0∞) * (Q m n K + Q' m n K) ≤
        A m + (M : ℝ≥0∞) * ((D m + B m n + T m n K) + (D' m + B' m n + T' m n K)) :=
      add_le_add le_rfl (by gcongr; exacts [hQ m n K, hQ' m n K])
    _ = (A m + (M : ℝ≥0∞) * (D m + D' m)) +
        (M : ℝ≥0∞) * (B m n + B' m n) + (M : ℝ≥0∞) * (T m n K + T' m n K) := by
      simp only [mul_add]
      ac_rfl
    _ ≤ δ + δ + δ := add_le_add (add_le_add h0m h1n) h2K
    _ = ε := by
      rw [show δ + δ + δ = δ * 3 by
        rw [show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num, mul_add, mul_add, mul_one]]
      exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)

end AhlbergHoffman.A2.PartC
