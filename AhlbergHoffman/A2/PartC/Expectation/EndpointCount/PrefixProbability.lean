/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Expectation.EndpointCount.Prefixes

/-! # A deterministic empty-gap cutoff outside the prefix errors -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal Classical

namespace AhlbergHoffman.A2.PartC

theorem expectationEnd_tendsto_prefix_failure (P : Measure Config) [IsFiniteMeasure P]
    (G : Fin 6 → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (R : Fin 6 → Config → ℕ → ℤ × ℤ) (E : Config → ℕ → ℤ × ℤ)
    (hG : ∀ s, Measurable (G s)) (hR : ∀ s n, Measurable fun ω => R s ω n)
    {m : ℕ} (hm : 1 ≤ m) (D B : Set Config) (hD : MeasurableSet D) (hB : MeasurableSet B)
    (hgood : ∀ᵐ ω ∂P, IsMetricConfig ω ∧ (∀ j, R j ω ∈ rays ω 0) ∧ E ω ∈ rays ω 0 ∧
      ∀ i j : Fin 6, i < j → EndsCCW (R j ω) (E ω) (R i ω))
    (hcases : ∀ᵐ ω ∂P, ω ∉ D → ω ∉ B → ∀ α : Fin 5, α ≠ 2 →
      (∃ s : Fin 6, AgreeUpTo (R α.castSucc ω) (G s ω 0) m ∧
        AgreeUpTo (R α.succ ω) (G s ω 0) m ∧ ¬ AgreeUpTo (E ω) (G s ω 0) m) ∨
      ∃ s t : Fin 6, R α.castSucc ω = G s ω 0 ∧ R α.succ ω = G t ω 0 ∧
        ∀ g ∈ rays ω 0, ¬ EndsCCW (R α.castSucc ω) g (R α.succ ω)) :
    Tendsto (fun K => P ((expectationEnd_prefixEvent G R m K)ᶜ \ (D ∪ B)))
      atTop (𝓝 0) := by
  apply Barrier.tendsto_measure_zero_of_ae_eventually_not_mem P
    (fun K => (expectationEnd_prefixEvent G R m K)ᶜ \ (D ∪ B))
    (fun K => (expectationEnd_measurableSet_prefixEvent G R hG hR m K).compl.diff (hD.union hB))
  filter_upwards [hgood, hcases] with ω hg hc
  by_cases hbad : ω ∈ D ∪ B
  · exact Eventually.of_forall fun _ h => h.2 hbad
  have hn : ω ∉ D ∧ ω ∉ B := not_or.mp hbad
  filter_upwards [expectationEnd_eventually_prefixEvent hg.1 G R E hg.2.1 hg.2.2.1
    hg.2.2.2 hm (hc hn.1 hn.2)] with K hK
  exact fun h => h.1 hK

theorem expectationEnd_measure_prefix_failure_le (P : Measure Config)
    (Q D B : Set Config) : P Qᶜ ≤ P D + P B + P (Qᶜ \ (D ∪ B)) := by
  calc
    P Qᶜ ≤ P ((D ∪ B) ∪ (Qᶜ \ (D ∪ B))) := by
      apply measure_mono
      intro ω hω
      by_cases h : ω ∈ D ∪ B
      · exact Or.inl h
      · exact Or.inr ⟨hω, h⟩
    _ ≤ P (D ∪ B) + P (Qᶜ \ (D ∪ B)) := measure_union_le _ _
    _ ≤ P D + P B + P (Qᶜ \ (D ∪ B)) := add_le_add (measure_union_le _ _) le_rfl

end AhlbergHoffman.A2.PartC
