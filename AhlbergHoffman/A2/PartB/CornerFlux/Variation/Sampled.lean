/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.FiniteVariation
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.IndexedParameter

/-!
# Cocycle values on a countable ordered parameter set

The lookup function below is used only on the enumerated set. Equal parameters
are required to carry equal cocycles, while different representatives of an end
may remain in the enumeration. The circular variation estimate then bounds every coordinate's variation.
-/

@[expose] public section

open Set
open scoped ENNReal

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- A consistent countable table of ordered genuine Busemann fields has the
circular variation bound as a function of its real parameter. -/
theorem exists_sampled_cocycle {ω : Config}
    (hvar : FiniteCyclicVariation ω) {q : ℕ → ℝ} {g : ℕ → Ray} {C : ℕ → Cocycle}
    (hg : ∀ n, g n ∈ rays ω (g n 0)) (hC : ∀ n, IsBusemann ω (g n) (C n))
    (hconsistent : ∀ i j, q i = q j → C i = C j)
    (horder : ∀ i j k, q i < q j → q j < q k → EndsCCW (g i) (g j) (g k)) :
    ∃ B : ℝ → Cocycle, (∀ n, B (q n) = C n) ∧
      (∀ t ∈ Set.range q, Additive (B t) ∧ IsDominated ω (B t)) ∧
      ∀ x y, eVariationOn (fun t => B t x y) (Set.range q) ≤
        ENNReal.ofReal (4 * (passageTime ω x y : ℝ)) := by
  classical
  let B : ℝ → Cocycle := Function.extend q C (fun _ _ _ => 0)
  let G : ℝ → Ray := Function.extend q g (fun _ => g 0)
  have hbq (n : ℕ) : B (q n) = C n :=
    (show C.FactorsThrough q from fun i j hij => hconsistent i j hij).extend_apply _ n
  have htable {t : ℝ} (ht : t ∈ Set.range q) :
      ∃ n, q n = t ∧ G t = g n ∧ B t = C n := by
    have ht' : ∃ n, q n = t := ht
    refine ⟨Classical.choose ht', Classical.choose_spec ht', ?_, ?_⟩
    · simp only [G, Function.extend, dite_eq_left ht']
    · simp only [B, Function.extend, dite_eq_left ht']
  have hG {t : ℝ} (ht : t ∈ Set.range q) : G t ∈ rays ω (G t 0) := by
    obtain ⟨n, _, hn, _⟩ := htable ht
    rw [hn]
    exact hg n
  have hB {t : ℝ} (ht : t ∈ Set.range q) : IsBusemann ω (G t) (B t) := by
    obtain ⟨n, _, hn, hBn⟩ := htable ht
    rw [hn, hBn]
    exact hC n
  refine ⟨B, hbq, ?_, ?_⟩
  · intro t ht
    exact ⟨isCocycle_of_isBusemann (hB ht), isDominated_of_isBusemann (hB ht)⟩
  · intro x y
    apply eVariationOn_le_of_finiteCyclicVariation hvar (fun _ ht => hG ht) _
      (fun _ ht => hB ht)
    intro a ha b hb c hc hab hbc
    obtain ⟨i, hi, hGi, _⟩ := htable ha
    obtain ⟨j, hj, hGj, _⟩ := htable hb
    obtain ⟨k, hk, hGk, _⟩ := htable hc
    rw [hGi, hGj, hGk]
    exact horder i j k (hi.symm ▸ hj.symm ▸ hab) (hj.symm ▸ hk.symm ▸ hbc)

end AhlbergHoffman.A2.PartB.CornerFlux
