/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Config
public import AhlbergHoffman.Statements.Edge
public import AhlbergHoffman.R413.Chunk.Path
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Card

/-!
# Pathwise lower count in (9.1): helpers

Source: Part I, Section 9 and (9.1) (on A ∩ C, summing the conditional probabilities that the tested bond lies in its own output's D_n gives at least p_L (n/2 − o(n)); every witnessing ray gives this pathwise bound).

Two ingredients: an almost-sure statement for `F(· | [0, l])` bounds `F[0, l]` by the measure of the set where it holds,
and the edges `e_i` of an injective path are pairwise distinct, so that more than half of the first `n` edges being
heavy leaves at least `n/2 - i₀ - |Λ|` heavy edges with index at least `i₀` outside the finite set `Λ`.

* `MulLeTsumMeasureMemUpdateAux.measure_le_of_ae_cond`: `F S ≤ F {s | P s}` when `P` holds a.e. for `F(· | S)`;
* `MulLeTsumMeasureMemUpdateAux.toEdge_injective`: the edge map of an injective path is injective;
* `MulLeTsumMeasureMemUpdateAux.card_good_ge`: the number of good indices.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Ordinary.MulLeTsumMeasureMemUpdateAux

open AhlbergHoffman

/-- An almost-sure property under the conditional law `F(· | S)` holds on a set of full `F`-measure inside `S`, so
`F S` is at most the measure of the set where it holds. -/
theorem measure_le_of_ae_cond (F : Measure ℝ≥0) [IsProbabilityMeasure F] (S : Set ℝ≥0)
    (hS : MeasurableSet S) {P : ℝ≥0 → Prop} (h : ∀ᵐ s ∂(ProbabilityTheory.cond F S), P s) :
    F S ≤ F {s | P s} := by
  by_cases h0 : F S = 0
  · simp [h0]
  · have hne : (F S)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top F S)
    rw [ProbabilityTheory.cond, ae_iff, Measure.smul_apply, smul_eq_mul, mul_eq_zero] at h
    rcases h with h | h
    · exact absurd h hne
    · rw [← ae_iff, ae_restrict_iff' hS] at h
      exact measure_mono_ae (h.mono fun x hx hxS => hx hxS)

/-- The edge map `i ↦ e_i` of an injective adjacent path is injective. -/
theorem toEdge_injective {g : ℕ → ℤ × ℤ} (hadj : ∀ k, grid.Adj (g k) (g (k + 1)))
    (hinj : Function.Injective g) :
    Function.Injective (fun k => R413.toEdge (g k) (g (k + 1))) := by
  intro k l hkl
  have h' := congrArg (fun e : Edge => (e : Sym2 (ℤ × ℤ))) hkl
  simp only [R413.coe_toEdge (hadj k), R413.coe_toEdge (hadj l), Sym2.eq_iff] at h'
  rcases h' with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact hinj h1
  · have e1 := hinj h1
    have e2 := hinj h2
    omega

/-- If more than half of the first `n` indices satisfy `p`, then after discarding the indices below `i₀` and those whose
(injective) edge lies in `Λ`, at least `n / 2 - i₀ - |Λ|` indices remain. -/
theorem card_good_ge {E : Type*} [DecidableEq E] (e : ℕ → E) (he : Function.Injective e) (p : ℕ → Prop)
    [DecidablePred p] (n i₀ : ℕ) (Λ : Finset E)
    (hp : n < 2 * ((Finset.range n).filter p).card) :
    n / 2 - i₀ - Λ.card ≤
      (((Finset.range n).filter p).filter (fun i => i₀ ≤ i ∧ e i ∉ Λ)).card := by
  set S : Finset ℕ := (Finset.range n).filter p with hS
  have hsub : S ⊆ Finset.range i₀ ∪
      (S.filter (fun i => e i ∈ Λ) ∪ S.filter (fun i => i₀ ≤ i ∧ e i ∉ Λ)) := by
    intro i hi
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_filter]
    by_cases h1 : i < i₀
    · exact Or.inl h1
    · by_cases h2 : e i ∈ Λ
      · exact Or.inr (Or.inl ⟨hi, h2⟩)
      · exact Or.inr (Or.inr ⟨hi, by omega, h2⟩)
  have h1 : (S.filter (fun i => e i ∈ Λ)).card ≤ Λ.card :=
    Finset.card_le_card_of_injOn e (fun i hi => (Finset.mem_filter.1 hi).2) he.injOn
  have h2 := Finset.card_le_card hsub
  have h3 := Finset.card_union_le (Finset.range i₀)
    (S.filter (fun i => e i ∈ Λ) ∪ S.filter (fun i => i₀ ≤ i ∧ e i ∉ Λ))
  have h4 := Finset.card_union_le (S.filter (fun i => e i ∈ Λ))
    (S.filter (fun i => i₀ ≤ i ∧ e i ∉ Λ))
  rw [Finset.card_range] at h3
  omega

end AhlbergHoffman.Ordinary.MulLeTsumMeasureMemUpdateAux
