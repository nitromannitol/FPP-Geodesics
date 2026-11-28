/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Core.Completion
public import AhlbergHoffman.Statements.IsIIDWeights
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi

/-!
# The pair of completions has the law of two independent environments

Source: Part I, Section 11 (the two completed environments are independent because
they use disjoint sets of the original coordinates and independent fillings; each has the original iid law).

For the product law `P = ⨂ F`, the pair `(upperCompletion ω ξ⁺, lowerCompletion ω ξ⁻)` under `P ⊗ (P ⊗ P)` has law
`P ⊗ P`. Both sides are identified with the product measure on `Edge ⊕ Edge → ℝ≥0` by comparing measures of
finite boxes: a box over finitely many coordinates of the pair pulls back to a box over the physical coordinates
(the edges wholly in `{x₂ ≥ 0}` read by the upper completion and the edges wholly in `{x₂ ≤ -1}` read by the lower
completion, two disjoint sets) and the two fillings.

* `IndependentCompletionsAux.eq_infinitePi_of_iid`: an i.i.d. law is the infinite product of its marginal;
* `IndependentCompletionsAux.map_completions_infinitePi_sum`: the pair of completions, read as a function on
  `Edge ⊕ Edge`, has the law of the product measure on `Edge ⊕ Edge`;
* `IndependentCompletionsAux.map_completions_infinitePi`: the pair of completions has the law `P ⊗ P`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Ordinary.IndependentCompletionsAux

open AhlbergHoffman

/-- The edges with both endpoints in `{x₂ ≥ 0}`. -/
def IsUp (e : Edge) : Prop := ∀ v ∈ (e : Sym2 (ℤ × ℤ)), 0 ≤ v.2

/-- The edges with both endpoints in `{x₂ ≤ -1}`. -/
def IsLow (e : Edge) : Prop := ∀ v ∈ (e : Sym2 (ℤ × ℤ)), v.2 ≤ -1

/-- No edge lies wholly in both `{x₂ ≥ 0}` and `{x₂ ≤ -1}`. -/
theorem not_isLow_of_isUp {e : Edge} (h : IsUp e) : ¬IsLow e := by
  intro hl
  obtain ⟨s, hs⟩ := e
  induction s using Sym2.ind with
  | _ a b =>
    have h1 := h a (Sym2.mem_mk_left a b)
    have h2 := hl a (Sym2.mem_mk_left a b)
    omega

/-- No edge lies wholly in both `{x₂ ≤ -1}` and `{x₂ ≥ 0}`. -/
theorem not_isUp_of_isLow {e : Edge} (h : IsLow e) : ¬IsUp e := fun hu => not_isLow_of_isUp hu h

/-- An i.i.d. law of the weights is the infinite product of the marginal law. -/
theorem eq_infinitePi_of_iid {P : Measure Config} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F) : P = Measure.infinitePi (fun _ : Edge => F) := by
  have h := iIndepFun.hasLaw_infinitePi (X := fun (e : Edge) (ω : Config) => ω e)
    (μ := fun _ => F) hP.2 hP.1 measurable_id.aemeasurable
  have := h.map_eq
  simpa using this

theorem mem_pi_sum_iff (s : Finset (Edge ⊕ Edge)) (t : Edge ⊕ Edge → Set ℝ≥0)
    (x : Edge ⊕ Edge → ℝ≥0) :
    x ∈ (s : Set (Edge ⊕ Edge)).pi t ↔
      (∀ e ∈ s.toLeft, x (Sum.inl e) ∈ t (Sum.inl e)) ∧
        ∀ e ∈ s.toRight, x (Sum.inr e) ∈ t (Sum.inr e) := by
  simp only [Set.mem_pi, Finset.mem_coe, Finset.mem_toLeft, Finset.mem_toRight]
  exact ⟨fun h => ⟨fun e he => h _ he, fun e he => h _ he⟩, by
    rintro ⟨h1, h2⟩ (e | e) he
    exacts [h1 e he, h2 e he]⟩

theorem prod_sum_split (F : Measure ℝ≥0) (s : Finset (Edge ⊕ Edge)) (t : Edge ⊕ Edge → Set ℝ≥0) :
    ∏ i ∈ s, F (t i) = (∏ e ∈ s.toLeft, F (t (Sum.inl e))) * ∏ e ∈ s.toRight, F (t (Sum.inr e)) :=
  Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight s fun i => F (t i)

/-- Two independent copies of the product law, read on `Edge ⊕ Edge`, give the product law on `Edge ⊕ Edge`. -/
theorem prod_law (F : Measure ℝ≥0) [IsProbabilityMeasure F] :
    ((Measure.infinitePi fun _ : Edge => F).prod (Measure.infinitePi fun _ : Edge => F)).map
        (fun p => Sum.elim p.1 p.2) = Measure.infinitePi fun _ : Edge ⊕ Edge => F := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hm : Measurable (fun p : Config × Config => (Sum.elim p.1 p.2 : Edge ⊕ Edge → ℝ≥0)) := by
    refine measurable_pi_iff.2 ?_
    rintro (e | e)
    · exact (measurable_pi_apply e).comp measurable_fst
    · exact (measurable_pi_apply e).comp measurable_snd
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have : (fun p : Config × Config => (Sum.elim p.1 p.2 : Edge ⊕ Edge → ℝ≥0)) ⁻¹'
      (s : Set (Edge ⊕ Edge)).pi t =
      ((s.toLeft : Set Edge).pi fun e => t (Sum.inl e)) ×ˢ
        ((s.toRight : Set Edge).pi fun e => t (Sum.inr e)) := by
    ext ⟨v, w⟩
    rw [Set.mem_preimage, mem_pi_sum_iff]
    simp only [Set.mem_prod, Set.mem_pi, Finset.mem_coe, Sum.elim_inl, Sum.elim_inr]
  rw [this, Measure.prod_prod, Measure.infinitePi_pi _ (fun e _ => ht _),
    Measure.infinitePi_pi _ (fun e _ => ht _), prod_sum_split]

/-- The pair of completions of independent configurations, read as a function on `Edge ⊕ Edge`. -/
theorem measurable_completionsSum :
    Measurable (fun t : Config × Config × Config =>
      (Sum.elim (upperCompletion t.1 t.2.1) (lowerCompletion t.1 t.2.2) : Edge ⊕ Edge → ℝ≥0)) := by
  refine measurable_pi_iff.2 ?_
  rintro (e | e)
  · exact (measurable_pi_apply e).comp
      (measurable_upperCompletion.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  · exact (measurable_pi_apply e).comp
      (measurable_lowerCompletion.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

/-- **Cylinder computation** (Part I, Section 11). The pair of completions of three independent copies of the product
law, read on `Edge ⊕ Edge`, has the product law on `Edge ⊕ Edge`. -/
theorem map_completions_infinitePi_sum (F : Measure ℝ≥0) [IsProbabilityMeasure F] :
    ((Measure.infinitePi fun _ : Edge => F).prod
        ((Measure.infinitePi fun _ : Edge => F).prod (Measure.infinitePi fun _ : Edge => F))).map
      (fun t : Config × Config × Config =>
        (Sum.elim (upperCompletion t.1 t.2.1) (lowerCompletion t.1 t.2.2) : Edge ⊕ Edge → ℝ≥0)) =
      Measure.infinitePi fun _ : Edge ⊕ Edge => F := by
  classical
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply measurable_completionsSum (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  set sL := s.toLeft
  set sR := s.toRight
  let sW : Finset Edge := sL.filter IsUp ∪ sR.filter IsLow
  let tW : Edge → Set ℝ≥0 := fun e => if IsUp e then t (Sum.inl e) else t (Sum.inr e)
  let sU : Finset Edge := sL.filter (¬IsUp ·)
  let sD : Finset Edge := sR.filter (¬IsLow ·)
  have htWu : ∀ e, IsUp e → tW e = t (Sum.inl e) := fun e he => ite_eq_left he
  have htWl : ∀ e, IsLow e → tW e = t (Sum.inr e) := fun e he => ite_eq_right (not_isUp_of_isLow he)
  have hpre : (fun t : Config × Config × Config =>
      (Sum.elim (upperCompletion t.1 t.2.1) (lowerCompletion t.1 t.2.2) : Edge ⊕ Edge → ℝ≥0)) ⁻¹'
      (s : Set (Edge ⊕ Edge)).pi t =
      ((sW : Set Edge).pi tW) ×ˢ
        (((sU : Set Edge).pi fun e => t (Sum.inl e)) ×ˢ ((sD : Set Edge).pi fun e => t (Sum.inr e))) := by
    ext ⟨ω, ξp, ξm⟩
    rw [Set.mem_preimage, mem_pi_sum_iff]
    simp only [Set.mem_prod, Set.mem_pi, Finset.mem_coe, Sum.elim_inl, Sum.elim_inr, sW, sU, sD,
      Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_, ?_⟩
      · rintro e (⟨he, hU⟩ | ⟨he, hL⟩)
        · have := h1 e he
          rwa [upperCompletion_apply_of _ _ hU, ← htWu e hU] at this
        · have := h2 e he
          rwa [lowerCompletion_apply_of _ _ hL, ← htWl e hL] at this
      · rintro e ⟨he, hU⟩
        have := h1 e he
        rwa [upperCompletion_apply_of_not _ _ hU] at this
      · rintro e ⟨he, hL⟩
        have := h2 e he
        rwa [lowerCompletion_apply_of_not _ _ hL] at this
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun e he => ?_, fun e he => ?_⟩
      · by_cases hU : IsUp e
        · have := h1 e (Or.inl ⟨he, hU⟩)
          rwa [htWu e hU, ← upperCompletion_apply_of ω ξp hU] at this
        · rw [upperCompletion_apply_of_not _ _ hU]
          exact h2 e ⟨he, hU⟩
      · by_cases hL : IsLow e
        · have := h1 e (Or.inr ⟨he, hL⟩)
          rwa [htWl e hL, ← lowerCompletion_apply_of ω ξm hL] at this
        · rw [lowerCompletion_apply_of_not _ _ hL]
          exact h3 e ⟨he, hL⟩
  rw [hpre, Measure.prod_prod, Measure.prod_prod,
    Measure.infinitePi_pi _ (fun e _ => by simp only [tW]; split_ifs <;> exact ht _),
    Measure.infinitePi_pi _ (fun e _ => ht _), Measure.infinitePi_pi _ (fun e _ => ht _)]
  have hdisj : Disjoint (sL.filter IsUp) (sR.filter IsLow) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact not_isUp_of_isLow (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
  have h1 : ∏ e ∈ sL.filter IsUp, F (tW e) = ∏ e ∈ sL.filter IsUp, F (t (Sum.inl e)) :=
    Finset.prod_congr rfl fun e he => by rw [htWu e (Finset.mem_filter.1 he).2]
  have h2 : ∏ e ∈ sR.filter IsLow, F (tW e) = ∏ e ∈ sR.filter IsLow, F (t (Sum.inr e)) :=
    Finset.prod_congr rfl fun e he => by rw [htWl e (Finset.mem_filter.1 he).2]
  rw [prod_sum_split, Finset.prod_union hdisj, h1, h2,
    ← Finset.prod_filter_mul_prod_filter_not sL IsUp,
    ← Finset.prod_filter_mul_prod_filter_not sR IsLow]
  ring

/-- **The pair of completions has the law `P ⊗ P`** for the product law `P = ⨂ F` (Part I, Section 11). -/
theorem map_completions_infinitePi (F : Measure ℝ≥0) [IsProbabilityMeasure F] :
    ((Measure.infinitePi fun _ : Edge => F).prod
        ((Measure.infinitePi fun _ : Edge => F).prod (Measure.infinitePi fun _ : Edge => F))).map
      (fun t : Config × Config × Config => (upperCompletion t.1 t.2.1, lowerCompletion t.1 t.2.2)) =
      (Measure.infinitePi fun _ : Edge => F).prod (Measure.infinitePi fun _ : Edge => F) := by
  let E := MeasurableEquiv.sumPiEquivProdPi (fun _ : Edge ⊕ Edge => ℝ≥0)
  have h1 := map_completions_infinitePi_sum F
  have h2 := prod_law F
  have hmP : Measurable (fun p : Config × Config => (Sum.elim p.1 p.2 : Edge ⊕ Edge → ℝ≥0)) := by
    refine measurable_pi_iff.2 ?_
    rintro (e | e)
    · exact (measurable_pi_apply e).comp measurable_fst
    · exact (measurable_pi_apply e).comp measurable_snd
  have e1 : (fun t : Config × Config × Config => (upperCompletion t.1 t.2.1, lowerCompletion t.1 t.2.2)) =
      E ∘ fun t : Config × Config × Config =>
        (Sum.elim (upperCompletion t.1 t.2.1) (lowerCompletion t.1 t.2.2) : Edge ⊕ Edge → ℝ≥0) := rfl
  have e2 : (id : Config × Config → Config × Config) =
      E ∘ fun p : Config × Config => (Sum.elim p.1 p.2 : Edge ⊕ Edge → ℝ≥0) := rfl
  rw [e1, ← Measure.map_map E.measurable measurable_completionsSum, h1, ← h2,
    Measure.map_map E.measurable hmP, ← e2, Measure.map_id]

end AhlbergHoffman.Ordinary.IndependentCompletionsAux
