/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core.Coupling
public import AhlbergHoffman.Infra.Ergodic.IIDPermutation
public import AhlbergHoffman.Statements.AssumptionA1

/-!
# Law of the horizontal-cut coupling

For the i.i.d. product law `P = ⨂ F`, the pair `(V_n, W_n)` has law `P ⊗ P` under `P ⊗ P_aux`
(display `eq:cut-coupling`). Both sides are identified with the product measure on
`Edge ⊕ Edge → ℝ≥0` by comparing measures of finite boxes.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace AhlbergHoffman.Bigeo.Part1

open AhlbergHoffman

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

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

theorem cut_law (F : Measure ℝ≥0) [IsProbabilityMeasure F] (J : Chart μ D₀) (n : ℕ) :
    ((Measure.infinitePi fun _ : Edge => F).prod
        (auxLaw (Measure.infinitePi fun _ : Edge => F))).map
        (fun p : Config × AuxConfig => (Sum.elim (cutV J n p.1 p.2) (cutW J n p.1 p.2) :
          Edge ⊕ Edge → ℝ≥0)) = Measure.infinitePi fun _ : Edge ⊕ Edge => F := by
  classical
  set P : Measure Config := Measure.infinitePi fun _ : Edge => F with hP
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hm : Measurable (fun p : Config × AuxConfig =>
      (Sum.elim (cutV J n p.1 p.2) (cutW J n p.1 p.2) : Edge ⊕ Edge → ℝ≥0)) := by
    refine measurable_pi_iff.2 ?_
    rintro (e | e)
    · exact (measurable_pi_apply e).comp (measurable_cutV J n)
    · exact (measurable_pi_apply e).comp (measurable_cutW J n)
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  set sL := s.toLeft
  set sR := s.toRight
  let sU : Finset Edge := sL.filter (· ∈ upperEdges J n) ∪ sR.filter (· ∉ upperEdges J n)
  let tU : Edge → Set ℝ≥0 := fun e => if e ∈ upperEdges J n then t (Sum.inl e) else t (Sum.inr e)
  let sA : Finset Edge := sL.filter (· ∉ upperEdges J n)
  let sD : Finset Edge := sR.filter (· ∈ upperEdges J n)
  have hpre : (fun p : Config × AuxConfig =>
      (Sum.elim (cutV J n p.1 p.2) (cutW J n p.1 p.2) : Edge ⊕ Edge → ℝ≥0)) ⁻¹'
      (s : Set (Edge ⊕ Edge)).pi t =
      ((sU : Set Edge).pi tU) ×ˢ
        ((fun Ξ : AuxConfig => Ξ n) ⁻¹'
          (((sA : Set Edge).pi fun e => t (Sum.inl e)) ×ˢ
            ((sD : Set Edge).pi fun e => t (Sum.inr e)))) := by
    ext ⟨U, Ξ⟩
    rw [Set.mem_preimage, mem_pi_sum_iff]
    simp only [Set.mem_prod, Set.mem_pi, Finset.mem_coe,
      Sum.elim_inl, Sum.elim_inr, sU, tU, sA, sD, Finset.mem_union, Finset.mem_filter, cutV, cutW]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_, ?_⟩
      · rintro e (⟨he, hS⟩ | ⟨he, hS⟩)
        · have := h1 e he
          simpa [hS] using this
        · have := h2 e he
          simpa [hS] using this
      · intro e he'
        obtain ⟨he, hS⟩ := Finset.mem_filter.1 he'
        have := h1 e he
        simpa [hS] using this
      · intro e he'
        obtain ⟨he, hS⟩ := Finset.mem_filter.1 he'
        have := h2 e he
        simpa [hS] using this
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun e he => ?_, fun e he => ?_⟩
      · by_cases hS : e ∈ upperEdges J n
        · have := h1 e (Or.inl ⟨he, hS⟩)
          simpa [hS] using this
        · have := h2 e (Finset.mem_filter.2 ⟨he, hS⟩)
          simpa [hS] using this
      · by_cases hS : e ∈ upperEdges J n
        · have := h3 e (Finset.mem_filter.2 ⟨he, hS⟩)
          simpa [hS] using this
        · have := h1 e (Or.inr ⟨he, hS⟩)
          simpa [hS] using this
  rw [hpre, Measure.prod_prod]
  have hmeas : MeasurableSet
      (((sA : Set Edge).pi fun e => t (Sum.inl e)) ×ˢ
            ((sD : Set Edge).pi fun e => t (Sum.inr e))) :=
    (MeasurableSet.pi sA.countable_toSet fun e _ => ht _).prod
      (MeasurableSet.pi sD.countable_toSet fun e _ => ht _)
  have haux : auxLaw P ((fun Ξ : AuxConfig => Ξ n) ⁻¹'
      (((sA : Set Edge).pi fun e => t (Sum.inl e)) ×ˢ
            ((sD : Set Edge).pi fun e => t (Sum.inr e)))) =
      P.prod P (((sA : Set Edge).pi fun e => t (Sum.inl e)) ×ˢ
            ((sD : Set Edge).pi fun e => t (Sum.inr e))) := by
    have := (measurePreserving_eval_infinitePi (fun _ : ℕ => P.prod P) n).measure_preimage
      hmeas.nullMeasurableSet
    exact this
  have hU : (Measure.infinitePi fun _ : Edge => F) ((sU : Set Edge).pi tU) =
      ∏ e ∈ sU, F (tU e) :=
    Measure.infinitePi_pi (fun _ : Edge => F) (fun e _ => by simp only [tU]; split_ifs <;> exact ht _)
  rw [haux, Measure.prod_prod, hP, hU, Measure.infinitePi_pi _ (fun e _ => ht _),
    Measure.infinitePi_pi _ (fun e _ => ht _)]
  have hdisj : Disjoint (sL.filter (· ∈ upperEdges J n)) (sR.filter (· ∉ upperEdges J n)) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
  have h1 : ∏ e ∈ sL.filter (· ∈ upperEdges J n), F (tU e) = ∏ e ∈ sL.filter (· ∈ upperEdges J n), F (t (Sum.inl e)) :=
    Finset.prod_congr rfl fun e he => by simp [tU, (Finset.mem_filter.1 he).2]
  have h2 : ∏ e ∈ sR.filter (· ∉ upperEdges J n), F (tU e) = ∏ e ∈ sR.filter (· ∉ upperEdges J n), F (t (Sum.inr e)) :=
    Finset.prod_congr rfl fun e he => by simp [tU, (Finset.mem_filter.1 he).2]
  rw [prod_sum_split, Finset.prod_union hdisj, h1, h2,
    ← Finset.prod_filter_mul_prod_filter_not sL (· ∈ upperEdges J n),
    ← Finset.prod_filter_mul_prod_filter_not sR (· ∈ upperEdges J n)]
  ring

theorem map_cut_coupling_infinitePi (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (J : Chart μ D₀) (n : ℕ) :
    (((Measure.infinitePi fun _ : Edge => F).prod
        (auxLaw (Measure.infinitePi fun _ : Edge => F))).map
      fun p : Config × AuxConfig => (cutV J n p.1 p.2, cutW J n p.1 p.2)) =
      (Measure.infinitePi fun _ : Edge => F).prod (Measure.infinitePi fun _ : Edge => F) := by
  let E := MeasurableEquiv.sumPiEquivProdPi (fun _ : Edge ⊕ Edge => ℝ≥0)
  have hE : ∀ x : Config × Config, E (Sum.elim x.1 x.2) = x := fun x => rfl
  have h1 := cut_law F J n
  have h2 := prod_law F
  have hmV : Measurable (fun p : Config × AuxConfig => (cutV J n p.1 p.2, cutW J n p.1 p.2)) :=
    (measurable_cutV J n).prodMk (measurable_cutW J n)
  have hmE : Measurable (fun p : Config × AuxConfig =>
      (Sum.elim (cutV J n p.1 p.2) (cutW J n p.1 p.2) : Edge ⊕ Edge → ℝ≥0)) := by
    refine measurable_pi_iff.2 ?_
    rintro (e | e)
    · exact (measurable_pi_apply e).comp (measurable_cutV J n)
    · exact (measurable_pi_apply e).comp (measurable_cutW J n)
  have hmP : Measurable (fun p : Config × Config => (Sum.elim p.1 p.2 : Edge ⊕ Edge → ℝ≥0)) := by
    refine measurable_pi_iff.2 ?_
    rintro (e | e)
    · exact (measurable_pi_apply e).comp measurable_fst
    · exact (measurable_pi_apply e).comp measurable_snd
  have e1 : (fun p : Config × AuxConfig => (cutV J n p.1 p.2, cutW J n p.1 p.2)) =
      E ∘ fun p : Config × AuxConfig =>
        (Sum.elim (cutV J n p.1 p.2) (cutW J n p.1 p.2) : Edge ⊕ Edge → ℝ≥0) := rfl
  have e2 : (id : Config × Config → Config × Config) =
      E ∘ fun p : Config × Config => (Sum.elim p.1 p.2 : Edge ⊕ Edge → ℝ≥0) := rfl
  rw [e1, ← Measure.map_map E.measurable hmE, h1, ← h2, Measure.map_map E.measurable hmP, ← e2,
    Measure.map_id]

end AhlbergHoffman.Bigeo.Part1
