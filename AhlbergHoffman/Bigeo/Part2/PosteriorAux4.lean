/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.PosteriorAux2
public import AhlbergHoffman.Bigeo.Part2.PosteriorAux3

/-!
# Finite-pattern posterior identity

This module assembles the coordinate computations and the weighted product law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

/-- Finite-pattern form of the conditional Bernoulli posterior. -/
theorem posterior_main (P : Measure Config) [IsProbabilityMeasure P]
    {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (S : PertSetup μ D₀)
    (hab : IsUsableThresholds (edgeLaw P) S.a₀ S.b₀) (hη : 0 < S.η)
    (hδ : S.δ 0 ≤ S.pa P / 2) (Q : Measure TripleConfig) (hQ : IsTripleLaw P S.b₀ Q)
    (k : ℤ) (R : ℕ) (I O : Finset Edge)
    (hI : ∀ e ∈ I, e ∈ S.region k R) (hO : ∀ e ∈ O, e ∈ S.region k R)
    (hIO : Disjoint I O) (A : Set Config) (hA : MeasurableSet A) :
    Q {ω | S.env P k R ω ∈ A ∧ (∀ e ∈ I, S.ξ P e ω) ∧ ∀ e ∈ O, ¬ S.ξ P e ω} =
      ∫⁻ ω in S.env P k R ⁻¹' A,
        (∏ e ∈ I, ENNReal.ofReal (S.postProb P e (S.env P k R ω e))) *
          ∏ e ∈ O, ENNReal.ofReal (1 - S.postProb P e (S.env P k R ω e)) ∂Q := by
  classical
  let E : Edge → Set (ℝ≥0 × ℝ × ℝ≥0) :=
    fun e => {t | t.1 ≤ S.a₀ ∧ t.2.1 ≤ S.δ (S.height e) / S.pa P}
  have hE (e : Edge) : MeasurableSet (E e) :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le (measurable_fst.comp measurable_snd) measurable_const)
  let v := tv_coordinate S P (S.region k R)
  have hv (e : Edge) : Measurable (v e) := tv_coordinate_measurable S P _ e
  have hvraise (e : Edge) (he : e ∈ I ∪ O) :
      v e = tv_raise S.a₀ (S.δ (S.height e) / S.pa P) := by
    have her : e ∈ S.region k R := (Finset.mem_union.1 he).elim (hI e) (hO e)
    funext t
    simp only [v, tv_coordinate, her, ite_true, tv_raise]
  let f : Edge → (ℝ≥0 × ℝ × ℝ≥0) → ℝ≥0∞ := fun e =>
    if e ∈ I then (E e).indicator (fun _ => 1) else (E e)ᶜ.indicator (fun _ => 1)
  let g : Edge → (ℝ≥0 × ℝ × ℝ≥0) → ℝ≥0∞ := fun e t =>
    if e ∈ I then ENNReal.ofReal (S.postProb P e (v e t))
      else ENNReal.ofReal (1 - S.postProb P e (v e t))
  have hf (e : Edge) : Measurable (f e) := by
    dsimp only [f]
    split_ifs
    · exact measurable_const.indicator (hE e)
    · exact measurable_const.indicator (hE e).compl
  have hg (e : Edge) : Measurable (g e) := by
    dsimp only [g]
    split_ifs
    · exact ((posterior_measurable S P e).comp (hv e)).ennreal_ofReal
    · exact (measurable_const.sub ((posterior_measurable S P e).comp (hv e))).ennreal_ofReal
  have hf1 (e : Edge) (_ : e ∈ I ∪ O) (t : ℝ≥0 × ℝ × ℝ≥0) : f e t ≤ 1 := by
    by_cases hei : e ∈ I <;> by_cases ht : t ∈ E e <;> simp [f, hei, ht]
  have hcoord (e : Edge) (he : e ∈ I ∪ O) (T : Set ℝ≥0) (hT : MeasurableSet T) :
      (∫⁻ t in v e ⁻¹' T, f e t ∂tripleFactor P S.b₀) =
        ∫⁻ t in v e ⁻¹' T, g e t ∂tripleFactor P S.b₀ := by
    dsimp only [f, g]
    rw [hvraise e he]
    by_cases hei : e ∈ I
    · simp only [hei, ite_true]
      exact posterior_coordinate_success S P hab hη hδ e T hT
    · simp only [hei, ite_false]
      exact posterior_coordinate_failure S P hab hη hδ e T hT
  have hprob := isProbabilityMeasure_tripleFactor hab
  have hmap := posterior_weighted_map (tripleFactor P S.b₀) (I ∪ O) v hv f g hf hg hf1 hcoord
  rw [← tv_triple_eq_infinitePi P S.b₀ Q hQ, ← tv_env_coordinate S P k R] at hmap
  have hint := congrArg (fun m : Measure Config => m A) hmap
  rw [Measure.map_apply (S.measurable_env P k R) hA,
    Measure.map_apply (S.measurable_env P k R) hA,
    withDensity_apply _ ((S.measurable_env P k R) hA),
    withDensity_apply _ ((S.measurable_env P k R) hA)] at hint
  let G : Set TripleConfig := {ω | (∀ e ∈ I, S.ξ P e ω) ∧ ∀ e ∈ O, ¬ S.ξ P e ω}
  have hG : MeasurableSet G := by
    have h₁ := I.measurableSet_biInter (fun e _ => S.measurableSet_ξ P e)
    have h₂ := O.measurableSet_biInter (fun e _ => (S.measurableSet_ξ P e).compl)
    convert h₁.inter h₂ using 1
    ext ω
    simp only [G, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
  have hfξ (e : Edge) (ω : TripleConfig) : ω e ∈ E e ↔ S.ξ P e ω := Iff.rfl
  have hprod (ω : TripleConfig) : (∏ e ∈ I ∪ O, f e (ω e)) =
      G.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    by_cases hω : ω ∈ G
    · rw [indicator_of_mem hω]
      apply Finset.prod_eq_one
      intro e he
      by_cases hei : e ∈ I
      · simpa only [f, hei, ite_true] using
          indicator_of_mem ((hfξ e ω).2 (hω.1 e hei)) (fun _ => (1 : ℝ≥0∞))
      · have heo : e ∈ O := (Finset.mem_union.1 he).resolve_left hei
        have hne : ω e ∈ (E e)ᶜ := fun h => hω.2 e heo ((hfξ e ω).1 h)
        simpa only [f, hei, ite_false] using indicator_of_mem hne (fun _ => (1 : ℝ≥0∞))
    · rw [indicator_of_notMem hω]
      have hn : (∃ e ∈ I, ¬ S.ξ P e ω) ∨ ∃ e ∈ O, S.ξ P e ω := by
        simpa only [G, mem_ofPred_eq, not_and_or, not_forall, exists_prop, not_not] using hω
      rcases hn with ⟨e, he, hne⟩ | ⟨e, he, hyes⟩
      · apply Finset.prod_eq_zero (Finset.mem_union_left O he)
        simp only [f, he, ite_true,
          indicator_of_notMem (show ω e ∉ E e from fun h => hne ((hfξ e ω).1 h))]
      · have hni : e ∉ I := fun hi => Finset.disjoint_left.1 hIO hi he
        apply Finset.prod_eq_zero (Finset.mem_union_right I he)
        simp only [f, hni, ite_false,
          indicator_of_notMem (show ω e ∉ (E e)ᶜ from fun h => h ((hfξ e ω).2 hyes))]
  have hgprod (ω : TripleConfig) : (∏ e ∈ I ∪ O, g e (ω e)) =
      (∏ e ∈ I, ENNReal.ofReal (S.postProb P e (S.env P k R ω e))) *
        ∏ e ∈ O, ENNReal.ofReal (1 - S.postProb P e (S.env P k R ω e)) := by
    rw [Finset.prod_union hIO]
    congr 1
    · apply Finset.prod_congr rfl
      intro e he
      simp only [g, he, ite_true, tv_env_coordinate S P k R, v]
    · apply Finset.prod_congr rfl
      intro e he
      have hni : e ∉ I := fun hi => Finset.disjoint_left.1 hIO hi he
      simp only [g, hni, ite_false, tv_env_coordinate S P k R, v]
  calc
    _ = ∫⁻ ω in S.env P k R ⁻¹' A, ∏ e ∈ I ∪ O, f e (ω e) ∂Q := by
      simp_rw [hprod]
      rw [lintegral_indicator hG, setLIntegral_const, one_mul, Measure.restrict_apply hG]
      congr 1
      ext ω
      simp only [G, mem_ofPred_eq, mem_inter_iff, mem_preimage]
      tauto
    _ = ∫⁻ ω in S.env P k R ⁻¹' A, ∏ e ∈ I ∪ O, g e (ω e) ∂Q := hint
    _ = _ := lintegral_congr hgprod

end AhlbergHoffman.Bigeo.Part2
