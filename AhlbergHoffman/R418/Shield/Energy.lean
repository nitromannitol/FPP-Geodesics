/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Stability
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Raising finitely many weights

`finite_energy`: for i.i.d. weights, a finite edge set `E`, a level `λ` with `P(t ≥ λ) > 0`, an
event `Ev` of positive probability and an almost sure event `Good`, the configurations obtained
from some `ω ∈ Ev` by increasing the weights of `E` to values at least `λ`, with every intermediate
configuration (old weights on part of `E`, new ones on the rest) in `Good`, have positive outer
probability.

The coupling replaces the weights of `E` by an independent copy of the environment wherever the
copy is larger than both the old weight and `λ`; each partial replacement of coordinates by
independent copies has exactly the law `P` (`map_replace`), so every intermediate configuration is
in `Good` almost surely, and the event that the copy is larger on all of `E` has positive
probability given any `ω`, because almost every weight is below the essential supremum.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.R418.Shield

variable {P : Measure Config} {F₀ : Measure ℝ≥0}

/-- Replace the coordinates in `A` by those of `ξ`. -/
noncomputable def replace (A : Finset Edge) (ω ξ : Config) : Config := fun e =>
  if e ∈ A then ξ e else ω e

theorem measurable_replace (A : Finset Edge) :
    Measurable fun p : Config × Config => replace A p.1 p.2 := by
  refine measurable_pi_iff.2 fun e => ?_
  by_cases he : e ∈ A
  · simp only [replace, he, ite_true]; exact measurable_snd.eval
  · simp only [replace, he, ite_false]; exact measurable_fst.eval

theorem eq_infinitePi_of_iid [IsProbabilityMeasure F₀] (hP : IsIIDWeights P F₀) :
    P = Measure.infinitePi (fun _ : Edge => F₀) := by
  have h := iIndepFun.hasLaw_infinitePi (X := fun (e : Edge) (ω : Config) => ω e)
    (μ := fun _ => F₀) hP.2 hP.1 measurable_id.aemeasurable
  have := h.map_eq
  simpa using this

/-- **Resampling finitely many coordinates does not change the law.** -/
theorem map_replace [IsProbabilityMeasure F₀] (hP : IsIIDWeights P F₀) (A : Finset Edge) :
    (P.prod P).map (fun p : Config × Config => replace A p.1 p.2) = P := by
  classical
  have hPi := eq_infinitePi_of_iid hP
  have : IsProbabilityMeasure P := by rw [hPi]; infer_instance
  conv_rhs => rw [hPi]
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply (measurable_replace A) (.pi s.countable_toSet fun i _ => ht i)]
  have e : (fun p : Config × Config => replace A p.1 p.2) ⁻¹' Set.pi s t =
      Set.pi ↑(s.filter (· ∉ A)) t ×ˢ Set.pi ↑(s.filter (· ∈ A)) t := by
    ext ⟨ω, ξ⟩
    simp only [mem_preimage, Set.mem_pi, Finset.coe_filter, mem_ofPred_eq, mem_prod]
    constructor
    · intro h
      refine ⟨fun i ⟨hi, hA⟩ => ?_, fun i ⟨hi, hA⟩ => ?_⟩
      · have := h i hi; unfold replace at this; rwa [ite_eq_right hA] at this
      · have := h i hi; unfold replace at this; rwa [ite_eq_left hA] at this
    · rintro ⟨h1, h2⟩ i hi
      unfold replace
      by_cases hA : i ∈ A
      · rw [ite_eq_left hA]; exact h2 i ⟨hi, hA⟩
      · rw [ite_eq_right hA]; exact h1 i ⟨hi, hA⟩
  rw [e, Measure.prod_prod, hPi, Measure.infinitePi_pi _ (fun i _ => ht i),
    Measure.infinitePi_pi _ (fun i _ => ht i)]
  rw [Finset.prod_filter, Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hA : i ∈ A <;> simp [hA]

/-- Almost every weight lies below the essential supremum. -/
theorem ae_pos_Ici [IsProbabilityMeasure F₀] (hF0 : ∀ x : ℝ≥0, F₀ {x} = 0) :
    ∀ᵐ x ∂F₀, 0 < F₀ (Ici x) := by
  set S := {x : ℝ≥0 | F₀ (Ici x) = 0}
  have hup : ∀ x ∈ S, ∀ y, x ≤ y → y ∈ S := fun x hx y hxy =>
    measure_mono_null (Ici_subset_Ici.2 hxy) hx
  rw [ae_iff]
  simp only [pos_iff_ne_zero, ne_eq, not_not]
  change F₀ S = 0
  by_cases hS : S.Nonempty
  · set x₀ := sInf S
    have hsub : S ⊆ {x₀} ∪ ⋃ n : ℕ, Ici (x₀ + 1 / ((n : ℝ≥0) + 1)) := by
      intro x hx
      rcases (csInf_le (OrderBot.bddBelow S) hx).lt_or_eq with h | h
      · right
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < x - x₀ by
          have : (x₀ : ℝ) < x := by exact_mod_cast h
          linarith)
        refine mem_iUnion.2 ⟨n, mem_Ici.2 ?_⟩
        have : ((x₀ + 1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ) ≤ x := by
          push_cast; linarith
        exact_mod_cast this
      · left; exact h.symm
    refine measure_mono_null hsub (measure_union_null (hF0 x₀) (measure_iUnion_null fun n => ?_))
    obtain ⟨y, hy, hylt⟩ := exists_lt_of_csInf_lt hS (show x₀ < x₀ + 1 / ((n : ℝ≥0) + 1) by
      have : (0 : ℝ≥0) < 1 / ((n : ℝ≥0) + 1) := by positivity
      exact lt_add_of_pos_right _ this)
    exact measure_mono_null (Ici_subset_Ici.2 hylt.le) hy
  · rw [not_nonempty_iff_eq_empty.1 hS]; exact measure_empty

/-- **Finite energy.** -/
theorem finite_energy [IsProbabilityMeasure F₀] (hP : IsIIDWeights P F₀)
    (hF0 : ∀ x : ℝ≥0, F₀ {x} = 0) (E : Finset Edge) {lam : ℝ≥0} (hlam : F₀ (Ici lam) ≠ 0)
    {Ev Good : Set Config} (hEv : NullMeasurableSet Ev P) (hEv0 : P Ev ≠ 0)
    (hGood : ∀ᵐ ω ∂P, ω ∈ Good) :
    P {ω' | ∃ ω ∈ Ev, (∀ f, f ∉ E → ω' f = ω f) ∧ (∀ f, ω f ≤ ω' f) ∧ (∀ f ∈ E, lam ≤ ω' f) ∧
      ∀ A ⊆ E, Trap.mix ω ω' A ∈ Good} ≠ 0 := by
  classical
  have hPi := eq_infinitePi_of_iid hP
  have : IsProbabilityMeasure P := by rw [hPi]; infer_instance
  set Q := P.prod P
  -- a measurable core of `Ev` on which all weights are below the essential supremum
  obtain ⟨M, hMsub, hMm, hMeq⟩ := hEv.exists_measurable_subset_ae_eq
  have hpos : ∀ᵐ ω ∂P, ∀ e, 0 < F₀ (Ici (ω e)) := by
    refine ae_all_iff.2 fun e => ?_
    refine ae_of_ae_map (μ := P) (f := fun ω : Config => ω e) (measurable_pi_apply e).aemeasurable
      (p := fun x => 0 < F₀ (Ici x)) ?_
    rw [(hP.2 e).map_eq]
    exact ae_pos_Ici hF0
  -- the good coupling event
  set T : Set (Config × Config) := (Prod.fst ⁻¹' M) ∩
    ⋂ e ∈ E, {p : Config × Config | max (p.1 e) lam ≤ p.2 e}
  have hTm : MeasurableSet T := by
    refine (measurable_fst hMm).inter (Finset.measurableSet_biInter _ fun e _ => ?_)
    exact measurableSet_le ((measurable_fst.eval).max measurable_const) measurable_snd.eval
  have hT : Q T ≠ 0 := by
    rw [Measure.prod_apply hTm]
    have hsec : ∀ ω, P (Prod.mk ω ⁻¹' T) = M.indicator
        (fun ω => ∏ e ∈ E, F₀ (Ici (max (ω e) lam))) ω := by
      intro ω
      by_cases hω : ω ∈ M
      · have : Prod.mk ω ⁻¹' T = Set.pi ↑E fun e => Ici (max (ω e) lam) := by
          ext ξ; simp [T, hω, Set.mem_pi]
        rw [this, hPi, Measure.infinitePi_pi _ (fun i _ => measurableSet_Ici),
          indicator_of_mem hω]
      · have : Prod.mk ω ⁻¹' T = ∅ := by ext ξ; simp [T, hω]
        rw [this, measure_empty, indicator_of_notMem hω]
    simp_rw [hsec]
    rw [lintegral_indicator hMm]
    have hfm : Measurable fun ω : Config => ∏ e ∈ E, F₀ (Ici (max (ω e) lam)) :=
      Finset.measurable_prod _ fun e _ =>
        (Antitone.measurable fun x y hxy => measure_mono (Ici_subset_Ici.2 hxy)).comp
          ((measurable_pi_apply e).max measurable_const)
    intro h0
    have hz := (lintegral_eq_zero_iff hfm).1 h0
    have hM0 : P M = 0 := by
      have : ∀ᵐ ω ∂P.restrict M, False := by
        filter_upwards [hz, ae_restrict_of_ae hpos] with ω h1 h2
        simp only [Pi.zero_apply] at h1
        rw [Finset.prod_eq_zero_iff] at h1
        obtain ⟨e, -, he⟩ := h1
        rcases le_total (ω e) lam with hle | hle
        · rw [max_eq_right hle] at he; exact hlam he
        · rw [max_eq_left hle] at he; exact (h2 e).ne' he
      simpa using (ae_iff.1 this)
    exact hEv0 (by rw [← measure_congr hMeq]; exact hM0)
  -- every partial replacement is good almost surely
  obtain ⟨Nb, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hGood)
  have hrep : ∀ A : Finset Edge, Q ((fun p : Config × Config => replace A p.1 p.2) ⁻¹' Nb) = 0 := by
    intro A
    rw [← Measure.map_apply (measurable_replace A) hNm, map_replace hP A]
    exact hN0
  set U : Set (Config × Config) :=
    ⋃ A ∈ E.powerset, (fun p : Config × Config => replace A p.1 p.2) ⁻¹' Nb
  have hU : Q U = 0 :=
    (measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun A _ => hrep A
  -- the raised configurations
  set Out := {ω' : Config | ∃ ω ∈ Ev, (∀ f, f ∉ E → ω' f = ω f) ∧ (∀ f, ω f ≤ ω' f) ∧
    (∀ f ∈ E, lam ≤ ω' f) ∧ ∀ A ⊆ E, Trap.mix ω ω' A ∈ Good}
  have hsub : T \ U ⊆ (fun p : Config × Config => replace E p.1 p.2) ⁻¹' Out := by
    intro p hp
    obtain ⟨⟨hωM, hξ⟩, hnot⟩ := hp
    have hξ' : ∀ e ∈ E, max (p.1 e) lam ≤ p.2 e := fun e he => by
      have := mem_iInter₂.1 hξ e he; exact this
    refine ⟨p.1, hMsub hωM, fun f hf => by simp [replace, hf], fun f => ?_, fun f hf => ?_,
      fun A hA => ?_⟩
    · by_cases hf : f ∈ E
      · simp only [replace, hf, ite_true]; exact (le_max_left _ _).trans (hξ' f hf)
      · simp [replace, hf]
    · simp only [replace, hf, ite_true]; exact (le_max_right _ _).trans (hξ' f hf)
    · have e : Trap.mix p.1 (replace E p.1 p.2) A = replace A p.1 p.2 := by
        funext f
        simp only [Trap.mix, replace]
        by_cases hfA : f ∈ A
        · simp [hfA, hA hfA]
        · simp [hfA]
      rw [e]
      by_contra hbad
      exact hnot (mem_biUnion (Finset.mem_coe.2 (Finset.mem_powerset.2 hA)) (hNsub hbad))
  intro h0
  have h1 : Q ((fun p : Config × Config => replace E p.1 p.2) ⁻¹' Out) = 0 := by
    refine le_antisymm ?_ zero_le
    calc Q _ ≤ (Q.map fun p : Config × Config => replace E p.1 p.2) Out :=
          Measure.le_map_apply (measurable_replace E).aemeasurable _
      _ = P Out := by rw [map_replace hP E]
      _ = 0 := h0
  apply hT
  refine measure_mono_null (fun p hp => ?_) (measure_union_null (measure_mono_null hsub h1) hU)
  by_cases hpU : p ∈ U
  · exact Or.inr hpU
  · exact Or.inl ⟨hp, hpU⟩

end AhlbergHoffman.R418.Shield
