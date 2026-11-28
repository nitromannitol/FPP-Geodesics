/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.BarrierAuxCost

/-! # The bounded and unbounded marginal cases of the barrier threshold -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

theorem barrier_tail_measure_eq {P : Measure Config}
    (hinv : IsTranslationInvariant P) (hrot : MeasurePreserving rotateConfig P P)
    (e : Edge) (lam : ℝ) :
    P {ω | lam < (ω e : ℝ)} = P {ω | lam < (ω (hEdge 0) : ℝ)} := by
  have he := congrArg (fun R : Measure ℝ≥0 => R {t | lam < (t : ℝ)})
    (barrier_weight_map_eq hinv hrot e)
  rw [Measure.map_apply (measurable_pi_apply _) (by measurability),
    Measure.map_apply (measurable_pi_apply _) (by measurability)] at he
  exact he

/-- Either every positive threshold has a positive marginal tail, or the common mean lies
strictly below a finite marginal upper bound and one can put two intermediate rates between them. -/
theorem barrier_weight_alternatives {P : Measure Config} [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    (∀ lam : ℝ, 0 < lam → ∀ e : Edge, 0 < P {ω | lam < (ω e : ℝ)}) ∨
      ∃ M c lam : ℝ, 0 < c ∧ c < lam ∧ lam < M ∧
        (∫ ω, (ω (hEdge 0) : ℝ) ∂P) < c ∧
        (∀ e : Edge, 0 < P {ω | lam < (ω e : ℝ)}) ∧
        ∀ᵐ ω ∂P, ∀ e : Edge, (ω e : ℝ) ≤ M := by
  classical
  let F₀ : Measure ℝ≥0 := P.map (fun ω => ω (hEdge 0))
  have : IsProbabilityMeasure F₀ := by dsimp only [F₀]; infer_instance
  have hF₀ (t : ℝ≥0) : F₀ {t} = 0 := by
    dsimp only [F₀]
    rw [Measure.map_apply (measurable_pi_apply (hEdge 0)) (measurableSet_singleton t)]
    exact AhlbergHoffman.A2.measure_weight_eq_zero hP.ergodic.1 hP.noTies _ t
  have htail (t : ℝ≥0) : F₀ (Ioi t) = P {ω | (t : ℝ) < (ω (hEdge 0) : ℝ)} := by
    exact Measure.map_apply (measurable_pi_apply (hEdge 0)) measurableSet_Ioi
  by_cases hb : ∃ M : ℝ≥0, F₀ (Ici M) = 0
  · right
    obtain ⟨M₁, hM₁⟩ := hb
    obtain ⟨M, hM, hless⟩ := R418.Shield.exists_esssup hF₀ hM₁
    obtain ⟨hI, hmean⟩ := R418.Shield.mean_lt_esssup hF₀ hM
    have hmean_eq : (∫ t : ℝ≥0, (t : ℝ) ∂F₀) = ∫ ω, (ω (hEdge 0) : ℝ) ∂P :=
      integral_map (measurable_pi_apply _).aemeasurable (by fun_prop)
    rw [hmean_eq] at hmean
    obtain ⟨c, hmc, hcM⟩ := exists_between hmean
    obtain ⟨lam, hcl, hlM⟩ := exists_between hcM
    have hmean0 : 0 ≤ ∫ ω, (ω (hEdge 0) : ℝ) ∂P :=
      integral_nonneg fun _ => NNReal.coe_nonneg _
    have hl0 : 0 < lam := lt_trans (lt_of_le_of_lt hmean0 hmc) hcl
    let l : ℝ≥0 := ⟨lam, hl0.le⟩
    have hlM' : l < M := by exact_mod_cast hlM
    have htailpos : 0 < F₀ (Ioi l) := by
      apply pos_iff_ne_zero.2
      intro hz
      have hdecomp : Ici l = {l} ∪ Ioi l := by ext t; simp only [mem_Ici,
        mem_union, mem_singleton_iff, mem_Ioi]; simpa only [eq_comm] using (le_iff_eq_or_lt : l ≤ t ↔ l = t ∨ l < t)
      have hnull : F₀ (Ici l) = 0 := by rw [hdecomp]; exact measure_union_null (hF₀ l) hz
      exact hless l hlM' hnull
    refine ⟨M, c, lam, lt_of_le_of_lt hmean0 hmc, hcl, hlM, hmc, ?_, ?_⟩
    · intro e
      rw [barrier_tail_measure_eq hP.ergodic.1 hP.symmetric.1 e lam]
      have ht := htail l
      change F₀ (Ioi l) = P {ω | lam < (ω (hEdge 0) : ℝ)} at ht
      rw [← ht]
      exact htailpos
    · rw [ae_all_iff]
      intro e
      have hnull : P {ω | M ≤ ω e} = 0 := by
        have hmap := congrArg (fun R : Measure ℝ≥0 => R (Ici M))
          (barrier_weight_map_eq hP.ergodic.1 hP.symmetric.1 e)
        rw [Measure.map_apply (measurable_pi_apply _) measurableSet_Ici] at hmap
        exact hmap.trans hM
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with ω hω
      have hlt : ω e < M := lt_of_not_ge hω
      exact_mod_cast hlt.le
  · left
    intro lam hlam e
    have hunb : ∀ t : ℝ≥0, F₀ (Ici t) ≠ 0 := by simpa only [not_exists] using hb
    let l : ℝ≥0 := ⟨lam, hlam.le⟩
    have hpos : 0 < F₀ (Ioi l) := by
      have hs : Ici (l + 1) ⊆ Ioi l := fun t ht => lt_of_lt_of_le (lt_add_one l) ht
      exact lt_of_lt_of_le (pos_iff_ne_zero.2 (hunb (l + 1))) (measure_mono hs)
    rw [barrier_tail_measure_eq hP.ergodic.1 hP.symmetric.1 e lam]
    have ht := htail l
    change F₀ (Ioi l) = P {ω | lam < (ω (hEdge 0) : ℝ)} at ht
    rw [← ht]
    exact hpos

end AhlbergHoffman.A2.PartA
