/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Obligations.Midpoint.BondRedraw

/-!
# Auxiliary lemmas for the finite bond sweep

Induction on the finite set of bonds, composing the one-bond kernels of `exists_bondRedraw_kernel`.
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal
open scoped ProbabilityTheory

namespace AhlbergHoffman.A2.Prescribed

/-- The pathwise good set of the finite sweep is measurable. -/
theorem finiteSweepAux_measurableSet_good (D : Finset Edge) (t δ : ℝ) (ω : Config) :
    MeasurableSet {ω' : Config | (∀ f : Edge, f ∉ D → ω' f = ω f) ∧ (∀ f ∈ D, ω' f ≤ ω f) ∧
      ∀ f ∈ D, t < (ω f : ℝ) → (ω' f : ℝ) < t - δ} := by
  have hm : ∀ f : Edge, Measurable fun ω' : Config => ω' f := fun f => measurable_pi_apply f
  have hr : ∀ f : Edge, Measurable fun ω' : Config => (ω' f : ℝ) := fun f =>
    measurable_coe_nnreal_real.comp (hm f)
  refine measurableSet_setOfPred.2 ((Measurable.forall fun f => ?_).and
    ((Measurable.forall fun f => ?_).and (Measurable.forall fun f => ?_)))
  · by_cases hf : f ∈ D
    · simp [hf]
    · simp only [hf, not_false_eq_true, true_imp_iff]
      exact measurableSet_setOfPred.1 (measurableSet_eq_fun (hm f) measurable_const)
  · by_cases hf : f ∈ D
    · simp only [hf, true_imp_iff]
      exact measurableSet_setOfPred.1 (measurableSet_le (hm f) measurable_const)
    · simp [hf]
  · by_cases hf : f ∈ D
    · by_cases ht : t < (ω f : ℝ)
      · simp only [hf, ht, true_imp_iff]
        exact measurableSet_setOfPred.1 (measurableSet_lt (hr f) measurable_const)
      · simp [ht]
    · simp [hf]

/-- The finite sweep, in the strengthened form carried by the induction on the set of bonds: the
output of an input dominated by `C P` is dominated by `C (1 + δ⁻¹)^{|D|} P`. -/
theorem finiteSweepAux_exists (P : Measure Config) [IsProbabilityMeasure P] (t δ : ℝ)
    (hδ : 0 < δ)
    (hlow : ∀ e : Edge, ∀ᵐ ω ∂P, δ < condExp (otherEdges e) P
      ({ω' : Config | (ω' e : ℝ) < t - δ}.indicator fun _ => (1 : ℝ)) ω)
    (D : Finset Edge) :
    ∃ κ : ProbabilityTheory.Kernel Config Config, ProbabilityTheory.IsMarkovKernel κ ∧
      (∀ ω, ∀ᵐ ω' ∂(κ ω), (∀ f : Edge, f ∉ D → ω' f = ω f) ∧ (∀ f ∈ D, ω' f ≤ ω f) ∧
        ∀ f ∈ D, t < (ω f : ℝ) → (ω' f : ℝ) < t - δ) ∧
      ∀ (C : ℝ≥0∞), C ≠ ⊤ → ∀ ν : Measure Config, ν ≤ C • P →
        ν.bind κ ≤ (C * ENNReal.ofReal ((1 + δ⁻¹) ^ D.card)) • P := by
  induction D using Finset.induction_on with
  | empty =>
    refine ⟨ProbabilityTheory.Kernel.id, inferInstance, fun ω => ?_, fun C hC ν hν => ?_⟩
    · rw [ProbabilityTheory.Kernel.id_apply,
        ae_dirac_iff (finiteSweepAux_measurableSet_good ∅ t δ ω)]
      simp
    · have h : ν.bind (ProbabilityTheory.Kernel.id : ProbabilityTheory.Kernel Config Config) = ν :=
        Measure.id_comp
      rw [h]
      simpa using hν
  | insert a s ha ih =>
    obtain ⟨κs, hκs, hpath, hmeas⟩ := ih
    obtain ⟨κa, hκa, hpa, hma⟩ := exists_bondRedraw_kernel P a t δ hδ (hlow a)
    refine ⟨κa ∘ₖ κs, inferInstance, fun ω => ?_, fun C hC ν hν => ?_⟩
    · rw [ProbabilityTheory.Kernel.comp_apply]
      refine Measure.ae_comp_of_ae_ae (finiteSweepAux_measurableSet_good _ t δ ω) ?_
      filter_upwards [hpath ω] with ω'' hq
      filter_upwards [hpa ω''] with ω' hqa
      obtain ⟨h1, h2, h3⟩ := hq
      obtain ⟨g1, g2, g3⟩ := hqa
      have hωa : ω'' a = ω a := h1 a ha
      refine ⟨fun f hf => ?_, fun f hf => ?_, fun f hf htf => ?_⟩
      · rw [Finset.mem_insert, not_or] at hf
        rw [g1 f hf.1, h1 f hf.2]
      · rcases Finset.mem_insert.1 hf with hfa | hfs
        · subst hfa
          exact g2.trans (le_of_eq hωa)
        · have hfa : f ≠ a := fun h => ha (h ▸ hfs)
          rw [g1 f hfa]
          exact h2 f hfs
      · rcases Finset.mem_insert.1 hf with hfa | hfs
        · subst hfa
          apply g3
          rw [hωa]
          exact htf
        · have hfa : f ≠ a := fun h => ha (h ▸ hfs)
          rw [g1 f hfa]
          exact h3 f hfs htf
    · have h1 : ν.bind κs ≤ (C * ENNReal.ofReal ((1 + δ⁻¹) ^ s.card)) • P := hmeas C hC ν hν
      have hC' : C * ENNReal.ofReal ((1 + δ⁻¹) ^ s.card) ≠ ⊤ :=
        ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top
      have h2 := hma _ hC' _ h1
      have h3 : (κa ∘ₖ κs) ∘ₘ ν = κa ∘ₘ (κs ∘ₘ ν) := Measure.comp_assoc.symm
      have h4 : (C * ENNReal.ofReal ((1 + δ⁻¹) ^ s.card)) * ENNReal.ofReal (1 + δ⁻¹) =
          C * ENNReal.ofReal ((1 + δ⁻¹) ^ (insert a s).card) := by
        rw [Finset.card_insert_of_notMem ha, pow_succ, ENNReal.ofReal_mul (by positivity),
          mul_assoc]
      rw [h3, ← h4]
      exact h2

end AhlbergHoffman.A2.Prescribed
