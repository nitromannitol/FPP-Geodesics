/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic

/-! # Mutual independence of observations on disjoint primitive supports -/

public noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace AhlbergHoffman.Strict.R415.P4

/-- Regrouping independent sigma-fields on pairwise disjoint sets preserves
mutual independence, without assumptions on their sample spaces. -/
theorem iIndep_iSup_of_pairwise_disjoint {Ω ι κ : Type*} [mΩ : MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] (m : ι → MeasurableSpace Ω)
    (hm : ∀ i, m i ≤ mΩ) (hind : iIndep m Q) (S : κ → Set ι)
    (hS : Pairwise (fun i j => Disjoint (S i) (S j))) :
    iIndep (fun k => ⨆ i ∈ S k, m i) Q := by
  classical
  apply (iIndep_iff _ Q).2
  intro L
  induction L using Finset.induction_on with
  | empty => intro f hf; simp
  | @insert k L hk ih =>
    intro f hf
    let T := ⋃ j ∈ L, S j
    have hdisj : Disjoint (S k) T := by
      rw [disjoint_left]
      intro x hx hxT
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hxT
      exact Set.disjoint_left.1 (hS (by intro heq; subst j; exact hk hj)) hx hxj
    have hσ := indep_iSup_of_disjoint hm hind hdisj
    have hfk := hf k (Finset.mem_insert_self _ _)
    have hrest : MeasurableSet[⨆ i ∈ T, m i] (⋂ j ∈ L, f j) := by
      apply L.measurableSet_biInter
      intro j hj
      have hle : (⨆ i ∈ S j, m i) ≤ ⨆ i ∈ T, m i := by
        refine iSup_le fun i => iSup_le fun hi => ?_
        exact le_iSup_of_le i (le_iSup_of_le (mem_iUnion₂.2 ⟨j, hj, hi⟩) le_rfl)
      exact hle _ (hf j (Finset.mem_insert_of_mem hj))
    have hevent := (hσ.indepSet_of_measurableSet hfk hrest).measure_inter_eq_mul
    have heq : (⋂ j ∈ insert k L, f j) = f k ∩ (⋂ j ∈ L, f j) := by ext x; simp
    rw [heq, hevent, ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)), Finset.prod_insert hk]

/-- A function measurable on each support may be an arbitrary real observation
of that support; no factorization through a standard-Borel sample space is used. -/
theorem iIndepFun_of_disjoint_supports {Ω ι κ : Type*} [mΩ : MeasurableSpace Ω]
    {β : κ → Type*} [mβ : ∀ k, MeasurableSpace (β k)]
    {Q : Measure Ω} [IsProbabilityMeasure Q] (m : ι → MeasurableSpace Ω)
    (hm : ∀ i, m i ≤ mΩ) (hind : iIndep m Q) (S : κ → Set ι)
    (hS : Pairwise (fun i j => Disjoint (S i) (S j)))
    (U : ∀ k, Ω → β k) (hU : ∀ k, Measurable[⨆ i ∈ S k, m i] (U k)) :
    iIndepFun U Q := by
  rw [iIndepFun_iff_iIndep]
  exact iIndep_of_iIndep_of_le (iIndep_iSup_of_pairwise_disjoint m hm hind S hS)
    (fun k => (hU k).comap_le)

end AhlbergHoffman.Strict.R415.P4
